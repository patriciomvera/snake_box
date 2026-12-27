import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s27411 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117659958689846) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 8412697184591615311930) (lf 2751782949) (lf 2751782949)) (node (lf 16040730831) (lf 972874283515314224) (lf 16040730831) (lf 16040730831)) (lf 1892567)) (node (node (lf 918820095555379332) (lf 136355548954736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449600047) (lf 9371981933915436531796) (lf 7449600047) (lf 7449600047)) (lf 1549291054346977364) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 8855473069064303984668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 5460866824533992112136) (lf 105015911211163) (lf 105015911211163)) (lf 53332555800657) (lf 3408225)) (node (node (lf 6509830175) (lf 8264961099116549947444) (lf 6509830175) (lf 6509830175)) (node (lf 15503909063) (lf 7305604288900155785236) (lf 15503909063) (lf 15503909063)) (lf 131407411765419) (lf 15436144742))) (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 8265096220299510841420) (lf 7046832169) (lf 7046832169)) (lf 15101206733) (lf 1720444884832075870)) (node (node (lf 1695889) (lf 6863008536317934354460) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 9372062999808240975958) (lf 62125695672337) (lf 62125695672337)) (lf 104576584816600607743361050) (lf 3359035)) (node (node (lf 87421711769747) (lf 9150422822457658785832) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309471) (lf 8781397851398063046664) (lf 105015911309471) (lf 105015911309471)) (lf 7181475939) (lf 3391851)) (node (node (lf 11476967587) (lf 8633913996089433210934) (lf 11476967587) (lf 11476967587)) (node (lf 118761216049288) (lf 855766399552307222) (lf 118761216049288) (lf 118761216049288)) (lf 132507192090855) (lf 125354795368476))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 9371954907919625748556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1744981) (lf 3227913)) (node (node (lf 5436219409) (lf 8265060165114212745244) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 8855473108646722584676) (lf 1482805) (lf 1482805)) (lf 6241755165) (lf 3211591)) (node (node (lf 10478164982626875818004) (lf 9150620980841263448104) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033730115) (lf 7231790286609372577804) (lf 5033730115) (lf 5033730115)) (lf 61029942616103) (lf 3391859)) (node (node (lf 125905692598437) (lf 9371909859828724056118) (lf 125905692598437) (lf 125905692598437)) (node (lf 1053962173398221003) (lf 7231979448788838760480) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9372026984762097385646) (lf 126455112319016))) (node (node (node (lf 9740061023700435124228) (lf 125359358771296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351104630041640972) (lf 8265123246295321624660) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 48934106488855) (lf 3326231)) (node (node (lf 10134659219) (lf 8486484144393913319452) (lf 10134659219) (lf 10134659219)) (node (lf 450601) (lf 666609718516678668) (lf 450601) (lf 450601)) (lf 123710025162911) (lf 3293521)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 7969714092754625363980) (lf 13758931077) (lf 13758931077)) (lf 66527500754985) (lf 3441021)) (node (node (lf 88859811120685952352403462) (lf 8265060181606887161914) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 765703203097755686) (lf 112713499443340) (lf 112713499443340)) (lf 1007715) (lf 100067638165556)))) (node (node (node (node (lf 155659) (lf 126456051843126) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 8486529196882861523002) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 7969930293024530235454) (lf 14966972615) (lf 14966972615)) (lf 2039929)) (node (node (lf 253969) (lf 8264898035527627112476) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 9150666041026793046100) (lf 16040468655) (lf 16040468655)) (lf 136903762043093) (lf 3244331)) (node (node (lf 84023517546408279781031942) (lf 9371999917527620468764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532061) (lf 5682263782215928414216) (lf 1532061) (lf 1532061)) (lf 12986944728738600452128) (lf 3391845)) (node (node (lf 123705863954589) (lf 7896161325630509187124) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277897) (lf 7305631310497920057364) (lf 13356277897) (lf 13356277897)) (lf 1957999) (lf 17046757502))) (node (node (node (lf 1089541) (lf 125358016593996) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 9371900864724097204300) (lf 92919941079177) (lf 92919941079177)) (lf 123709085556881) (lf 17114718431)) (node (node (lf 1433759) (lf 8264961085922410414108) (lf 1433759) (lf 1433759)) (node (lf 132503030849705) (lf 9371954915616207143002) (lf 132503030849705) (lf 132503030849705)) (lf 122060489179290) (lf 3522875)) (node (node (lf 120407194820755) (lf 9150503887250951602216) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019321196298414) (lf 855758702970912776) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 57731139018789) (lf 3162479)) (node (node (lf 55528894275619) (lf 8265060179407863906358) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 7010483408616565243930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192058063) (lf 136349911810076))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837765199746654370) (lf 9371972922318135263308) (lf 837765199746654370) (lf 837765199746654370)) (lf 102762974726248130400632900) (lf 3162383)) (node (node (lf 14026940557) (lf 8855355975473992138780) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 9150639028225121796196) (lf 1499191) (lf 1499191)) (lf 69825498701911) (lf 3342663)) (node (node (lf 88521223397517) (lf 7822230229749414133804) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 7969660049559096819724) (lf 13624729795) (lf 13624729795)) (lf 13208364209916567371846) (lf 3375481)) (node (node (lf 125906229436549) (lf 8634085132875273601078) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 855771897110446112) (lf 44535388921925) (lf 44535388921925)) (lf 62129856913457) (lf 139649252048936))) (node (node (node (lf 11342585993) (lf 136354475212896) (lf 11342585993) (lf 11342585993)) (node (lf 97318390243469) (lf 8486511196778003169364) (lf 97318390243469) (lf 97318390243469)) (lf 14564384967) (lf 3277083)) (node (node (lf 1220629) (lf 9371927859933582409756) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 855760903269236748) (lf 991273) (lf 991273)) (lf 140202699612367) (lf 3490133)) (node (node (lf 10805829787) (lf 8855392013067104190508) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 7969759128750899150860) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642281) (lf 3359103)) (node (node (lf 100617059377319) (lf 8043735281518988918842) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465223) (lf 909818391173873702) (lf 5436465223) (lf 5436465223)) (lf 13651140117477859147826) (lf 117659824472116)))) (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 9371972912422530613306) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192781) (lf 972881980096708670) (lf 62128917192781) (lf 62128917192781)) (lf 1040507)) (node (node (lf 385035) (lf 7527046286976412385308) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 9150566962934502342742) (lf 12819226791) (lf 12819226791)) (lf 136904298930389) (lf 3391789)) (node (node (lf 963857191810515078) (lf 8486276985408123666472) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 6125057697579801018376) (lf 1564735) (lf 1564735)) (lf 123710025113761) (lf 3539301)) (node (node (lf 123156108132508) (lf 9150620987438333214772) (lf 123156108132508) (lf 123156108132508)) (node (lf 14564335813) (lf 855765300040679444) (lf 14564335813) (lf 14564335813)) (lf 69826438324327) (lf 92369446043676))) (node (node (node (lf 4630585349) (lf 139651667968076) (lf 4630585349) (lf 4630585349)) (node (lf 96768366002340) (lf 8855419052257054507084) (lf 96768366002340) (lf 96768366002340)) (lf 16174948497) (lf 3162371)) (node (node (lf 1187857) (lf 7822257242551085383708) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 9371981937213971415130) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241869909) (lf 3350935)) (node (node (lf 981886983952629915) (lf 9150566937645734903848) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9371806279240076607646) (lf 5534689831825006821388) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13134604255219358924836) (lf 3309935)) (node (node (lf 88255274378863047984037892) (lf 8265096208204882935862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 855768598575562778) (lf 120410282221763) (lf 120410282221763)) (lf 131407411994831) (lf 100066832859176))) (node (node (node (lf 581639) (lf 136353804124246) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 9371981929517390020684) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14497259716) (lf 3293455)) (node (node (lf 11879587985) (lf 8265096193911231774748) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 9372063007504822370404) (lf 34638307581975) (lf 34638307581975)) (lf 105784551419033653416149022) (lf 3260747)) (node (node (lf 720662262378037388) (lf 7822239236948668891180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 7010438364923710062604) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 131407143297191) (lf 3473785)) (node (node (lf 8412526040113556504708) (lf 8486529194683838267446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132727140421) (lf 999887085186564128) (lf 51132727140421) (lf 51132727140421)) (lf 1657386792662138928) (lf 116559775957036))) (node (node (node (lf 352267) (lf 136354743648356) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 9371954912317672259668) (lf 3288719399) (lf 3288719399)) (lf 14967038103) (lf 3522845)) (node (node (lf 117110136283283) (lf 8855446047466539712540) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 855771897982861344) (lf 34638576050203) (lf 34638576050203)) (lf 9371954918371161194654) (lf 3391835)) (node (node (lf 10671579287) (lf 9150566939844758159404) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512300269574) (lf 7231979437793722482700) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13282196226605860044840) (lf 3473791)) (node (node (lf 127005875298467) (lf 8634031091878768312378) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 7969786166841337839658) (lf 6375989323) (lf 6375989323)) (lf 958517) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 119859250413626) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 9150639005135377612858) (lf 2751766537) (lf 2751766537)) (node (lf 14027448525) (lf 8191327260602071187536) (lf 14027448525) (lf 14027448525)) (lf 1007709)) (node (node (lf 81605370723245044590002182) (lf 9371720694350722990108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703017) (lf 9371954913417183887446) (lf 3288703017) (lf 3288703017)) (lf 1794139) (lf 3211569)) (node (node (lf 1269787) (lf 7822239234749645635624) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 6494001586253917896712) (lf 8523341855) (lf 8523341855)) (lf 123709957996704) (lf 3228009)) (node (node (lf 2617548835) (lf 8043618185729653817398) (lf 2617548835) (lf 2617548835)) (node (lf 118761216065732) (lf 7969714098252183502870) (lf 118761216065732) (lf 118761216065732)) (lf 110620845065368920025317422) (lf 102265050841116))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (node (lf 96768365985928) (lf 8486511192379956658252) (lf 96768365985928) (lf 96768365985928)) (lf 6107603027) (lf 3482023)) (node (node (lf 3288473609) (lf 8486340029205837201436) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026295952) (lf 9150621011627589025888) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6510321741) (lf 3178821)) (node (node (lf 18143888236565) (lf 8855464068462118993960) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 6124985642184786214924) (lf 401441) (lf 401441)) (lf 15369535652) (lf 3441009)) (node (node (lf 125905424130211) (lf 8855392018564662329398) (lf 125905424130211) (lf 125905424130211)) (node (lf 129207314800843) (lf 7010528447911373914144) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017742) (lf 117659019165736))) (node (node (node (lf 1630343) (lf 126458467762266) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 8265105231896812109908) (lf 24741897609229) (lf 24741897609229)) (lf 1761367) (lf 3211543)) (node (node (lf 1204243) (lf 8855392004271011168284) (lf 1204243) (lf 1204243)) (node (lf 12282290327) (lf 9372063008604333998182) (lf 12282290327) (lf 12282290327)) (lf 123710025195735) (lf 3490125)) (node (node (lf 4228128799) (lf 8412553061706957799468) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 7969687071156861091852) (lf 14295802051) (lf 14295802051)) (lf 66527500755045) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 8855473083357955145782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249052440094493409292) (lf 765702103586127908) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16175186096) (lf 125355869110316))) (node (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 9371972926716181774420) (lf 4228243499) (lf 4228243499)) (lf 53332287348821) (lf 3162407)) (node (node (lf 810733704834072708) (lf 8855464061865049227292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104751532957843482) (lf 1071961172771455038) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1843297) (lf 3277151)) (node (node (lf 14966579351) (lf 9150620983040286703660) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 8191327223218675843084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 58830516477995) (lf 12214919222)) (node (node (lf 8486322024707362447494) (lf 8265105217603160948794) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7449862223) (lf 8191327239711350259754) (lf 7449862223) (lf 7449862223)) (lf 2039991) (lf 139650057355316))))) (node (node (node (node (node (lf 155653) (lf 119858981978166) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 9150566947541339553850) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 999895881279586352) (lf 13893198023) (lf 13893198023)) (lf 1892535)) (node (node (lf 918828891648401540) (lf 139654620758136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702699) (lf 8855491114249139077204) (lf 11879702699) (lf 11879702699)) (lf 1549304248956297302) (lf 3326247)) (node (node (lf 10256777031044682629126) (lf 9150620974244193681436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155389082) (lf 5682227753418909384712) (lf 104466155389082) (lf 104466155389082)) (lf 53332287299617) (lf 3490145)) (node (node (lf 53328528777233) (lf 9150404814656219037748) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466157489704943750) (lf 7969687075554907602964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15973834954) (lf 15435874315))) (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 8486457149184428113996) (lf 57727649128457) (lf 57727649128457)) (lf 16174948557) (lf 1720444884832075838)) (node (node (lf 1302663) (lf 7527091322972686172188) (lf 1302663) (lf 1302663)) (node (lf 7583703081) (lf 8486511200076538052698) (lf 7583703081) (lf 7583703081)) (lf 122610245001371) (lf 3391803)) (node (node (lf 120407194837147) (lf 9371783751342576058408) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866551) (lf 765686710423339016) (lf 140200551866551) (lf 140200551866551)) (lf 7181492323) (lf 3441003)) (node (node (lf 11476983971) (lf 9150422830154240180278) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8191327228716233981974) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8486529206778466173004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 51132995625029) (lf 3260681)) (node (node (lf 9731940489) (lf 8412634117704157593628) (lf 9731940489) (lf 9731940489)) (node (lf 3557187621) (lf 9150621013826612281444) (lf 3557187621) (lf 3557187621)) (lf 1826911) (lf 3227975)) (node (node (lf 10478164982626875817996) (lf 9150638995239772962856) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5033746499) (lf 7305577262904345001996) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3473779)) (node (node (lf 99517145063557) (lf 8265123229802647207990) (lf 99517145063557) (lf 99517145063557)) (node (lf 1053962173263995074) (lf 7674701306558673305632) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 9372022478413690945710) (lf 128654135607336))) (node (node (node (lf 1188972292462395396) (lf 126458870415456) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1351106279510409228) (lf 9150566961834990714964) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 52232641470535) (lf 3162395)) (node (node (lf 10403094675) (lf 8634058096983858167836) (lf 10403094675) (lf 10403094675)) (node (lf 991287) (lf 666609718919331852) (lf 991287) (lf 991287)) (lf 140202833862815) (lf 3342673)) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 15369674949) (lf 7969732107153134878732) (lf 15369674949) (lf 15369674949)) (lf 66528037642341) (lf 3473789)) (node (node (lf 96218610196643) (lf 8486421110491804434490) (lf 96218610196643) (lf 96218610196643)) (node (lf 114362968211596) (lf 7969786164642314584102) (lf 114362968211596) (lf 114362968211596)) (lf 1007699) (lf 102266661453876)))) (node (node (node (node (lf 286731) (lf 128655075131446) (lf 286731) (lf 286731)) (node (lf 57727649128487) (lf 8634103149472806371386) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714439) (lf 8191291221909447508030) (lf 16040714439) (lf 16040714439)) (lf 8121032793)) (node (node (lf 385041) (lf 9150341751067296202780) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 9372026969911710318676) (lf 11745452199) (lf 11745452199)) (lf 15101272279) (lf 3309867)) (node (node (lf 100615985488019) (lf 9150666010240467468316) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482925) (lf 5903624711100845686792) (lf 1482925) (lf 1482925)) (lf 12986944727638820388896) (lf 3424613)) (node (node (lf 123705863938193) (lf 8265096207105371308084) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564335815) (lf 7969714097152671875092) (lf 14564335815) (lf 14564335815)) (lf 62129856929895) (lf 1080956277062172683))) (node (node (node (lf 872488965) (lf 126457528238156) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 8265105227498765598796) (lf 97318121824393) (lf 97318121824393)) (lf 132505178579089) (lf 17114718399)) (node (node (lf 1695903) (lf 8486322014807327686684) (lf 1695903) (lf 1695903)) (node (lf 97318390276241) (lf 9150612001129799385178) (lf 97318390276241) (lf 97318390276241)) (lf 14698496154) (lf 3244351)) (node (node (lf 120409073868947) (lf 8265096200508301541416) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019321196298398) (lf 909801898499457032) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 13134604255219359170628) (lf 3244399)) (node (node (lf 55528357437477) (lf 8486421108292781178934) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 7305631313796454940698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507192058031) (lf 139648446742556))) (node (node (node (lf 73735) (lf 126458199326806) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 8634112166567665778764) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 102762974726248130400632852) (lf 3211535)) (node (node (lf 10805715081) (lf 9150503880653881835548) (lf 10805715081) (lf 10805715081)) (node (lf 4228309031) (lf 9371999957110039068772) (lf 4228309031) (lf 4228309031)) (lf 53332690001951) (lf 3162443)) (node (node (lf 10805813403) (lf 7896017206044386557996) (lf 10805813403) (lf 10805813403)) (node (lf 111063963566275) (lf 8191020978444014092300) (lf 111063963566275) (lf 111063963566275)) (lf 13208364209916567371814) (lf 3408249)) (node (node (lf 6641602578041397330052) (lf 8855446061760190873654) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921869) (lf 7969930276531855818784) (lf 44535388921869) (lf 44535388921869)) (lf 62129856716849) (lf 98967589650476))) (node (node (node (lf 756683911430455428) (lf 139653010145376) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 792728653582860428) (lf 8634085149367948017748) (lf 792728653582860428) (lf 792728653582860428)) (lf 119311441649815) (lf 3293467)) (node (node (lf 46732801187861) (lf 8412724189696705167388) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 882782501033508876) (lf 1531963) (lf 1531963)) (lf 140202699612319) (lf 3277145)) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 765688909446594572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282196226605860044900) (lf 3383707)) (node (node (lf 127005338443943) (lf 8265096210403906191418) (lf 127005338443943) (lf 127005338443943)) (node (lf 6376005711) (lf 8191327237512327004198) (lf 6376005711) (lf 6376005711)) (lf 991349) (lf 119858847760436)))) (node (node (node (node (lf 548899) (lf 112162668904506) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 8855473085556978401338) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632502292496) (lf 8191327255104513048646) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007723)) (node (node (lf 385055) (lf 7822194192156302082076) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 8412724221582542372950) (lf 16040452263) (lf 16040452263)) (lf 16711885013) (lf 3457325)) (node (node (lf 963870385950048390) (lf 9150359772062875484200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228341815) (lf 6493992579054663139336) (lf 4228341815) (lf 4228341815)) (lf 123709622460577) (lf 3408231)) (node (node (lf 123156108132496) (lf 7527109351664846848054) (lf 123156108132496) (lf 123156108132496)) (node (lf 14027366537) (lf 7674755343157132083220) (lf 14027366537) (lf 14027366537)) (lf 69826438324303) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (node (lf 792726454291169416) (lf 9150566957436944203852) (lf 792726454291169416) (lf 792726454291169416)) (lf 132506252353681) (lf 3187075)) (node (node (lf 1140957193) (lf 8043618171436002656284) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328744) (lf 9372063002007264231514) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6241869901) (lf 3408193)) (node (node (lf 981886983818403986) (lf 8412724196293774934056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516145) (lf 5682263784414951669772) (lf 516145) (lf 516145)) (lf 1876164) (lf 3342703)) (node (node (lf 88255274414891845003001860) (lf 8412670160794827784246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129206375243971) (lf 8191327230915257237530) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994799) (lf 102265856147496))) (node (node (node (lf 1122439) (lf 139652339056726) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 9150666036628746534988) (lf 1417261) (lf 1417261)) (lf 14497259668) (lf 3326223)) (node (node (lf 14027071633) (lf 8412670146501176623132) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 9150639029324633423974) (lf 105015642742935) (lf 105015642742935)) (lf 105785658228184424664121374) (lf 3342667)) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 6125012663782550487052) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15503777959) (lf 3506553)) (node (node (lf 1368103) (lf 8855464076158700388406) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 6494001601647080685604) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792259289136) (lf 117659287601196))) (node (node (node (lf 614411) (lf 139653278580836) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8486529211176512684116) (lf 4228259887) (lf 4228259887)) (lf 14430036119) (lf 3244321)) (node (node (lf 117108525670533) (lf 9150593952646429409308) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 855771898385514528) (lf 32439015923739) (lf 32439015923739)) (lf 9371954918371161129118) (lf 3473755)) (node (node (lf 12819095707) (lf 8855464070661142249516) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 7305766414088694906892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13282196226605860028456) (lf 3506559)) (node (node (lf 6715398561535624495238) (lf 8855392020763685584954) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449731147) (lf 792726999885283370) (lf 7449731147) (lf 7449731147)) (lf 2089209) (lf 128654940913716)))) (node (node (node (node (lf 1597573) (lf 123157785346106) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 9371999934020294885434) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573325) (lf 972891875701358672) (lf 123709085573325) (lf 123709085573325)) (lf 208915397509212)) (node (node (lf 1187975) (lf 7527082315773431414812) (lf 1187975) (lf 1187975)) (node (lf 26941055115281) (lf 9150621006130030886998) (lf 26941055115281) (lf 26941055115281)) (lf 52232909840411) (lf 3244337)) (node (node (lf 50031738724379) (lf 7896026211044618059816) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 7453232278088559411208) (lf 69823216705591) (lf 69823216705591)) (lf 1013431976446263456) (lf 3309929)) (node (node (lf 2885984291) (lf 8264979114614571089974) (lf 2885984291) (lf 2885984291)) (node (lf 114362498449544) (lf 8191075027137100775446) (lf 114362498449544) (lf 114362498449544)) (lf 110621361578709332567638062) (lf 116558702215196))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8634085144969901506636) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3514795)) (node (node (lf 5435957257) (lf 9150422815860589019164) (lf 5435957257) (lf 5435957257)) (node (lf 1080961228892078224) (lf 9371981940512506298464) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510321693) (lf 3195205)) (node (node (lf 18143888236557) (lf 9150611973642008690728) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021586976) (lf 6272559594774731063308) (lf 175926021586976) (lf 175926021586976)) (lf 1892455) (lf 3457393)) (node (node (lf 125905692565667) (lf 9150539923744552026166) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 7969759139746015428640) (lf 129207314768067) (lf 129207314768067)) (lf 9372026984762366017710) (lf 119858042454056))) (node (node (node (lf 1122313) (lf 131956025983066) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8412679184486756958292) (lf 26941055082509) (lf 26941055082509)) (lf 52232775721043) (lf 3227927)) (node (node (lf 1543675923) (lf 9150539909450900865052) (lf 1543675923) (lf 1543675923)) (node (lf 104465886920854) (lf 9150666053121420951658) (lf 104465886920854) (lf 104465886920854)) (lf 123710025195727) (lf 3178833)) (node (node (lf 6375612447) (lf 9150422824656682041388) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 6125039685380314759180) (lf 15369543875) (lf 15369543875)) (lf 57731273498665) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 9371981917422762115126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 7969786163542802956324) (lf 114912724082885) (lf 114912724082885)) (lf 132507124760752) (lf 126455380754476))) (node (node (node (lf 95118293049477) (lf 139653412798566) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 8634112170965712289876) (lf 7449468971) (lf 7449468971)) (lf 66526426882133) (lf 3211559)) (node (node (lf 954848892909928580) (lf 9150611967044938924060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 114357464531024) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 53332690018385) (lf 3293535)) (node (node (lf 14966841503) (lf 9150666019036560490540) (lf 14966841503) (lf 14966841503)) (node (lf 15503777987) (lf 972854492306014220) (lf 15503777987) (lf 15503777987)) (lf 13355992209000575549514) (lf 14228185172)) (node (node (lf 8486322024707295297670) (lf 9150548933142830039098) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 972870984980430890) (lf 14027448523) (lf 14027448523)) (lf 2089191) (lf 102266795671606))))) (node (node (node (node (node (lf 286725) (lf 123157516910646) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 9371927876426256826426) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 1071953475720249392) (lf 14966972619) (lf 14966972619)) (lf 1761463)) (node (node (lf 918828892453732493) (lf 7527028272577902870556) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702695) (lf 9150639019429028773972) (lf 11879702695) (lf 11879702695)) (lf 123709622509781) (lf 3162411)) (node (node (lf 10256777044238822162438) (lf 9371981903129110954012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1532085) (lf 5903588682303826657288) (lf 1532085) (lf 1532085)) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 6509830173) (lf 7822338320538517733428) (lf 6509830173) (lf 6509830173)) (node (lf 14027382981) (lf 6125039689778361270292) (lf 14027382981) (lf 14027382981)) (lf 15973834922) (lf 16643981319))) (node (node (node (lf 1597603) (lf 139650460008506) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 8855392030659290234956) (lf 7046766601) (lf 7046766601)) (lf 14027432081) (lf 1720444884831944766)) (node (node (lf 1433735) (lf 7822239228152575868956) (lf 1433735) (lf 1433735)) (node (lf 62125695639569) (lf 8634085152666482901082) (lf 62125695639569) (lf 62125695639569)) (lf 14899962058) (lf 3473723)) (node (node (lf 120407060603027) (lf 7822338313941447966760) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833759) (lf 7969786148149640167432) (lf 140200551833759) (lf 140200551833759)) (lf 1876069) (lf 3457387)) (node (node (lf 93469629776035) (lf 9371783759039157452854) (lf 93469629776035) (lf 93469629776035)) (node (lf 58829979623499) (lf 972859989864153110) (lf 58829979623499) (lf 58829979623499)) (lf 132507192090831) (lf 128653330300956))) (node (node (node (lf 13221666949) (lf 119861129461846) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 8855464088253328293964) (lf 129204227498147) (lf 129204227498147)) (lf 46734814781461) (lf 3293449)) (node (node (lf 10805715085) (lf 8486421093999130017820) (lf 10805715085) (lf 10805715085)) (node (lf 12148056213) (lf 9371981942711529554020) (lf 12148056213) (lf 12148056213)) (lf 53332690034775) (lf 3260743)) (node (node (lf 10478164982626875768844) (lf 9150666016837537234984) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13356277955) (lf 7453151215494289850380) (lf 13356277955) (lf 13356277955)) (lf 56631493189671) (lf 3506547)) (node (node (lf 125906229469349) (lf 8412724203990356328502) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053962173398212802) (lf 7969849211738563002400) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1974385) (lf 131952670539816))) (node (node (node (lf 1188972292932182022) (lf 128657893703776) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318390292645) (lf 9371927890719907987540) (lf 97318390292645) (lf 97318390292645)) (lf 52232641372183) (lf 3195163)) (node (node (lf 10403111059) (lf 8855419025868775440412) (lf 10403111059) (lf 10403111059)) (node (lf 434217) (lf 720652914045222924) (lf 434217) (lf 434217)) (lf 140202699612375) (lf 3391829)) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 738667311682322444) (lf 14295801989) (lf 14295801989)) (lf 62129454227497) (lf 3506557)) (node (node (lf 100616656707747) (lf 9371864826031473524794) (lf 100616656707747) (lf 100616656707747)) (node (lf 1695823) (lf 792724800862027814) (lf 1695823) (lf 1695823)) (lf 811091) (lf 112162266251316)))) (node (node (node (node (lf 548875) (lf 131953610063926) (lf 548875) (lf 548875)) (node (lf 2751782921) (lf 8855464078357723643962) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 936853183077679166) (lf 16040845519) (lf 16040845519)) (lf 1693419988130267224)) (node (node (lf 647185) (lf 6715389547731715719196) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 9372062998708729348180) (lf 12819226795) (lf 12819226795)) (lf 16711885015) (lf 3326251)) (node (node (lf 118209782145171) (lf 9372062967922403770396) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482909) (lf 5903651732698609958920) (lf 1482909) (lf 1482909)) (lf 123710025179345) (lf 3457381)) (node (node (lf 88521290514576) (lf 9150539922645040398388) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027382921) (lf 7010528441314304147476) (lf 14027382921) (lf 14027382921)) (lf 69826572574827) (lf 1144031961552699403))) (node (node (node (lf 1409359877) (lf 131955086458956) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 8486466156383682871372) (lf 97318121808009) (lf 97318121808009)) (lf 16175079633) (lf 140203773386943)) (node (node (lf 1695919) (lf 8855256896282189807644) (lf 1695919) (lf 1695919)) (node (lf 132503030833321) (lf 9371972930014716657754) (lf 132503030833321) (lf 132503030833321)) (lf 122060489179290) (lf 3277119)) (node (node (lf 837756402579759250) (lf 8486457129393218813992) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1144019321196232862) (lf 8191327221019652587528) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 13134604255219359170596) (lf 3260783)) (node (node (lf 55528894341157) (lf 7896161326730020814902) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 7969714100451206758426) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735759) (lf 94569274638376))) (node (node (node (lf 188423) (lf 128657222615126) (lf 188423) (lf 188423)) (node (lf 1053944579064430763) (lf 8855473095452583051340) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 102762974726248130400518164) (lf 3244303)) (node (node (lf 11879456905) (lf 9371864809538799108124) (lf 11879456905) (lf 11879456905)) (node (lf 4228309015) (lf 9150666049822886068324) (lf 4228309015) (lf 4228309015)) (lf 69825498701855) (lf 3195211)) (node (node (lf 86322065875085) (lf 8264952087519248678956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 666609717644263436) (lf 1613893) (lf 1613893)) (lf 16040911047) (lf 3424633)) (node (node (lf 8412490009117514285188) (lf 9150593966940080570422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132458688581) (lf 8191327234213792120864) (lf 51132458688581) (lf 51132458688581)) (lf 62129454063665) (lf 100067101294636))) (node (node (node (lf 106507) (lf 126459138850916) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8855446078252865290324) (lf 1433647) (lf 1433647)) (lf 14967038151) (lf 3391773)) (node (node (lf 10182836931262867980292) (lf 8486511165991677591580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576115755) (lf 76974069186572) (lf 34638576115755) (lf 34638576115755)) (lf 9371954918371161194702) (lf 3342681)) (node (node (lf 12819112095) (lf 9371900847131911159852) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 7969786150348663422988) (lf 1630279) (lf 1630279)) (lf 13282160193960349040680) (lf 3408255)) (node (node (lf 127005875314855) (lf 8412670162993851039802) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449747535) (lf 972868785957175334) (lf 7449747535) (lf 7449747535)) (lf 958565) (lf 123157382692916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116560715481146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 9150620990736868098106) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716465226540220432) (lf 972886378143219782) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1007707)) (node (node (lf 647199) (lf 8043555121041219354652) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 8486511197877514797142) (lf 16040583343) (lf 16040583343)) (lf 16711950553) (lf 3522861)) (node (node (lf 963870386419851398) (lf 6715425583125804515368) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341883) (lf 738665112659066888) (lf 8523341883) (lf 8523341883)) (lf 123709958062288) (lf 3457383)) (node (node (lf 123156108116112) (lf 7822257256844736544822) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564237449) (lf 7010483406417541988374) (lf 14564237449) (lf 14564237449)) (lf 110621361578709332567834702) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 119860995244116) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 9371927886321861476428) (lf 92919873962120) (lf 92919873962120)) (lf 8855446076609906966672) (lf 3252619)) (node (node (lf 3288473613) (lf 8264979100320919928860) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 8855464099248444571744) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241869853) (lf 3522881)) (node (node (lf 981886983952621714) (lf 9150593959243499175976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516129) (lf 5903624713299868942348) (lf 516129) (lf 516129)) (lf 1876132) (lf 3375473)) (node (node (lf 95119098552483) (lf 8486457137089800208438) (lf 95119098552483) (lf 95119098552483)) (node (lf 129207314784459) (lf 738678306798600224) (lf 129207314784459) (lf 129207314784459)) (lf 140203773485263) (lf 112161460944936))) (node (node (node (lf 1237127) (lf 123159932829786) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9372062994310682837068) (lf 26941055131685) (lf 26941055131685)) (lf 14295793812) (lf 3195157)) (node (node (lf 14027202705) (lf 8486457122796149047324) (lf 14027202705) (lf 14027202705)) (node (lf 12819292327) (lf 9150666050922397696102) (lf 12819292327) (lf 12819292327)) (lf 105785658228184424395685918) (lf 3375437)) (node (node (lf 2214846491) (lf 9371765739143089799212) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565910645915652) (lf 7010456379322219577356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 130857387475110) (lf 3539321)) (node (node (lf 56628003282983) (lf 9150611981338590085174) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140365) (lf 747687705076613156) (lf 51132727140365) (lf 51132727140365)) (lf 132507191877809) (lf 119858310889516))) (node (node (node (lf 1155085) (lf 128658296356966) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8855464092651374805076) (lf 7449485359) (lf 7449485359)) (lf 999917878962077846) (lf 3178789)) (node (node (lf 117110136348821) (lf 9371954881531346681884) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104751532957909034) (lf 999887086461632544) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 9371954918370892693662) (lf 3490139)) (node (node (lf 14966579355) (lf 9150611975841031946284) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504384708614) (lf 7969849200743446724620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1925227) (lf 3539327)) (node (node (lf 8486285992611741450374) (lf 9150539925943575281722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 855777394668585002) (lf 6375989319) (lf 6375989319)) (lf 2040039) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 125356808634426) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 9150666026733141884986) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206735) (lf 999917871512141912) (lf 15101206735) (lf 15101206735)) (lf 2089087)) (node (node (lf 1302673) (lf 7822230220953321111580) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 9371981935014948159574) (lf 62125695672361) (lf 62125695672361)) (lf 104576584825608357357961290) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 8264961092519480180776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 7969741112153366380552) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 123709555343520) (lf 3342697)) (node (node (lf 2886000675) (lf 8412553067204515938358) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 8191102048734865047574) (lf 118760544960648) (lf 118760544960648)) (lf 110621361578709332299202606) (lf 119857237147676))) (node (node (node (lf 13221568645) (lf 128657088397396) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 8855446073854818779212) (lf 58827831877675) (lf 58827831877675)) (lf 5839151171) (lf 3178761)) (node (node (lf 3288604689) (lf 9371783744745506291740) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 9150639026026098540640) (lf 3959857203) (lf 3959857203)) (lf 6241820749) (lf 3227973)) (node (node (lf 15944730714125) (lf 9371972902526925963304) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 6493920523659648335884) (lf 1597507) (lf 1597507)) (lf 57731273482311) (lf 3482023)) (node (node (lf 125906229436579) (lf 9371900852629469298742) (lf 125906229436579) (lf 125906229436579)) (node (lf 981897982156300482) (lf 7010555469509138186272) (lf 981897982156300482) (lf 981897982156300482)) (lf 8855513644349823500462) (lf 123156577386536))) (node (node (node (lf 9740061023700435124228) (lf 136354072559706) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351106279510458404) (lf 9150548947436481200212) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 52232775721031) (lf 3277079)) (node (node (lf 1812111379) (lf 9371900838335818137628) (lf 1812111379) (lf 1812111379)) (node (lf 450613) (lf 9372063010803357253738) (lf 450613) (lf 450613)) (lf 140202833862875) (lf 3211601)) (node (node (lf 2080595991) (lf 9371783753541599313964) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 7010483400919983849484) (lf 14295867589) (lf 14295867589)) (lf 66528037642343) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 9371999931821271629878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362968260804) (lf 792723701350400036) (lf 114362968260804) (lf 114362968260804)) (lf 132507124760752) (lf 136350985551916))) (node (node (node (lf 112710479093893) (lf 136355146301546) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 8855473099850629562452) (lf 4228243495) (lf 4228243495)) (lf 66526963769431) (lf 3227943)) (node (node (lf 954862087519248530) (lf 9371972895929856196636) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325099) (lf 118755511042136) (lf 12819325099) (lf 12819325099)) (lf 53332690018337) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 9372062976718496792620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430101703) (lf 6125012668180596998164) (lf 14430101703) (lf 14430101703)) (lf 13355992209000575549482) (lf 14362402902)) (node (node (lf 1384489) (lf 9371909862027747311674) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 7969849220534656024624) (lf 14027448519) (lf 14027448519)) (lf 2089175) (lf 112162400469046))))) (node (node (node (node (node (lf 548869) (lf 125356540198966) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 9150593969139103825978) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 882809987549134910) (lf 16040714443) (lf 16040714443)) (lf 1144050660230742198)) (node (node (lf 918828892453707908) (lf 7822176177757792567324) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819243183) (lf 9371999948313946046548) (lf 12819243183) (lf 12819243183)) (lf 14564384981) (lf 3195179)) (node (node (lf 10256777044239291965446) (lf 9150638988642703196188) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1532077) (lf 7010393326728413020168) (lf 1532077) (lf 1532077)) (lf 12986944728738600517664) (lf 3375461)) (node (node (lf 10625756950164884652048) (lf 8265060178308352278580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564253893) (lf 7010483405318030360596) (lf 14564253893) (lf 14564253893)) (lf 15772237994) (lf 16644104312))) (node (node (node (lf 873787397950718084) (lf 123158993305676) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 9150539935839179931724) (lf 97318121824421) (lf 97318121824421)) (lf 132506252353741) (lf 14093884496544365527102)) (node (node (lf 1695879) (lf 8043600157037493141532) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 9150593986731289870426) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14899962010) (lf 3506491)) (node (node (lf 120409073885339) (lf 8265060171711282511912) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 792708308187611144) (lf 860289795624386718) (lf 860289795624386718)) (lf 55531981545509) (lf 3539307)) (node (node (lf 1351717) (lf 7822338321638029361206) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 6125039693076896153626) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192090799) (lf 131951865233436))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715875) (lf 9150611993433217990732) (lf 129204361715875) (lf 129204361715875)) (lf 48933972254741) (lf 3326217)) (node (node (lf 11879456909) (lf 8633995046589074866204) (lf 11879456909) (lf 11879456909)) (node (lf 12148048020) (lf 8855491123045232099428) (lf 12148048020) (lf 12148048020)) (lf 69825498701915) (lf 3293511)) (node (node (lf 88521223397525) (lf 9372062974519473537064) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 7674512144379207122956) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 3252619)) (node (node (lf 125906229502117) (lf 8486511180285328752694) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 8191210140623480274976) (lf 1679437) (lf 1679437)) (lf 62129856913489) (lf 136350717116456))) (node (node (node (lf 11342520453) (lf 131956428636256) (lf 11342520453) (lf 11342520453)) (node (lf 11611234469) (lf 8412724220483030745172) (lf 11611234469) (lf 11611234469)) (lf 122610110881943) (lf 3244315)) (node (node (lf 84672462880915) (lf 9150566931048665137180) (lf 84672462880915) (lf 84672462880915)) (node (lf 991285) (lf 720652914447876108) (lf 991285) (lf 991285)) (lf 122610245099679) (lf 3424597)) (node (node (lf 6375858207) (lf 8486457131592242069548) (lf 6375858207) (lf 6375858207)) (node (lf 15369543813) (lf 7010510422517748121612) (lf 15369543813) (lf 15369543813)) (lf 66527500738601) (lf 3539325)) (node (node (lf 127004935774371) (lf 7896161328929044070458) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465227) (lf 8191210143922015158310) (lf 5436465227) (lf 5436465227)) (lf 679987) (lf 116560312827956)))) (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 9150611983537613340730) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 8191327250706466537534) (lf 1712209) (lf 1712209)) (lf 2040024)) (node (node (lf 253963) (lf 6862963500321660567580) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 8486484176279750525014) (lf 16040452267) (lf 16040452267)) (lf 15101272277) (lf 3375405)) (node (node (lf 819742003734659206) (lf 8412490009113151242280) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1417373) (lf 7969714090555602108424) (lf 1417373) (lf 1417373)) (lf 123710025179297) (lf 3506533)) (node (node (lf 1008894837821505680) (lf 8265105214304626065460) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564253833) (lf 7969849205141493235732) (lf 14564253833) (lf 14564253833)) (lf 69826572574823) (lf 1117015860944044043))) (node (node (node (lf 2483101701) (lf 136353133035596) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 8486484170782192386124) (lf 792726454291169416) (lf 792726454291169416)) (lf 15101206673) (lf 140203706269886)) (node (node (lf 927837191354318982) (lf 9371765730346996776988) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030800529) (lf 9150621008329054142554) (lf 132503030800529) (lf 132503030800529)) (lf 6510321755) (lf 3309887)) (node (node (lf 981871590655615122) (lf 9150548923247225389096) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1144019320927797406) (lf 1071931485487693832) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 13134604253569890156580) (lf 3285391)) (node (node (lf 55528357404677) (lf 8043735279319965663286) (lf 55528357404677) (lf 55528357404677)) (node (lf 129206509478091) (lf 7969849208440028119066) (lf 129206509478091) (lf 129206509478091)) (lf 140203907735727) (lf 98967321215016))) (node (node (node (lf 319495) (lf 131955757547606) (lf 319495) (lf 319495)) (node (lf 1053944578930204834) (lf 9150621000632472748108) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311307415701) (lf 3260687)) (node (node (lf 14026940553) (lf 8043735265026314502172) (lf 14026940553) (lf 14026940553)) (node (lf 3691307031) (lf 9372026978707803340900) (lf 3691307031) (lf 3691307031)) (lf 69825364451415) (lf 3244363)) (node (node (lf 88521223348365) (lf 9150395803058917769260) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 8781316788803793485836) (lf 55531042086981) (lf 55531042086981)) (lf 16040911015) (lf 3449251)) (node (node (lf 8412526037914533249156) (lf 9371954895824997842998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 972865487422292000) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792662138960) (lf 102266124582956))) (node (node (node (lf 221195) (lf 131956697071716) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 9150593983432754987092) (lf 3288719403) (lf 3288719403)) (lf 122609976533143) (lf 3490077)) (node (node (lf 117108525670547) (lf 8634085118581622439964) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576115739) (lf 972858891627593748) (lf 34638576115739) (lf 34638576115739)) (lf 8265145767599913156766) (lf 3359067)) (node (node (lf 14966595743) (lf 9150548925446248644652) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 792710507210866700) (lf 56630687883331) (lf 56630687883331)) (lf 13282196222757368004648) (lf 3441023)) (node (node (lf 100617059360931) (lf 8486457139288823463994) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 1071947978162110502) (lf 5302214727) (lf 5302214727)) (lf 958549) (lf 125356405981236)))) (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 9371981919621785370682) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396716473473078771728) (lf 8191327257303536304202) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1007675)) (node (node (lf 647215) (lf 9150359765465805717532) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 9150593984532266614870) (lf 1450033) (lf 1450033)) (lf 1117015867454570708) (lf 3178801)) (node (node (lf 7896026205551422750854) (lf 9150395800859894513704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341879) (lf 6272640657369000624136) (lf 8523341879) (lf 8523341879)) (lf 123709958062240) (lf 3178857)) (node (node (lf 1335331) (lf 7896044233139708969014) (lf 1335331) (lf 1335331)) (node (lf 14564335753) (lf 7674566193072293806102) (lf 14564335753) (lf 14564335753)) (lf 110621361578709332567834670) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (node (lf 96768366002312) (lf 8412724216084984234060) (lf 96768366002312) (lf 96768366002312)) (lf 5839167571) (lf 3318163)) (node (node (lf 2214731785) (lf 8412553052910864777244) (lf 2214731785) (lf 2214731785)) (node (lf 1080961229026328720) (lf 8855473106447699329120) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6510321749) (lf 3547567)) (node (node (lf 1286173) (lf 8486529186987256873000) (lf 1286173) (lf 1286173)) (node (lf 4228259873) (lf 6051198665889813790732) (lf 4228259873) (lf 4228259873)) (lf 15369535652) (lf 3408241)) (node (node (lf 99517145063587) (lf 8634031089679745056822) (lf 99517145063587) (lf 99517145063587)) (node (lf 129206509461699) (lf 7010510433512864399392) (lf 129206509461699) (lf 129206509461699)) (lf 140203773452495) (lf 116559507521576))) (node (node (node (lf 1368199) (lf 125358956118106) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8043744303011894837332) (lf 26941055131661) (lf 26941055131661)) (lf 118761551593620) (lf 3162391)) (node (node (lf 7674638256168252833928) (lf 8634031075386093895708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292311) (lf 9372026979807314968678) (lf 12819292311) (lf 12819292311)) (lf 105785658223678075989245982) (lf 3457357)) (node (node (lf 2214846487) (lf 7822257251347178405932) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565911115702276) (lf 7305604284502109274124) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 62129454243941) (lf 3187075)) (node (node (lf 56628540203047) (lf 9371972910223507357750) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249052438445024641036) (lf 7969759141945038684196) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175186128) (lf 123156845821996))) (node (node (node (lf 42334217805837) (lf 131956831289446) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 9150611997831264501844) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3195173)) (node (node (lf 117110136283269) (lf 8486529180390187106332) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909018) (lf 87969185464352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9371950412022486253726) (lf 3162463)) (node (node (lf 12819095703) (lf 9371972904725949218860) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511622) (lf 855760901994168332) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 61030076604459) (lf 12080701492)) (node (node (lf 8486322021408760414342) (lf 9371900854828492554298) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449731143) (lf 8781505956480817807402) (lf 7449731143) (lf 7449731143)) (lf 2040023) (lf 136351522422836)))) (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 9372062984415078187066) (lf 3288670217) (lf 3288670217)) (node (lf 16174948559) (lf 8781650096957661364312) (lf 16174948559) (lf 16174948559)) (lf 69826438225983)) (node (node (lf 1433745) (lf 8264952078723155656732) (lf 1433745) (lf 1433745)) (node (lf 7583703085) (lf 9150639020528540401750) (lf 7583703085) (lf 7583703085)) (lf 104576584825608357357961242) (lf 3326257)) (node (node (lf 85232590957989897410068490) (lf 9150404808059149271080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 747672311913824264) (lf 105015911309487) (lf 105015911309487)) (lf 6913040483) (lf 3359083)) (node (node (lf 11208532131) (lf 8486340043499488362550) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065672) (lf 8191210135125922136086) (lf 118761216065672) (lf 118761216065672)) (lf 110621361574202983892762670) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 131955623329876) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 9150593979034708475980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5839151123) (lf 3211529)) (node (node (lf 5436088337) (lf 7822338307344378200092) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 9372063005305799114848) (lf 3959873587) (lf 3959873587)) (lf 6241820701) (lf 3162439)) (node (node (lf 18143888187405) (lf 8855473075661373751336) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7010429357724455305228) (lf 4765294659) (lf 4765294659)) (lf 61029942616135) (lf 3359091)) (node (node (lf 95119098552453) (lf 8265105215404137693238) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053955576194228418) (lf 7969786161343779700768) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 9372026984762365821102) (lf 125355600674856))) (node (node (node (lf 1188959098322862084) (lf 139652607492186) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351106279510458380) (lf 9371909876321398472788) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 52232775720983) (lf 3293463)) (node (node (lf 1812127763) (lf 8265123215508996046876) (lf 1812127763) (lf 1812127763)) (node (lf 8120623157) (lf 9372063014101892137072) (lf 8120623157) (lf 8120623157)) (lf 123710025195679) (lf 3244369)) (node (node (lf 4228112411) (lf 8043699245025388494892) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 7305631306099873546252) (lf 15369609413) (lf 15369609413)) (lf 62129454243881) (lf 3416479)) (node (node (lf 88859811120685952419553286) (lf 9372062982216054931510) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968260748) (lf 855774096133701668) (lf 114362968260748) (lf 114362968260748)) (lf 16174940336) (lf 139649520484396))) (node (node (node (lf 774704907479523460) (lf 139653681234026) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468967) (lf 9150621005030519259220) (lf 7449468967) (lf 7449468967)) (lf 66526963769429) (lf 3260711)) (node (node (lf 954862087519248516) (lf 8634112140179386712092) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325083) (lf 1071978764957499486) (lf 12819325083) (lf 12819325083)) (lf 53332689952801) (lf 3342687)) (node (node (lf 1318945) (lf 7822239241346715402292) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 7010456383720266088468) (lf 15503843527) (lf 15503843527)) (lf 13355992207350703931434) (lf 15033491552)) (node (node (lf 26940786663461) (lf 8265123232001670463546) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966989007) (lf 8191327243009885143088) (lf 14966989007) (lf 14966989007)) (lf 2089143) (lf 116560447045686))))))
set_option maxRecDepth 524288 in
private def p27411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154087411580aa045208bc055022d044e02a8112822301540884c2580ae30926adc2951941327602a8c9c8d271cf43494d5980aa05ac0874ceb82be013c1688cea870701641c14d5782de13da340c2090d0132362d1862e8d5f1bf435746818172326a335c66b0d011aae1678c9a8cfb09f40af82f1191a0c7433e87470d551b4e35886d298cb00ec6324d5588460f72331c7570cc5354e011836a9aa305d46a24d4f82d602ba6a6c02506d5352e0cf81cc9a530a1415c46878d0e090a327c04f1a51026632780989a9303546a3c3fd015d351606a8d4387fe02ba450c317114134f620580ae8cb710b428e464d819a02ba324c04b0132012c324864d0eae1d1c31e865b00ba34f40804d418b96105269fc42d0bbd34f60fe82c903e534ee0388c889a731afc31e4d37819201fa69ac3431a0d321664280989a6709dc6464d3189821cfa697c0d51a5534b636086cd8eb21b32695c283015d34a616581e080c3012c04c86490eae18f4030800519fd020602180809a4f187c26b4cb7813232dc0814d2580ae0a140574d23884e177a68cc15f00de3462690c4f90825347e02080869a3b13e420b4d1b85a2326a68cc0df1a2f0b446444425884a02ba681c0b907de340a664c3e70096332268ac04b06e5344e04c86490eae1b6c20a4d11851e094202fc04b000e017a329c6530131343e30f831c9a1b010c03f4d0b8096040a684c3470789341e2bb83aa9a0b13fc32a4d03844618d602586349a03192404c40658096019267fcc9103b51d063af87410bd133f60258203005e0172643cc8700c933ee05b820904e2326a67cc04b00bd33de025803100bd33d627f841699e70274054861f0b3a33c62e282b89937012c66086fd0d02076400780051935330602586450cbe3302642cc8503bd1ab639786ac8ccf32e4333468b8dfa1a2a677c2890b85311e02a817908ce044235ec7470d791b2635886c88cd71bf4335464b8c96026232ac099082e311c32440ed8512175a016c02d009602dc09c805f0caa03b2676c09d056133ae06f8100847f0bc411f4c8180ae320264fc173193d33a6038823e99a30a1415846a38ebe1a8a339ccb90ce509a6063826919a1339e0d1828b04a1339630d874b0ebe1d7231dc63b0dd132061428c808de31d7c3784ce399721a223a6c74f0e99194632880988dcb1d7c372462589921892670c1730661053e062814e8ed31dac3b48c6e8cab19543ac863e80d7032c035497192e2133c4b74ca1880202ba31bc0c30c6d1a1e04c8ca10d0d1a163ab868499bf06742a381e099bb1d1c33e4cdb8ce619063a386409913013404c8cb702111a863b586a08a27034c28981928d331a1c34c82a698773224153473f8bd2186c61d873e99b317ac66bcc6f19ab186c61d876899a730ac3834cd1808201fa665c071009e067466582410cf632d63ac8686990b32d433e4679809e332a31bc03700fd18ce33c86810c6618dc31e86c719091b0e32680988c6b0264324864d0c6618d431e86c3190b32140304ccf8e8e1b0a666c6810dfa1b1a665c19d03b533261a18372998f0d0c2328378998b013401580b3195d330e02680b9043e0264324864d0c6618d431e865b1983017400181008d331d6434c4cbf82da0cb265ec3fb015d32ee65b8098996732cc04c4cb98e8e196a65bc65b196b1d1c3264cb38c9e317c080469d8c6e1a72642c00706e5053e0a78c848caf1d5c32b4cb1809a00bc05b8caf80ba321e04c8c870c7919a63978668995b05cc1964cab851a0cb264bcc970cf132a60ae8100994f1d5c33c4ca580a601aa332c7590cc931ee04e8c7a8d7f1d5c35f4ca381321994650c7590c95327e143832c993b0384087465d8cba1cbc33f4c9b8202017464cc657192f1d5c31e4c958c6e1a02649c76d0e431d7c3904c918d02026431b8650991f0a341264c8d833a0762645c0e50269322604c8697190f1d5c3244c85807e01fa641c057052232060cf81f298ff015c148819f03e931f63b8873b8ba218e631c873a98f7027c1964c798c4630b6616860c8657103c1ee4329865602a41944c778802170a63ac35d08a118ee31d875298e7046c0a04c7182f60cb405684f498df184431246f5881e175a373c74f0dcd1a9e37a87050d4d1bbe3b586ee98db034415846b9851a0922318c28b049500561a880150d721d5c3184c6b876a0f72634c7690ed61cd2133c1a104ce0922633c46f01cd319602980cd045a01aa622c349188929362018349078929165228a4d0aae158c5274a4d94a615645264a45948e29142ae8a4298c70a9c33c87570d2d063e05080ab031d31863628c5f8e5e197262ec0a7004d316e2f6853118b3186c385874f0ec1315e20283c498ab17cc2fb84ec98a7175c2ef828918a310340574c4f82de13ba37bc7570ded065607080fa8323065404e8190989b12543074c4b81a20ada624c6bf188f1d5c36d4c4588060ef2621c1c50a7113c61a38c4289db13c405584ec98870f6c620c3fb077930fe2598615074a30f624e861b0dde30ee3b5875a98730a3c1264c378346092261ac74b0e131d7c3844c338c361a4c39e87628943185425983a5094130c62a88c24985f107421780ae985b1d24615c76b0ed130a614f85d2984f185c15f831305e930960d1828b03f5308e2578615098a10ec24e4c21853e0972306c5eb0c19) (q (ReplayFast.packedGroup 6 0x1ca42f0852c96ab2dfc09f8b549c8f04e409d8b3e9c8b04f45b04e438516068c0fa4e419932040271fc285033e089c0fa4e3d8c22164471dc7291c731db43114e37847a1d6c35082f49c6b01c41378650886b13d404e84349a5b0fbc1a183791a5a0eaa719c50f09e938c606a84349c5f0fcc1a1854706f138b62a383769c57037c65b4e29894e0f12713c27d02ce1b0a712c4fb09a9388e0b98301025938860688e1f82da02ba70ec0d11c3705bc0574e19850609945f2c1a104912c9e70c8b27041a2f9270cc221040e087c58f47698ed21d2270bc5210a5d38561e583c91681384e2e886390ea136ae6d583709c23034c0628b469b670fa46d983769b2f15dc6cb4e0f8aa207ea706c7030ec5382e2bb859a9c130a340574e0781b6037c5994cb7809a32da702c26f033609541204e0387ee14fc1b94e0182e2039408b4cbb82ae32ec0834dff82e60c04146832685770c0435c42b38576027c1594bf7847a16345fb4dfd8a3e14b26fdc43708f2112a3b7c4370edd37e62838df78e061dca3b7c4790c4a112c373876e9beb0c5c63740ff81c604b207ec0ff002e03f26f9c58d0c4537c61ae84569bdf0d342244ded8a561c2c3914deb8ec218e42e940c98192020a6f4c3b51b391b6636c83d69bcf0d7422a4de58dca1c2429585e50891378e24784529bc307141634ddf8ec21c942bf4ddd876a12aa6edc48f08a1376626184a69baf112c6eac6e90ec50be618a82f89ba70ed42524dd1824e129a6e7c3630a653736338861a9b971aec36e4dc9884e175a0c5c18b0a3116be2d780ae8317062c0c480ae9b8f0d341ee4dc58e4a1d826e1c48f0a293396672860c85f70af417d4dc180e601c46de4dbf8e9a1c8a0a1c185028536f6290857e99c30a341808ce09b77013c3638ccf192a1b0c00581da8e8701cc1f987048e2b0314057454b8a961c543a14db985e20c721e0c3c1078a0d1c1f14db7868636d61b98db39a7201726d8c16f01a6350a06ec04d08ca037463081089b5f00c405c822300b936b601883731b5734e467c4da98512175420085bc9b4f03946ac4da582e203940964da38b8e14fc2cc4da1859a04026cfc16305a204026cec4d90949051e0718169028e04b26cdc60b0ae1366625281309b2f09540cd86988d1309dc0ce82f105a21a226cac16b0325364e22f81089b23008c2a683829b1f03440c6468780e209e41788686992f325c0ed4ceb85a233ac32e81d89b1b33340ed4d8b841a34ca6c4c02f00c51a2634482429b0f10241c14d8582f2043a6c1c30f056136061658d329a9f01546a74d7f8932047a6bec28702f63512628c17b18a135ee2438c749af30cfc1b84d778b4a02ba6bac459022135ce01d806a9ae318f40324d5b82ee01546ad4d6f992e018a6b6c1db1ad7004c1b94d67881a359a6b4c2c903bd336e13885410b921662628c29518a1061e66d81869acf18b46b04d65859e32a2339c4fd08be061c339810298c709c42a085c918c6076a1aac1db0cf61a0c35d86c90e3a0d541ba847b0add358e23281089ac30a542e04d5f85920c9a6aec345070533ce64a864500c91a2667986889a93150c69ac33f06e5349e35a861a9a330b9c3fa4d15852a34f2685c35f0a65341e21185de8d3309bc34c82409a0718b414a832e9a03195c6544cff85d60c9a67dc05d193232a267ac0cb0072329236cc6d90ec51446288819299e733746994cdf8c0a044266cc1df199b33341b94cd78c820172324c0570c91332e1fc8cf2998f013c67f4c85809e3212662c61119ad32c60398d028c6701443194c7982ae32c2036c06d198919f6027867c847f01c411f476b87d633d23b3c0731a0d1d960398d348ebf0fe4693475d84fa34623acc05119bd03761f88cc6805b037401647578c2233623a7c0591a911d1e0ab8d0a8e7b055c67d473387d23452398c27719951cbe3088c7880bb012c02e40638096018a2bfc6130afd15f6309857c8af7184c2bd449d8c2a1272297c5ed0a5d076602781d8848301c4120411d80de047208fc06f023d0dd6028837486e701441b943a980e60ea21b8c05106e10de6028837886ef01441bb41dd809e07720f0c04f03c1076e02781da83bf013c0ef4109809a0422081c04d020504160268104820f01340834101809a04021d3c073074d11362f7844c889717bc225424380e2090a1d5c07307551886308862085eb185c17a449f8c2a127a17dc61705f50be630b82f885ef185c17b44498bde1122311c6110c45189e30886268a6317b4298452b8bda14aa296c5ed0a591c2e3a7870a8e531d7c3ae46918ebe1a42336c75f0cd91c663a387188e0b1d5c68046cb8eae1ca235bc7570d951ad635b86b48d531adc35446958d6e1a52338c6b70ce11c0e38287028dd31c1437446d98e0a1b62337c7050cdd1c9639e87248e2b1cf438a46d78e7a1b5a386c73d0e191c7e3b5871e8d631ac4399471d8d621c7237fc6b10dfd1bb635886ec8dc71ac437146fd8dfa1cc238dc6fd0e351be639786f88dd71cbc37546bb8eb21aea33bc7590ced186e3b3861a8ec71d9430d475d8eba186a3adc75b0c351d863b1861a8e8b1d8430d45e98e8a17a23a1c7430bd134ce0278d329953037c0268ca88c4b1844312406b80a601aa618c057186107ce02b81f283f7015c0fd41f780ae07da0fac05703e907e602b81f8821f) (ReplayFast.packedGroup 6 0x141246fc4b1096e237a791c2ad1a7d3c860bf851a9e3f16443104f1d8872392a78dc34f1bc90316062807e930703b44c14f198b12176a78bc46516953c5621685da9e271c6c3634f11896e22a2076c0ed0bbd33be2eb8cef0bbd1236264848c9e1f02a40c64e4b8bde392a786c0c70bb53c2e21385149e130abc15480ae9e0f06143f64f058846175a781c60319012a4e23d847f15253c0629185910af5397672e85d6944310b42eb48c18e162eb2130cc3304c11b6603b86d8917f230451088bf09722342510c4bb09822882460c4bd096e12fc4604eff91b613045134efd87f6145237ac5890de93bee20785149df316443114ef787f60efa6eacdd508993bd60c28ef38992398a778c34908060efa777c399007a0e7a4c1c4070b85245e48b82e113053bb630985211dd731642964ee9852a1772739c6130a4239ca76ec18510c136fe7338dbf1db93b9e2678cc49dcb37dc2824ee3830a1e92391c7230e161dba0a3c1470a2d3b8618b86229dbf07b42aa470f8dd21c3a76ec55d0c193b6e1af85388383070429a4ed99b9a051276bc51f0aae39326efc5231bbd3b562c786209da72a0c2c78a7a9da309f43554a7d8b1a164453e4a57898e132452b4ecf899e2a52689c0c11a253b3621183e29a4f349c19d4ecb8b162a02764c315141d12363128df709193b1e6158ec48ee3163439747258e4a1dc4311498d8bd617bc4c64ec58b1e188a761c16903193b060b480ae9977013465d4ddf8c26377a75fc1850a153af63088ce49d771d2c3064eb987161552419c47d106505060c281409d6f0d841f14eb58fee0b8c3f04eb3851e16fa14dc26f05350f6626083d88ce7056c339468782be1a1a758c0bb1d2d3a3e2038e8e80bf02ec02f46ab841a1aaa713c04f1c4d10d61ff84349c4b0fac7124db3817636ca06ec16501b936e613c8db89b470fdc6d14ceb84fa33aa6c8c40b1b21318e1058c628d0309c43404eaf81a23652346c1610d19364e0b28d929c5b0fdc7164e21850e3882719c16f1c6536860b18da0847f09e411f476b817e1daa3b2c3ef0ec91d7e0b3875e8eb309ec3ac4e8982ea3a22097c175025d3ab62ab8dfc9c1f0a4c7074d0382f6340a6fdc4b71bf53a161468e84986f0a2c61b4eab8a8e18ca093c12709510bee037807105f53aa614780ae9d4f121c2284ea5850a07e2751c19f03ed0b7e16f81dc9d4302e43194e9f993233e2640c22719013a7619f83748c670b7c3194e9b833208040ec44f3881a05ec31684f2853b067414e4a098ac615745044e4585ce1f8a5d6c34f1c2d2d665ac8e45175920d641a84b50f3520b6437882d069e20fa74cca7f069e293a74bc503082d3a5604b809503b21974083419580720652749c1a103993a460ba80fe98e712d46394c2d985a1882747c5811c5118c60d186309d1b09f41658c8486a700d429483529d170cb42ff83269d13101425184f29d0f0ecc2c14d8381a2360c0c64e598aaa0b6430081168b77067c0fd45b98b7202b42dd46678cce047a32ac2730182173432a4e0d8a8e39620ffc19903fd142e706850a825f128c0974e8585fa099a71acce90d1638d2741c2c91bfd2d6609f813916b13a060b28e7f88ca040a39ec2d10e7939f611e8c268a93163c2a44e53833a331a33cc2770cf107fe0ff8e7899fb12c47294187830e33f273dc6cd0cf538ae28f852a975709f468d4b5f82ae2cc25abcb57175604f45af4b57827e04e45ab4db58cae0402586c3b50b052c2e18a8c6e961305747154b0596062c2c580813b16112c0e5818b05027a2c32581c13f02722c0a6d6c1ad0a61123625b850685bf004c0028db4814f17cc2fc80a3014a0cbc16f80a700ae015424684f50f121de418b8b9e8ef710dc22442df85be103c02c8053073d1dce19f8dac85bf0b7c307448983c2197408442df8bf21de43bf85f30f1211dc05380a50146015c02a832f062e2e7c63784f50ee61224381877b096e14120d9c1990d821b1c33b8c950e3606cc0ee82df0add017e32186c500be0dc273cc271198d18ce31981da9cef0944183824a9ceb066472cc27f03b5335e66b86de86a30e9c1a886bd0d9d343e3d482e70f291cc61a383bc8d1b126c08f464b82ce0a0468742a582ba037c0844149818a052403f42a18946311214ec27703c10a6e028854700e615dc0ce829b198e076c398868305421ac42cc429b853609043468cb50d62192c152859885370a7414d8e590b3139ce3b087250af51bce39286f287830f041ef4e71874615ea737c055015d39b63e680770f2d39ae4048559100d39a6384852a8edf148429545e582da3822222c5e5088a14ba36bc4b70edd0f861da83e087b301dc3b086d707b1399e2c585230af50d9e1ad8367004d354e00b8d528087010c04347398e161ce264bcc9700b9399625b85ef057e0c6c71b4be78a3e17b439f4b9f973e0b3c5f34e639c1a141a730c4210a39397e61586228bd317a437484489cbb16243114e5b890a114a72cc6fd0ca1395e5bb825917bd3956290852c9ca710e42254e518a4208f41d2857e9c9f1d8431c85ce8d4b1c94352473b8e761d82726c7610e1a14aa723c7250af936de1f78db69b8b37142be4e378c2e38da5aacb551753391c5c3813d16b92d565aa8ba8975f2ebc5e2813b16e918ee31d844a9c9737542244e498bd618343a58b7f8e12))) (q (q (ReplayFast.packedGroup 6 0x402e20283bca01303d422950078fae11fc3e850059f261f72801c5a50b0940067628cd31d591a9e0238fb8893f1a9c24f44258bda1092750c2711d413ffe0b4812c9a8303046a04ffd809632ba0e5c1cb060a1ae27fdc229033e07ca1a9c3c906a5362e1678d8a9ff30fd46bc4d43819e014c0bd8d429fef0a2c0574ff587de0d0c1b8412f81ca04ba7f9c15d0205358e0b28d629d6716047594ff18b4617627f7c5a30b093fb605c805c8167190c67c402b816600ac67d4feb847a15fa3c4c2bd05ed1df63c484c90ef92e7616682cb1739029605280a300ae015418282db0bfe0cb231dc63b0c193fa6207839a9b7315447cb41cf839e0c2c0e648df82be36e2340c2cf0d01233e46f88ce940b18445024b6d8c222db2665c281199506ce10d81b2996701346594187816e061a666c547199a38327f3c2cf041a04146d5cc9900c5017e02f8c5f0e8e00440018daa961301bc5844fe58bda1ca2282c5051bee31ba6eac5ef1ba92dfe2f68b7e9fc71c242984fe1891e145a7efc53303720d9a7eec0d3194116be2d685ae9fb70a2470e4fd989ba1462283c1850976141a7ebce4b069a14ca3b4c7690c1916fe04f80a10b7d3f563028eb48b570aa42d585da97fb0aa42d385da8187030c0414bbf977e2ff419c8bc49e3b12c478e4fd385b6089c29a4fd183ca06927e7c4c30a2d2a9e18a87fa952f05ec1964a59952e29645534f479e8e1ebe17387ae9f9b38dc54f42f9847a0be25f8c5a71f92177212ec23d04b92f6e26c84a697af0e947954b6d8c2e184c50d4a058c2a185c5024b698b4216125b1cb6317e22db412c8bda96c72d8c12a825b16d12d8e5b1825717ad049609284a69f970a0c1264fbf815a3efa7e4c283051216127e3c28304913f1618a87b29f8705c40884ced815233b27e0cc7b050e0ac27dfc0a105613ef60d0824e9f7705c4072810e9f730d1c0134fb7820600243824fb581b6040a120c5770481335604e8cd4931b17c44c64fb3852207d27a7cf4f09553ec614a85c29f5f11945844fad943e0c4c4ef4fab8b06161c0d08f9a9f530bc43d94fa785d21f2266fccdf05b53e8e0928fa31f4b3d4c2554fa3894a129c1df812518b93e8609184a69f3f1c7c2be4f9d862a27d27cdc5870b4e09227ccc09f0142170a7cbc29303e92a4614981fa94b313245484a5794ae29627caca190b222852077c02701de114a7b6c88305ce1fe24cbc315062e265a5dfc333066a2efa530c3131049296652c84cf14c121567b68855099e211a42fc85f098a214a7a3cf470fed1ebe17487ae9e8b203c17087c69cbf397c4dd4b2785c60ba43d849a3862e0c544d14b19964e0894110820f1631245e0c981508d0f06743434915862a3b12426c84d1e8a245a426c2e7122920f641e847b10993e4e3e8847b0fa53e462678c3e9f1f182475a4f8d90ba12cc4174f8b813e0274197499192f206b44c8457b8a4215ea7c4c4c31be939763b68e5c9f0f0e04245839c9c271634709860c9f0b122c32d4dd189b23742377c6ef0eb5391e723826299ab028427b4a33862e33547624a27946612c42598a269467298c25e8a328de7155c2c58eec883710a420d80ae89431bcc2504f8388fa212252dc47d14b5270e25889c29f03173461d4d5586ba355254cc47b15313dfe2f3849e9eef16347bb4f7d890e114a7bdc1b70386009a7bcc2e310053da67b48c209eef158c776c5ed0e521d6c77687370e3e174412a8f6a8e471c8c7b54e3584de38d27bac0c10b9609d461d48c18bda184c4604f73855e10c42ed4c358c1a30d472a4f7188f6211a72fc2e310811cd672f87349edf130c6624df99bf231ba649cf6b1926189a76fc3811dbd3db626384c910891c963928f6b8a4215f27b4ce471ca93d9e3098c590edd391e34a8710884b1d842908e46883310642124f658de615ea69ec0591a79230646087449e9b0d3c7a64f638bbe31941cd4f618bda3bb27afc0a109e90cae1d1832a8deb1c043b686f49b8f0e8c6e34f5d853e1cea377c6ef093d1bd626486f49dc316347704f5b853e17427acc35f07b93d5e25c84b713093d56394876d0c413d4e20283be9ea316b420f85d6922b0b8c17489149e8f0b943e34eb59e8e3ad21d6c3ff075a0f727a7c40509e93d3621b8e4a9837306c5e784ff18393d2e291858b0af93d263f6847d0fd1302e7a48c0b0a062f1a7a4c4fd09f62f0a604cbc5181213fc6074f4785ce0b744074f4585ba0b9448f4f43868e0efa772c4c908fa3b943104f1d8c2a3c727a0c3e30c6e0e6a463c4bb0972231a79fc3351989238e25d84af11c5050625d81409e7b124c3074f3b862e189279cc2850bb128fe79c84b3095e28fa79ccaa7097228ca79bc03f018e01fa54bc4cf098e2a5a6f6cded154e12d44794ded895e12ec4734a418a423c042ac8dec946b290425784b91469290652084b315513cd661a860c99cb17ac672414380ee050a0dcc1b90a693cce25c88ec837706ec29a4f31831a146251bca37119612e44794a37898212ec51f48c3946e12e425d88c2946f28dc26088ea9e5f3cbc52084c111e93cbe25c84bb11993cb679689870982227a796c4b90976226a795c5910e4a3c02468c9af095e26c2467c8cf095e12d446848cf94c212ec4674f299e02324c78f4f27887210dc5484f258a3205fc19d48df897e237a37ac6210dea) (ReplayFast.packedGroup 6 0x11bc7e14dc180ca2c0268dcd1b1661368e30e84f49a9706045a64697842a2cda0c0c2210301132e19b8b3e830314fc13a85cb01820fa40288ae115c606041b986c7199e1c6c37e86df0ada368c2ce8d41082e12e47f2875b0eda1c7c6e086c30632133463741818b9609d4060853f07d20144006818106ee1b1c667871b0dfa1b7c36185710b3a350420b8319099a12e43ab4181801a172c13a80c10a7e0fa40288ae103021b7c39586c31a82105c2ce84b909960c646624181867e2d040098007001a172c13a80c10d2e0a9c129853f07d201445708ae30c82337438c805d03b615b42b88b011672149401e8d4b166e095459d86310aea368c35886cb0ca61b6c6a0841709720604265847d1cc5352e1148d4a8d2f14fc13a85cb01820fa434d86970d3e333c36586e31c060ddc6d1859d1a82105c19e8343099215d41e38b451ea62d2a3b9cb3d04ea172c1f481fd01822d3480490150d3a0a9c129833306722cfc59a816d0ee5405636386451c06001c02e4773970a2ce4148819f0a7e1c6c37e856d0b3a149430e8773065a2d041829014a013016c11c4fd586722cd2604c20f16992f2e2ce8e250df21cb25ddc5c70b922d1c59e82870e9d2e6e2a3833f07ee0de25cbc2fd061e1ae2192c2af0bbe033c11c406d8aa20a4c205806d172e0e0c8138324972f17dc5cb4325804a07ec2c383250b852e5e03682d5172d2e6603383a0972f17f40368329060a3ad24f6c31513d9276e50b831313b5275e4eb831314212e4e18b83151339267e18b8315133d29865308b0e8103422c0fc406d852615445c990270bfa17dc0a9809d1faa35ec243908d188a1814182900908a2139c25381f907120e14040816902e207f428a8c0900da407c18b8b0e80db41140368b0f059a2e5c27d8b9a961f2a9c408406d979a2d845878bcb17762e641f5827900d9302660490449fab0a4c2a88b93204e3f5400c90849fab0a4c2a88b93204e3f543028e0f0b7600847d6c30d01f60b1a4d1c9a31f59423e17189d6a11b15448138d7b090e3114228845309ce0d9481b8fa101f1338e11f8ce30549422e2dd8238a00f401c3ee50898bee3ad2842c60503f53f562a88b93204e17dc7ea4b938b0e42142a8840b0526170c1c180250bfe07ea1e9c82f079f0b9c3f243c987922e4c1e78b4687930f4c1e48b44a10f0bc41214cd78176335c80b50858aa20a4c20585fd0b0e170a841c40b1b72154401283829d333a64561508182ae41fe23081069d2f0fa474b507d8792405c2bb907b8dba1b341d450178792405a83cc27f0422018283bc64300c5382e1fc8c7897ab09ec7054b9f80220dc258fcb1f17aa08945884b1f8432086c58f4b9d973a2e7a83ac4b70976221a839c7bd030a1e424fec9bd062627da4e0c9fd06262702838cfc90b4e1762837c4bf0982288a7ebc3850a653e7e03b80eb02892d6621b8fd6927f2d6449f4f65891e196a24ec3631bb50e961d28f65093939ce2f68e7296b70c5471d468f84ba08f47cf868e96af123c63a413d827a2d6a49dcb5712753afe25d8ebe96432cdc2948b40962f2c5c2bb8b20a05b333c1b949ff804627a6255902d094923ce79a876e91a7236c25b88f2916712ec25b88d2916322cc25a84b1116122ce45984bf13d122d645a89ff097622ca45ac4b5095e22d2554c8e909762aa2552c4b9098222d2471c8e311de12d4552473b8bd6157439d506d852a1612835c869082220ba834c48b09b21452833c2e70fdd41962ac8876a0c7326408250618946313a82fc19904060772156c2ad1a0d417669c8062a0b707ec1174e4d8a3e393282cc47f10c5415e087802103f541561498236a0a70aa40f48236a0a33f6c2eb485f8862177a42ac85510be21aa827c611063638ea669cdf319a63952413c7d700ee209a7b4c23d1ed141360d58e54a097114c748c4ab1d2212926f2cde51d75412617387eca08f00fc043504590d20b8c402436986d211427edc40d1fb5410e20684050b054106247836aa07f05740aa81611735030e2b188f6806f00dc061503d9cb6121481dc04508a140e618d82bf05e917c62f785f10fcd40de07184a69d57109c1ee4b8b85962e2a66cc7a916a70b8c3cb4139827e04e45a94ccda002220a5c5c27d03bd2e262a1827d19b12e161fb8eaa9707056405f865297031454069851696fb17bc25f87289583158c7b3493b92762d0a49cc939167124fe5a48b8302762e2a49dcb8902762e0249ccb7d02762e1249bcb4116722d0c1fb8199067e33322b2c9370aca24ec4a28557128124de560893f1272157449b493f8ab2158c49f4ac18ac2159c2b48ac08acb1594566855f158515962ad856515a940c60179030a06b088c0325033805e33e2818c21500b93d0e1fd8f42a05f0afc17b502d82ea04b2815c17902291a2659f8b3116662ce43448b3a9b2b1fb43f484c90ff1302e0658d949813302c6044d599ab2005c035502983460a2c0f94ffb9ff600ec04f8ca49a5303346944fc381ca3f0a813c40306920e0a812c5411cea1a0c38e856c8367150c0d98372a04736ec1b99021801a004c663501f90d606143d5501d87f2167a80dc4dd094d044e0708112a0330a4c0fc4efd89b63bf42524d4d808e35340e8501787ce105280ac04703a1404e25d8e62a023130c2168dc284670e24119500f838a14d2806c5631c91)) (q (ReplayFast.packedGroup 6 0x9427dbc0110026040c32e81da9e2f1b143638c5f192a040c00781da9d2b1b7c36d8cb91f6d1936029864c86470c8c645c335167d04be09784a30612322a69cc22506e634e40324e6f80e209e43614d2f84e209dc59e8d2f1675372e200862d0a1a13d26c6c335166933461b98e030a76150c5a78b3904563e5c623c01919492e0e02980cb072a05bc5a0838f072e2d0c5a3833f07d22d340d9836f167a1034057826d051e0a4c59d8b39033a150c1058d8c88cf054c0ab815516622ccc23380e5022124f66238b489267150c5a64675805e36da270c1a3033e09ac5a383e900a22d340d984e11669138e08b8b3089c3068c0cf826b019a34945a38285167601c402b8d290b8a0c1c6298f5116960cb43b58b3f0dc609e45c1423f87da2d3a0f8c19f166e350c0d18b4d071214dc590890f1a4a2d0401a838d071e2cec0cb8cd104a606c433a868503e205b40b48b3f047e2cca0f8cb471692009459a85031266146c27084e302f60e0c49e8307167e07c45c94cd1833e068c59b8d43169a0e2429b8b2119a2243e59d8b37167a09ac12a890e9a87068c59d81a7019a2cf4135825507122d3429b8b21121f085c4874ce78196033465dcb35173f0ce459e456b98a23c5a294c19f045207d2109c2130a522ce45cf856b04da025c137827304ea2cec59f8b4f03463fd41bb8b450a76160420381fb1f620c8c6734b9f80ae1b143648c5f0c8e42040828107166a000c044816302ca017459f8b4b16020a440658d4318a22d341b78b468ad714a459c856b160202e4818863d0cae04140838011012a0dc22b5c56b07d203041b8800d19762cd40358b4c8ad72d1c2b583f707ea2d3c5a58293212e1bae1998b3e8ad735e41c98b408a5309c416781991d363a5433f868318be1b245cf810487330cfc1f4836f036614a459e80c10b9a0e642a18b39052615ac1b886eb080e2d1480b8dcb06a51bae06580531a9e02bc598816f1e2d15ae2948035067e1b0435d8353168a1b2432386c70e361954580836f0366101c59e85cd0ad615b232ac0bb00b915ae29f8b4f0a862ce414980570d92191c66783e900a203046d790ad1602032c057815302da1b0c1398b3e873342a41b941b380d62d241ca8b41067e0fa46328b37164200d410d81b3167208ac29b87be86df01ac5a4839516820cfc5a781810b8e2cf46328399166d01ae035836e8733086c855436f86da11dc207839880d7032c02983e900a200f42b5800d00260d0c5a2902b0dd6101c035854306de2ce414980af02a605bc0b68b4b167e13ec32a8b3d216a198430586ed090501ae065805307d20ddc22c846108ba2cc45a5816b00d63f0c7378fdb18a207f45998293167a2cfc0af8b39018239e2815c03d07d20db45a781810a7e2cf430590b106ee1164230845d16622d2c815806b0bf208ac2aa8878a163171c29f80cb0d8e1c6c6cd81fd194915ae8588b4f0a7e380c2e386c70e36366c30581fd041e086c2b58b39166e14940cf81cea163032c1f486eb06e60dc42a1846108ba2ce45988b4b052605ac2068e6e8dd7032c02983e90d8a1b1c6678c5f192a1b7c37590b5167a42c485950b58196014c1448fdb1c4202bc6a78b4b167e05a45988e07059a358a375c6c50dd610345a5845d09f6182c24150b38182173420b50b189f62d2c0b780af04da0a3c1498b3b167206742a1820b03b542be5a48395168142b60398b4500e22cec0c08543169e2ce42c08ce7060e18c2855c53f1642380c854cf130ad9429e11280628d9f0d0c3b286cf199e380a852c34306822d0c1c48b40a147013c3298cc70da6004c1d550a188061552729c0711ca542765a685c9213e151c1fb83971692182c2b887170d7e329c84e509f84162d326a0c2070b96030413f854707ee2b84811909f0dbe1cac6a084170b3a0c6426684b91989427e2a383f7199e337484ec3730026383284dc0c104fe08245c24f4387b63d0a84cc0bd02b6318a84bc3e91a862d1a526d097167619e434186b10b3215d42bb8b450946293284bc40902f6014c70480cb166a055c598846f05ae3802845c0890a82082c33c86830d62336c2ba8577168a422c5265095968e42161c68b428d3717242a0820b04e2013c0cb800b002600140ce8b3b051a092c128825306020a9c599869b199e1904701805d16862c048428b4b07f205840ff508580b20a34204817b1a8638245a380cb07da3dd40aa8b3499b7336c1fb83ed07f22d0c5a38b4b00b242140ce8b3b051a36c47ea509385920cba842c541041609c40ed9085194e424631e903498c717242a0820b04e207fc038806f00162cec5998c6303b60c0414682530d06093435885750b3107fe1388cc703fe067459b908d9d0a2cea83cc541192e41e2845c20b02a602540a5840f211a384459a815502b6422a846c40300b217242a0820b04e2382459d86790d06329c358863d0b3215d477883db168236bc842c38d1601052e04a8b4703022d0c842908d02962cfa846c16702be422e5a584a3166542161a484030b9231141e283c70aea105466d90458dfa1b820a5cb4703022d0c2e4815304e2052c599815d02c22cc45a5846f204e180c08a414b8a8202542518b4b02ca056c5988b3501ca052c7118b3b0cf21a0c37186b1082e13342ce4c978002002c64b501580e60f9c03046818d022cc2804c1631662) (ReplayFast.packedGroup 6 0x2cfa1b7c0c10ae62cfc1b786898456431a1b7cb4f07f203042b98b3f0c3e0a045988163169a338c5a4845f054a0dbc1fe8b470b8e2f2a1b7c3f9018215cc59f861f05022d340658d25167a17242ce872d0df20d5671290aa854b030405480ab03e2154c0fa40c1854a2d2406081b3871e2d0a060c2a516922e0c5a5839516820dbc1aa81fd16722d3406580530a860cfc1fa83730d8e333c64a86df0cf22cec1478689166205ac6a78fdd080e2d1c5a281b3167a03042e690168d132ce41aa81fd169a150c1528b49072a2d0419f8b8316960fd41b986c7192a1b1462f82cf03ba003c6b142a586de0d540fe8b39169a032c029857116821a245a384010d362d0c19f82a5167617941478b3f1b62353c5a58b3107ea0b445c442a586de1a245a3840106aa07f40658053054a0a2474d8b3c8d371a2485542a59672067413b823b08023f746d88d4f05491a261b7835503fa2ce45a680cb00a601ac5a1840b1b262cec13b819d0d3602bc6a7816f054b05b40b48b3116962cfc599868908be0b44152867d0aea14ec30e85c28d370dbc14a8289218e2cfa1b7c36f0ae30e545a48b4d07260e245a3806b16850dbe5a68b39169e150413f835503fa1c641b78b491e2608b459e860b0ae21c5c65386cb1716076c6ad8b3f0d3615d466d436f969a0e5c1c78b4706de2d0a38ccb41169a2ce42a0835503fa032c2e385c9168e2cf41168b37164239d434186c90e3a1c645a48b8316960e341fc8b43067e334238cc60b0add0d5659c8b4d01961c645a78355167a31946528b37007a081459090250b8e24dc855c38d168d0d561aa8b43169a17241058d7307123c4e59b8b2120491c6659c8719167a0d545a1840b1d37032c0298e9b015e0a543754355969a082c6718b4900d62d1c1c98b41067e150c13880cb194a35cc0148b37164206641aa4ce3969a0e5c6b98b47071e2cdc1cc8b428e332d3438c8397168e0e3c0d98b428e332ce438c82c91692014c5a68fdb16960a2406582b918da17541298b4703662d0c2058d931c4219346a78b3b167e05a4598819d1666117c67147199692014c5a68fdb16960a240658d591662117c15c8c6d0baa094c5a381b31686102c6c98e210c9a2cec59f8169033a0b446718b328ae71c640658ca5052205b4065805303fa08a41158b37167a2d342b980af16863c4c2008b4707330e6403590ae9e27014c5a7836f0a7e17245a38db1072e0fec5a58b49168a182c22e8ff51e2615c238cc29102da014c01d803d166e2d0438c81fd04562cf45a6857316860cfc1cc8b471a533f745a785c921551c665a68291003207cc1698b31059207d429d8053019605b405783e5007a2d0401d8b370ae6086c5a18399067e2d1c1b98db10d8a0e5c5a58c5f1692059483f457380a6032c0b68291015e0ff45a3840b169e171c2048b4b07ca34a459e82210182430c30584fb082e1b7c38c85731b3614ec2948389164134a602980cb02da0a44057840b07fa08ac2eb8d28a18b0e2c5a34e9b82da1baa6c9c40b0196014c2f2828f167e02bc6a7827d02de05a45988b4b05a2381c6c9865f192a3a6c59b90c5218f0ccc59e50c5845a09946364d939b26430e1c78b489a2b150c2a08b431a2a2d3a6adc0bd166a081c0608b47011602c4029867903be2cec16582cf167e2cc42f28d5b07fa2d3c84e8b42a0670cdc59a4e0185e2047a244c163009a0b4400586c31912337400781e08017002400584889a270a446a08b38854b078432e82a48d3f172c689467782ae0564234cb3107b70b4c59f41b180e215445a18051169a02c4050809d013e06c458080cf019619345a38b35167a0fa42e6826f04aa085c61d82a702b61a7c5a586e308ce3a5c5a441b18336069c2a88b43169a14ec05880a1005e087402e8db70c7a18fc3228b450d0a11a433b869d167a09bc12a8e0503620a9c2ba8b210b9a0d1c5a383db077d11a606a8b4708d20fa41f68b430aa22d3a234c0d1166a03545a380b1005e14ec0388469168636cc22c8e011d6309ec2a78b4e9c03012c63c8705166205540ac8b33167e0b4c700446981a22cd406a8b47005e195429d81a70c7a19143238ca70e361b8c2348b390aa22d3c5a6821d0b8e15b47588b210def0e1c5a44469833609dc10181da84f303545a390c50162033458080d1166a430c59c8071013e1bdc5a1846903ea07ec0fe8c7904f2347616a8b3e8def034459a80cd1602055c038804b01aa2d1c05880a1013a017c232903308b22d2c31e86470c821c143718e6f04f62cfc5a78d670c5a171468e84f488d302c40668b0101aa2d1c0688b35004a055c02580a1070611a422c846d169240cc5a585030c7a190432b86f71cde041c26a8b3f059218747c550c587ce0fa41f58b4516862d2c2369026a187055c13b86aa99ff09bc12a8cff19d1430629f8b4c89c7116423284e29b4f05940b0815b16622ccc6d38b34a17f0a4401086050c0207ea85ecce70162370285dc6bf0cae42ec16482d3020e2cc285dcc31184a2d0c29d8376a12f2d342e68297081e05fc06b80690442425a85cc46f169534161f58d04a16f02c45a380cf160242d681a8b4ca08b30bc82283ed168d411613a84f9185e2d1c2e58417208a1662858c4ab09ed42b63558b38a15342a41108b4ca153033c5a380cd167a01a45a685cd212f177c3e2502b8aea)))) (q (q (ReplayFast.packedGroup 6 0x54c05584c307e22d141a48d1b02e22ccc7148e8f0aea2cec0ce9086803f037c0d8865717122cf4115801f167e36340b582a50df51a2605e80b901472cd40358b00803f06c432b868901be054c0bb817317062cc47038b430146040c5a7801f1c1d2e2619c8333166a05b459f4b8382a605dc0b9817b1662381c73f8b4a8363037c31e8b8303622c025c1cb4d01be33445c18b3d044e362459b4b83817240d2344c0df0d122c045c48227167a2d3405c909101be2e241138b3d05922e0a5c4c68916020b246688b37005e018c31e86570e322cfc16486571b1a1bee0b581690df52e0e32b86eb0e3305dc0b986fb8e322cc236ac06b19751a2606f81b180d61b5459a40df979633445988689169e1bec0d880de8df701ac5cf8b3481bf2cc466881531602037c05b86fb19c6041c48fcc5f0c860192344c91f013a00646528b311602037c59886fb17062d2206fcb3502da2cfc0b78b4b02d22ccc0548b8903ea07cc48f853b05922d3c65483f90502197c06f86fd01721a225c4cb3502da2cfc0b48b3319a2068c5c48b3a8df72c0466880b70df62d3c48f819f166e00bc02e863d0cae322c0a98173003e381c08146fb960202dc6688153123606c46948001000600bc6598b3704ea09ec6458b3d0df62cea694ccd1036202dc0a98d2900ba00247204d29809633440a980b7036233ec6578b33050205cc59f4ce39692117c6234cd197aa2d3401e822184422cf25eacbd51699332e15a8b3c97ab0894580491f815207d46dc8b4303e60b2429d815317aa2d2c1fa8bcb1662119448f4bcb82ee05ac5e54c4796962f560bd8bd4973f00f45cf4bd582de2f2e6458b3497072c040a9819f166e00bc29e8b83167e05b40bb817302f62cd45988e07169602dc22f805d1932040a5c1cb01033e14f40d18b3b06222e0c59a816916662e261818fa897070c44645491f820e198436481f892370fdc1f690c516851a266658b3c83f311941bb40a383fa07e40b680a3166907e659f868903f11c5e2b68b348ad718f432b8da083f32c0459f828119162cd40b4816f16662d2c1fc81f9005e2cdc11380df01722cf20fcc1691c0e07f46d58da0814705cc599806f0daa2c0405181f90ad61c5a36ac22b173d07e60bd8b4b07f205cc599806f1c0e054c0548b01016e028c7d786d51685028e0518b4c83630b2404e80a903e640a40fc819f16762cdc038827b0e3a15ac0d88b008e3b0b3459f471999522cca38bc19f166d17961c28b408adb0cdc59e40df81be01bc0a982cd1965028e055809d0152028c580808b04f60a0413a8b3b167e2cf40d185e502ee05cc0bd8b3516622ccc7038b4b0df62cdc017821d00ba33ec31e86450592195c38d81fb0e8e3a0429d845f16862d241c38b210ada0e2c2e38b468df732041908e188dab01bc584864908be00c45a486b7870e2d02357c059015e3824148828716762ce459e8071033a345405c908b1cf1133613f821107ca10241fe84030b3a2d2c5a38b450176405426684168d3714fc82e83768ad705b40bd8b351c162d2a0d8c1e7188d007e0d18b3b033e2cdc00f869b0aa206c42b58b428d37068c59d819f166e1164012801f0b362d0c232846116962d242068c510c5a05ec13c8e331b96035a2cdc40b0705165613d8b4f04de2cf40d882788ae7025c045826d01aa34943a7840107f62d0c5a78b450a7e0d0c01e8d3916010b7e108854305bd086e2028b4a807b03341158ca5169a00ec01e8537007a00ec5908b370456086c3df457185a6322a29ec219166d0f5e0688d4e85df0fa401786550c8e1b8c322871b0c7a1b2c35f80bb05de2d3c2e3853f1c06105c20a856d1b66332419f84b9168a0f5c20286d516961c7c26485950b3a09ec6de42ef81560fa401786550c7a1adc33186bf050a101c2068b4516960d0c6648ff508ca118c29d853d08b22cc45708ae30222415c7e180d905a62ccc3468b3f02be126c177811d1a620e9a1cccb3105a61baa1b7c5c716990d5611582139a962cf20fbc06b1fa907c65a280cb86860dca035cb4d0182032c5a181f100d608a459b8399168e07dc10942a5859a2cc20fbc0c100d608a459b85711682032c5a182a503e22d341cc8b470ae62cfc02981f7166205ac08a82c7211107de16681f6854b15c4060806b03d2032c5a181f1169a08a459b8399168e08ac59e805316820cfc1528b3102d634a2152c0c100d608a459b8b4101962d0c5a6805303e20e645a38573167e0b240fb8213872e2d22035cb4d01962d0c0f88ce3169203042b98b3f0c1601ac6ac8b3108c20b3448f85f7123501ae5a681f119c62d240658b4300d62d1c1c98b41018215cc59f8053059235cc59b81f705b22cc20fbc16308c241fc1098661167a1b241428ff91b622d2a065c0cb03e307f45a68d7304362cda065c0c1019605ac0f88b3d04560a146c141f183ee0302065c0c10ae62cfc06581f1169605bc2048d25218d07de2b986ea83e31a6c598871706de14ec0608573167e2d3c30f816319c62d2422f82a503e21bec1aa41f18182390c59d8717169e0fe42b98b3f0c3e2d3437e81f107fa100c5a38b450b8e2f520f8c6fd0d5e03047218b3b00e21c5c5a783f90ae62cfc30f828102c601345a680cb03e234940fb8b3d05921724325859b047a3dd485547178182102c34d81f11b711a6e06085730d12) (q (ReplayFast.packedGroup 6 0xbc0808b370cc232e471f86c90a761ccc5a18551169e120e1f682810d8512061048fec88272d0c8608b43067e0fa41b98ccf0dbe0dbc3b543a996822d0c19f83e900a2028c007840507522d3c2098b351fd2014c066864d1a4a34ac1438b3916762cfc2a38159205a39ba209cb4307d2028c007806b01a22c046928b390a8e09fc0b443a9880a103c00782890c9a0e6a120c6c91682028c1208b4307d23a5c19f8d790b8a172c1b9845d169e14ec5a58d6709950906281824116960fac1a9d0b3169909062818b4d21660fb41208b4e8497028c2078b4507920f9c209424180b20cdc59f909718a1075e205800f03ab0a2432641b381462ce45a181991c1a1a0c371806b166a0dbc74b4177851232820b8c683194e1b2431e8373000e018a0a9c22b0aa9037e5a682ef166d030613d8240817b01c412a8c3a8177003c13682750c9a2cf2048cc950539007e67b8b40801f003c5a3801f07d6311a00fc00f168e028c00f8b3902a62b8c06f80bb166a0304580809102e22cfc0bb817302f62cc47038b4b09fe02f45a4845f0ce632dc081827f0cc21bb437f84811c4a2df471c40bd81822c0405e81b282e302ec6c64091801e2d1c05180bd1686007c59c806f01222ccc0b8817302ea2cc459f8b4b0912117c86140c1801e2d1c051801f16720304037800100122ccc0b8817316622cfc74f8d9e8183003c5a380a301be007c59c8153169a0844030827d167e05dc0b98b31166602fe032863d0cae359205dc00f168e028c00f8b3902a603040b5816d16022cc47688b3e814702ec05f80a281bf14ec05e8b43001e2d1c00f8b39015602a40ea8b0100d62cd41c4838f169a2d045a485410a062d3c06f80bd1686003c5a3801f1672013c0a981d7204e116412580990e0a1be436d8413078e311424c84e709a22d2a125c0bd16860d2400f8b3904fa09dc59f8b3b02e605ec74741d7801e2d1c00f8b39009e054c0548b4507920d0420986df0dba1b6c35e86cd0e0a0d4c1d4827704e22cdc2ba8b3b167a0684132824a83ab120c00f8b3904fa075c0ea8b3f123e1c62241c53b003e2ce42418b49169a084431f80011711120e05e8b43003e2ce40a980ab01520e1c5a68b4104220e040188b4f1ffa037e038807316762d1481385810bfa170a05ec00f168e007c59c83e9017a2cc40bb816b167e2cd413e80bf01be2c04499863306af08445a64169841a18ca06fc00f168e0fa405e8b3102e22ccc0378153003e2ce4027816b166a02fc0bb8b3f04fa026437c86c3199e05e45a580ab015234142e281691692117471283771c5a187429d85c1169d02f60078b4707d2007c59c815301be2cd405f80bd08ca2d2c0bd8175167e2ccc703827d05a201bc6594169872a2d346a48b40817b003c5a380df166a02fc1f48169167e05cc5998b0906ae003c5a380df166a05a459f817b169613fc1f480bf00be2c0405e8b49003e2ce40a980ab04fe09dc5a78b3b072a0ddc5a086c5199e1be436f84d50826105c30e83c90b8a3aca1abc01f12662ce20b4c00f168e037c59a83e9017e007c59c827d1266122206fc00f168e0fa400f8b39018205a40b7816d16022ccc5a58b3f017611943ae40bd801e2d1c1f4801f1672118405e8b35018205a40b68b0116662cfc05d875c817b11840078b4707d2007c59c804f02a62b8c05f8503017a198465c86c90dc61bb41b883771c5a104c74b84810906003425e86c304e21cea007c01f16722d34107800e817b007c59c90811706037a007c357169a003c580801f167202f45988177167e1adc5c540bd801e2c041ab80bd167a2d3400f8b39059e319459b81990d6e07721abc6830d922d340078b01003e2ce41cb838d07262d245a18b410a863a7422e846106ae2d2a05ecb4d001e2c040358b35003e2ce40a9820b04e202f41cb838d07262d245a18b410a860cfc811866307ea1a0c5a586c902f20dd42308b308d6f150c842435782f22cc2007cb4d003e2ce4108800f016e2cd40b5816902da2cc45998b3f05a21bec6758c5f000a41da007c00f003e2ce4108815306ae2d0c2a1902304fa2cfc48f8b8286af0d5c5a28073003e2ce41088bcb1696003c31f8b490d7633dc35b46bb80e6007c59c863d0c82195c7138b3f02ee05cc5988d65166518fe00f8b3904222f2c5a580650c7a190432b8e27167e05dc0b98b311666117c7038ff286af007c59c8211001e054c1c28b4100ca00c431f86450d761c6c1c08b4f171209dc1388b3b167a16041ab8da89713007c59c804f02a632bc0378b3302e205cc5c44381842209fc83c4357870214ec1c28b4107162d2477883c70842342c5cf81a1164215bc5498356973f02a473b400f803e2ce41088b9f169e02345e58b4b07ea2d0c0078d709797007c59c815302f205ec5988bab167d2e7e0468097003e2ce40a983f9169605e40bd8b899a362cfa331c097003e2ce42a183f503be2d2c0bc817b1662037e1688b3e801f329c3318657012e007c59c80df0a7619e40ed81df1676065c0078b8916620b4459f816d02f62cd45a5874708be0e2c5a44b8982a602ac054817102f22ccc5a583f1168a0d242c081b184a20f141758d7e81bf195c342808d003e2ce40a981b1167e037c5a5817917562cc20d8c16d02ee05cc0bd8b351662381c5a5874707e211648138b4481bf023404b801f1672) (ReplayFast.packedGroup 6 0x194436186530cd2325437e8ccf0da610ac5a780cb08062d0c2a38471002638340fe909f167a0bf42ba8cf10b310bf601082fd04a111c61f2837281970394599806f06460f940a98b39009e026433486530da610ac5a786c3199e03640108b4508e20944175868d019511c65a28b4f07ca01bc191804f0ca61b4c3618641199e15d41d5849b01972d2c2048b430a8e032a1d5c3e507560d0c1a08b4316820e245808b4d04220192215c3e501b20084205840d080e2d0c5a58b4509361a341a186dc831f054c59c804f01ca2ccc037832301b200840af818f06da193c334842b07ca102c20684070ca62d0c5a58b450da6126c346834305e2134c1d5442b8c9e19a40c7836d01ca2ccc0af8153167201bc1918021001e10ac29d854d16862d3434386bd167639dc23885750b022d2c5a283f50936428a35ec15f06460364011819d05e2394c33c811f07de19ec24c8b45196a0f142ba82428d0f003c1058211167a193458044719cee160425584708857007400780af0c9e19a40c7836d01ca2ccc0af815316720364011802108561af43688b450d0e39dc62b8b3b09323802368c023031e1af43688b4306da0394599806f0646057c0a98b39009e007400780af0856194c36983430e3218a42e14719801e15d41d5849908e318a423884f68d7b063c1b680e5166601bc191815f02a62ce40278023003a003c057842b0ca61b4c327866901b200845a586bd168a126c34682f1167639dc2ba83ab068611ca35ecb331c521a1e02785750b021a1c59d442b88562d2c1fa8473968611cc2cd442b801e1b445a183e9168e10ac1f78b4488571af421584331ea6168c23884f48da311bc2cd464f831e0db40728b3302be054c59c804f00de0c8c00e800f0c8602641f280af0c9e2d2c36883e907ce2d0c5a2846f0a9a409a368c18f0c860394599815f00de0c8c0a98b39009e0db404c801d001e0f94057864f16962d1c7088d450e2d1af631485c08c9f0fac5a380d5216e2cf21b6c01d001e02c405180af08022d1a0c7c0e51666057c0a98b390646036400e8021001e2d3c1b680b1014602bc5a383fd07fe0fec5a18b4b168a151c30f849b031e1cb4368901d0eca134e2ba8e771675063e0518b4707fe2d2c1fd8b450936023433486f9023a134c09b84f90306063c59a436d969e0394599815f02a62ce4027806f06461af4367865101321b0c64a86f9199e0db422c87191686151c1bc80130c9d1c6622c80e51666057c00e800f08de11ac5a58b490c3e1d7c712849909362d1c5a2841918890db60728b3300de0c8c0af81531672013c36786510dfa325438c8b4b06da1d762a08b4c86db187c0a98b390646008480e85751cee2cec14e82c906d91c660a98b39009e0394599806f0646057c36786c3199e194464a80231b0e2d0c2a382cb03c335ac0f046cf81ca0fe41fb83f316962d0c5a28c67204d1af65a781531672013c072801d001e14ec30085fb0c060db435e83e507f20fb45a58b47185e13d235ec5750a762d3c599815f00de0c8c32880990dfa19a42cf861f1696410c0af80d9001e13dc24c8315023d0db60728b3302a62ce419180211cee2cec165836c8ceb008c00e800f07ca0fb41df8419168d0db60af8311009e01bc11d82f1053a0c0c4d0867f19ba1ab4361859311bd0d566c18b3485b3384406a8cba82a70b6401081fb02a6154c5a14153804207ec2a78b4f0a7607cc0728b3306460db41aa815316021b3c35e8161169610141ff8b45168e19d43b946cf87ee036401080a3168e0fec1ff8b4516962d341a1849b06e61b3c3608b3b0cca1b3434686dd87560bac81546bd8a9e054c5808b4f07ee07f429d806f0c69054e1b6806b02a632ea1aac02103f6153c5a781f3003a003c05786bd16020d540678b468d7b007400780af016200840fd854f169e0fdc0f981fd0a760394599806f064618d400e800f015e05840aa8b4b166a384470e87728647008413686bd0dba2d3c191854f03f51bee5a380d5019e2cf481a8b0086471b745a786bd0a9e0b2436e8b4f0d7a024c045826d01b200840fa81fd0df62cf41398b3f05a62cc419186ff83ee2c0237dc00f1c7e08ac59b8b01169a00442b98b468ceb2d0c0fd81f3190214ec0fe8153166e19d458046dd85022cfc35e826d0042003c36e81fb0bf60cba36ec2810dba2cfa376c0230042383c2a886050b351b7616a86bc8db704246308ff48d7f3c0c59b46bd967209f413b8b3f16760bf459c800f04fa2cfc13b8b3b04fe2d3c3158caa879309fc5a7800f080234ba125c3ed081e2d141e4824b0aee0d0483d44cd8a8209fc10881db0d061b8c35884cc8d6f15dc59d467387da0fdc5a3874f16850c8e48f810080230a4c01781fd0146003c5a686b700ba349431e80d1055e0aac35f8657166a1af45988327002219cc13c85c1167630dc1918c248d7b2cd464582d30c563e2a193cb35001e055c6d08101167e0b241938f8b060a17cc75a46bb82c6190402680a31cde2cec31e86bf001e0024008870504fa09cc59c8b3d007a2c043398e431c7e07f459b8b4d0d6e349419a80d116691ade20582ef168519ce29d85510e662d0a083c163009a028c31f86630c7a190435f8657020e040422c80090022120c5a7908316860fa43998e6f0a76390c59d4663814633e231fc163009a028c00080070006))) (q (q (ReplayFast.packedGroup 6 0xb3c59c411f80262cc4026832301b2047c1f2840908060ff42058b4b168a2d1c5a7816500e6028c3298c890dc6117c5a4838716822d342e39016823f052c62f8643047e2c040ff8b39023e2cf40a9c6892169007e1c2801e823f003c0a98285023d07fe11f8b010296317c321865f192a0c8c0d881ff167a02340a9423f82961984371806b071a0e241c78b35168e2d241208b3d02a6075c11f41ff86460d5c0c7c18f00b906c61048481031f00140ec414b80262cc4011800f031e2cfc0d88089012a05940ab815316962cd459e806b1602052c59c8209054a0e0c0ff854d1c22026604c8b4e854b004c59880d908b204120ffc153167a0c8c011800f070614ec2a681df169e1a0c2e586e30d62105c2ce84f91b45052e0448291029506c60098b3101b204020c7c013166203640b1810082a7004c59880d902a60a24142828705062d3c59c8b3f16762d342a0829d192a197c6cf41838cba0a720a9c01316620c8c06c801d001e02bc32680b101a22c0459a8157020232cc059cc5f000202ca0a5c01316620364011802102ae2cd40358b010aa607d41c181fd08b2418c032411f8ce61bb45a740e580260a92065cb4d0d0e326a030c11901ce004e0118061169e054c239801300c22d3c1448b3d05262ce41038295167e0a3c59d8d81002601845a782931672013c0728b33052a2cfc1478b3b05e206741448b3d0d12032c056806f06460364011867b19ba32d433286c30486047c1f785750295054e0098061169e0a4c59c828f167606741448b3d0d120a5459f80ad01ca2ccc191853b0a9a2d0c5a6820b0d7a19ac0ed40618026018459e828705060a1459f8b3b1672054c33d81830a760b2c14e418382a619ec0098061167a0a1459c8287167e0a0c59d818316860b2c3ac41838026018459e8285167203945998287167e0a0c59d82f1060602b4011838318ce17f45a58b4d0c3e150450b415381ca2ccc0098061167a0a1c59f828316760bc41428b39033a032c056832301b2008c65a86650486047c2ba8577029712641e28b4480c3004c0308b39023b0a443754061a13e032c00980e5166601bc191806116960fe43ae86891ca62cec1468e8d167d04361c08b4c80c301841f6891b07ee1b3c5a38b49168614ec1c2838d16822c045a685c91b5e191438d8d9a80c31a24065810d167e0184580806b2065018606580e5166601bc1918013015a008c0308b430a8e3a32030c46f070614ec030410d8d12318c5a640cb802602b404f80e516660c8c00e8089012a05840aa815f16962cd459f8c5100d638841488b4f16022cf459c820901962e145a140cb801e02663578b4c8027007400781531672004c05780b1023a032c5a7810d168a026459a80d307ae2cf40c1814b1699060e00e800f002602bc04c8b351c22032c5a783d7167a0fb408e80b1031e2cfc0a98b3901ca2ccc03782fd03fd02660c18b43021a2d140658b4f003a003c00980af01620bf404c83f907da19cc367867516962d1c59e857508de41142fd8419086210d204cc0e51666055417e810d168a032c5a7811d003a003c00980af0162054c59c804f00de0c8c06c80230042026432886690dfa0bcc729859f167615d40d842fd81962d3c0a9875d16710bce0728b3302aa054c59c80cb169e18743ae81531672013c0728b3300de0c8c00e800f002602bc05886510dfa02643348183168604345a280cb169e04740c78b3f01b2008c64282c906620bac08f8499078a15d42cc8bbb1699060e0658b4f023a00740078013015e02c40a98b3901ca2ccc191854707ee060a086c0cb169e047400e800f002602bc058815316720394599832307e604345a185470307060c59a81552045060e058816980d62e14580410d821a004c01181690bf60e0a0b4c10d0c3a032c5a783f3003a003c00980af0162054c59c804f01ca2ccc037832308b2319c5a581610936026437c84d6821b032c5a783f3003a003c00980af0162063c59f81531672013c0728b3300de0c8c06c8183168605a40868c6706622d2c175816119461a320b4c1831686032c5a783f30746047400e800f002602bc058818f167e054c59c80e516660c8c06c8023070614ec0b490b11695060e0658b4f02a62ce42a381828197003c0c780cb167d060e08e801d001e004c05780b102a62ce40728b3306460fbc8118155166a01ac3198b0082d3013c0378161190a0264164866906620bac346411d8026054c59c86871699032e31582d7065d004e0a98b391812054c59c80cb00262cec1f2804f01ca2ccc0378323023a2d0c204840308162d2c5a28b4f02c2126c3a185770ca618f436983aa823b054c59c80cb00262cec0ce83e5009e0394599806f064603645708ae302d22d3c206840716962d140b0849b068602643618653198e19a466786d30a8a1a3408e8ff5074e0bcc2318d3082d306741f280e516660c8c70685470d06394c364816108e22d2c1a184051689032e0a980e501460db45a383ff07f612b40658b01017202dc59e8b35083a3aba065cb3301462d1c1fd8b4507fe2d2c24d83fd169e01ac0a8855500d62cd459c80a3168e0ff45a1854711c2060c20e8aa280270f940a98b3901ca2ccc191801302c205545a58b35081a10240358b4f16862c042a3816880270f94050818f167e054c59c804f01ca2ccc03783230132) (ReplayFast.packedGroup 6 0x2b402680b31672002c5a5801f1686004c59880d90112028c3448b47167a02e4144828302122d3c59d865f0a8e024206fc04d01662ce40098b310646036414a828f167e2cec0b182d11a75037602680b31672002c5a580611666004c598832301b2128c5a2807301ba037c5a78295167e058c68b40df81ba0184599800b1696128c5a28499009a02cc59c801f1686004c59883230a8e12246968b3f0aee0a3459d40dd815a01340058b4b00262cc406c808901461a245a38b3d01720a241418109169e2cec32c86cd01bd01360598b3900162d2c00f8b4300262cc4007845908c22d2402680a30d1200345a38b3d015a143405c8289050613bc5a78b3b0a8e0a7473d80de809b007c5a18013166211845a4845901662ce40058b4b064601340ab8163166a2cfc035818316022d3c1068b84809b004c59880b316720b3c0098b3108b20c8c06c80dd009a2d3c1208cb2809b03740598b39003e2d0c0098b31009a0c8c2a380e50d86333c66e81e081cb007c5a180b31672151c0058b4b00c22ccc00e800f00e61e0c5a28405094602bc2fd8cd481bb02cc59c800b16960184599801f1686003c05680dd00e201cc59d8b45051e128c5a784f70a8e17ec3c140dd81ba2cf404f80b31672004c598804d0646005c3618cdd01ca2d3c1478b3b1a6607f41048ca51601039600f8b430646151c84f81de81bb02cc59c801f1686004c598804d06460a241418b4f1676151c0388c91053902ce0598285167a0a4459f80dd2065037e0308b33003e2d0c24c84a30eca2d1206ec0b305162cec0388323050a2cf43448013166201341488b3f02c6194c3698293169e02b40058b4b00c22ccc00f8b4301ba11642308b490a1e047c6278b4509321d9206ec0b3050a2cf4344801316620a4459f816305162cec03882508167002c5a580611666004c598832301b20074010800f001a03740598b4f0a9e090420681fb015e0b246448163167e18b485f812b19a902ce06e80b300162d2c006801f1686004c59880d900420394580805f166a037c29d83770d8a1b2462f8647042607cc1648104842707f403240df81ca2c0400f8b43003a00840fa81fd0ee638fc06f8e1c81bb02cc0058b4b001a004c598832301b2008406e8b0100d62cd40ab80e5169e153c12081fb059232ca072c01f16862d3401e81811679037600f8b4300262cc42308b4908b202cc0058b4b001a0c8c06c802101ca03740ab8163166a2cfc10980a1047d04ae095832c847f002c5a5850f001e064a109c459003e2d0c0098b3108c22d240c18b4f003a38741094183881a18b4719411f880a4182072c00b169601845998023001e01cc0008b4519f2101425183bd0c8e13bc1e386e31a4103760268cb30ca6192416486c9000e07ec29d87328167002c5a5800d00c22ccc00f8b4300262cc40268323003a003c5a38db107fe2cd40578157019e2c04059845908c22d2428684ef09462d1403987050c7a1bec5a6400d803a003c05880a3015e0ffc5a3400b803e2d0c0098b31004211940058b3901ca0a4400682c903f607cc2a781fd169e03743448b3d190208ac59b8b4d160200bc34d40dd80c22ccc072800d059237fc59d8071054900360058b3901ca0a440098b3102ca007c5a18465064603640108d630cc21b2406e8c89001a0de429d82d503f5037600f8b4306da0372072c00b1672007c5a1801d001e2cfc072811f0162028c3448b47167a05dc14280dd969e430406e411f967e007c5a180d900262cc40728d630cc21b2465c800b16720594232804d064600846448e6f001a2cec1bc828b0a7609040fd8b4f0c0a17fc30f878c8017047c11f8b3d003e2d0c1798b4f0a8e060c0098b3102ca119419180d901ba002c6444183803e2d0c0098b3101b20a0c1438b3b167e0b440c18d6285e708fc59e828905e609060308b33004600840388073167609045a242f3847e2cf4144836d054b004c5988165003e2d0c23282518646036465b423f80262cc40b2801f1686119419180d90d1208fc580806b166a0a945a78cb7004201c40398b3b168a09442c08d10854b1a240098b3102ca007c5a184650646151c84f810284a301845998301099508fe344823e8483101c2c0825102560f1211fc01316620c8c0b286aa820736ec810837881bb007c5a180131662036400e800f0162028c0578b4707fe0fec5a580dd1689007e00f81030aa62ce20a5c3fd168d047e00982cf1661040e0098b31059e047a05cc0131662007400782f2803f004c59880d90046052c1c1845904822d1c1c68b010172025404681031932007a05cc023029609045a3838d16020e145a0803100262d341c184591662036400e800f054a2d2c0b28103047e317c05880b90c8602bc59e8063050a084459c42a584822d1c0a5811f00262cc400e800f054a2cf4179cd7d01aa2cfc69282d116710a960a58241168e0e345808b4d00262cc400e800f0d12088c11f815702c62cd459f8e1118a21abc5a742418046052c1c1824108da2d2a150c0310146335c20a8b45078e0a82120c0a3081e008c0a5838308b2004c598804d06460364261816507d608fc580806b071e2cd45a68b490a3632dc74a876b09fa17dc3c1855d0f1d08fe011814b07061164059c01316620c8c06c8103016632da0ffc3011675052e08f82c900262cc401080ad03f6)) (q (ReplayFast.packedGroup 6 0x2cf41168b3704562ce40cc80cd03fa2d340358b3500a6002c00781770c9a0f940278093079209fc13e8277168e2d3c59f8b3b03ae04bc2068d1516862d145a5834309fe0dcc36286c70df232540ee82c909c61354268861d09363384599404f969a003c0fb8b3d02ee19341f2822b167207f40358b35009e2d3c0eb840d16862d2c2a1815b2045013e5a6800f03ee2cf40bb864d07ca08ac59c804f045a2cdc0fe806b166a150473a8cdd031e1b0c0ad8b4b07fe119c2048b4703662d220c7cb4d167215042c480730f0642845a2417783ee2cf41158b3903fa2d340358b3504da0a241438283169e2cfc59d854102b2394c1f683f7212905c620080af02d30a54265415384e20fa42a190b30dbe333c66e8d6c825f101c0ea412b966a003c0ad8155169604bc599411f80d62cd400584ff0a0624f45a540b987d234d2048cb43167209c405183e51a822d3c203840d168a2d2c048893320450246005800f02b6059459a8b3100d602445808ff50d8e1b2464a86470172063a05ecb4f080e2d142068b4b068601cc0cb805101460f94005800f15c22b8c0e9819f03462cdc59d826f04aa047c05e86510d8638d42e6868b199e38141b883730af2138c23184650a962cc417683da823f045c6d34109967a1734344840b08062d3c5a28109033e068c59b8b3b042e365a084c403168a10245a5840b169e1a2400581fb03ea07f408b81090dfd045e0b2816708d10426025807304ea0f9434f8ffd1c2a00a41a28c5c820b016c5a583eb014638fc59b802f01be102c2018b4f168a2d3410e85c700ba335c3238b410dc6105c27d86f680b7102406f840900ae012c0078b3d020a0e0c2378b3102a61904084805b015d0426051829105160a4c59f8b3b169e058c0388482820b028c012833d068a0d245a08b4507ce04140fe8e431f2e2cec5a785cb20f904161a28b4100620d245a28cd701cb17345a640df801e3494008ce3f166e00bc0688b3501aa2d1c058800b01be3a9461281fd00222cec02e8b4f04f2191c1b78b310dc61dac6c28b4a81bf2d340688b3501be15c459840df816238fc59b821d00ca18f432b80d1166a0b2413c8ca916762ccc19a8e4303462cfc15582ba80b72cf402d809f01020ccc68e40dd8016003c22c846116620b4c08b40d984121a24320806481730b2408740b39662058c68d408b8d022c02002c05500b61a2459e80a3168e023404580b1001e017c0bb874f00c22d3c5a186c70a7e325438d809101662d24112860b0d3615bc0148005005e14940ed8b371672067c11381ce816702dc59a80a3168e003c28940918016003c6ba40898d122cf40518b47001e016c02f874f168602340458b31011211945a58d4500ae089459c8543059e05c40ef408996621a2459e80a3168e003c02d805f0e9e2d0c0468089011602445a58d4507fe015c59c86870a863edc78b837281232cc43448b3d01462d1c007805b00be1d3c5a1808d012201840fc80570a862ce2048c6c50d92317c3238e810006429a02fcb010d122cf40468289050a0a0c5a78b3916761504108867900be05c45a1405f96021a2459e8285167208441448b4f0a820a0c59d86790cfe1be43568287167e0244005800f0222043c22c846f05922d2c30f864b0ebe19f4175849900bd02465988689167a0a1459c821105122d3c2a08283167619e4653863d0cfe317c1438b3f1b42000c0314061801e02c40518b470d122cf40bb8b4f0e9e02bc5a183fb1c060d0c5a2405f826a2cca026c059001e01345a78013046d01361c28b41001e01343a78236809b2d3459c854103fa2c04018804d16760a0c11b404d9ade19e200fc385168200c45a683fd00b2103c00780af0e9e10640588e11167a3bc402e8b350aea18f43658cdb099500760068b4b07ea2d0c1c58b35169213f43de401381aa05da006cb01011a025404b8013001e00341448d448027015c856400d966a2cf42658b351602007459c83e5001e0034057862d003e004c7448b4507de2d0c2a884311ac1004e007862d001a381c599801305d60b54198401f801e30ba00ec08d012a025c35540138c5a02541f284f509e6116424c86670e8d0036149829516721cf459f400b8046007c5a180611666002c1f283f707ea0fbc1f48b4f16962d145a384a3077a18a42108e88801702440058b4b00be2d3c120800d009a004c598832301b2007405c8b34803b007c5a180b31672007402f8b4f00162d2c7ed8b3d01ba01ac58089331d41037602f8b4f01662ce40058b4b003a037459a806b1fb62c041048b3c81bb024402f8b4f0482002c5a5800d009a004c598832301b202e60ab8cb680bf002c5a58091001a01340308b33003e2d0c0098b31002e007405c8b3d1aa22d1c06e81fd01be2cd402f8b01019a329206fc0dd03fa02440058b4b003a02e459e804d01662ce4191801f1686151c0358e1d01a22c042028fbf057238b41018b450b8a1b1c59b86fd04ca1adc2cc40dd8122002c5a5801f168602cc59c8547001a01340098b310646040c0ab8169166902e600f8b4301662ce42a3800b16960244006804d00262cc4191801d213e040c0ab8b3500d636c4580909b168d024602680b31672007c5a1801316620c8c06e809101be2d3c2a38489167e0a1c1468b3d1676427c6898679168e1a0c3648e2f17362d142788b408123) (ReplayFast.packedGroup 6 0xf458080050b9a003c0c08b4f081a101c5a58b451992333c36f90b30ed613e40c98b34800b2cf45a6803d1602003c002853b00a2013c59c805701be38fc59b8053168614fc5a7801300d5014e01e8b01020a052a027c005001e15042a18b4f16860a2469e4005800a1e04301800500ae2ce402a8b31059e1de2002c03d160208940278b4f007a2c0400780051672014c69580af1676017c6798678800b001401e8b010016003c69283e506fe2d0c0488b4707f60ffc2b98b451696028c6408b37011a043c04440a3807a2c040398285001e07b408b8635016e0d52048c0a3011a1afa030c6c90c8e1952002c03d1602003c0308b3901be0a1471f8b37000a02345a1874f020a2d1a002c03d16020014044408d807a2c040178db7168a0fec035c2ef168d01860278b4f007a003c0298d2b015e2cec02f8679194e18f401e8dc080a709fc01e8b01001e02b41f280530c662d0c3a7840908062d1c5a58b450b8e4054266816102ce06745998b3f16760c0470c8199166d014e01e8b010016003c04480610d8e32546b4810e809f00f4580800f00260a245a380af01460f942058407081a2d0c5a28b4b199201cc3638ccf192a013c0288db7005e2cdc71f8b391c4e19e48468b3e80a300f45808211043a2ce471f8b36809f003c0098b47007a2c042038b4508162d0c66486c7192a333c039840d16960f9405182890b6e013c2a78b38809f00f4580800f1c4e0b7c8498b3e807b003c029803d169e014467381f7167a0a2402785a9015d01460468b43169a01ac59a80511672150c048809f014202c406680cf0d0e2cf45a3815304e20fa408f8b5f204502460468b43169a014459c8543007a2d3c0358b3500a6003c05d8091167a004c144812f168e02bc5a283e9081a0d0c5a5837318921daa048cb39011a00f45a78b4d00a6003c10580c1015e10040488b46818300f45a7806b02d22cd205dcb4d007a2d3c0358b3500a6003c2e2804f167a17340b88b46809f00f45a7804f05120ae2028c08d168600f45a7804f169a01ac59a8053001e0a4c80c8e431f2e14a433b8b3b166e02ec0578401168e138402885c50b9a332a028c06b166a00f45a78401168e10345a580a300e202345a18051009e34141378fbf167902ee038808d168601445a680b1019a033c59e8b4704de095410b83e91f01023601e8b4f03ae2cf4854808c817342e4598408d807a2d3c2058053001e02bc0358b35007a2d3c14a8b3f03ae15b201ec04f169a014c005803d0a76150429f8b391686390c59d838d168e028c1f685c7011a2cdc01d819f004e0cf41a28349168241f45a2408d969a00f429f8b430a822ce429d804f011a027c6a181f4811b2d34027803d0a7614fc5a1838d168e171c1f680a30a822ce47218b3b04f601ac59a800f07120e3c5a08b490a06105c12586e108061a746928b3d042e0954153403d969a023405c8b47072600f459c80bb166e081449b40bb81722d1c0468b4307ee2d34027839316820cfc1b986c7192a00f459c80cf00a6003c84e8b3d01762cec1078678817734ac1418265083e0ad201ec03d0f0602345a183f7009e02e45a3839316820cfc1b986c9019e01440358b35001e390c59d827b018219dc3298689167a34941428e3f083e07d405d81bb056903060278e4316762d347528ea3167a09ac59b821704aa244201ec08d16860fdc02780b9168e0e4c5a0833f06e6333c028858900d62cd4005800f0aaa00f472c8603166232048148c8302ae2cf459d8b3f0d1239ba01ec589011a15545a183f7169a013c05c8b4707262d0419f8373199e033c028806b166a014c0078b370a6e02ec01e90291fee2cf420f86890b92085c3c5867704ea1b0a05dcb4d009e02e45a3839316422cdc0468b4307ee2d0419f83730d8232d4067800f1676243c0cd8d25050a0fec20f8b45056a094c06040b981762d240468b43169a060459e85c7014601ac59a8395168202e42098ccf16961b7c1d48134817705543c1808d16862d342e380a307ee01440358b351d2e1b7c3718ccf06e60ddc1a1845d08c22d145a58b310256101405d865282ab02345a18b4d03022cf406685c701460fdc2c4806b166a003c2aa8d2502aa2d041ca8b491d2e1b7c667837306ee0d0c22e821b168905560468b430b1215545a6800f03022cf40668d250b8e028c0358b350172104c6678b4b0dbe101409ad01716890236046837f011a2d341fe8b470b8e01ac59a8409169613fc09a8ab7071e146a09ac589011a0ff42eb408d969a0234110808d001e03346928c0916710236007808d167207dc59e80cd1a4902360358b35011a2d2c09a8b3f0ada02345a5806b166a056c1fc80bb00a6003c0668d2b1676394c05190aa826b0fe45a6806b166a003c84c8b3d050e1932046cb4d017601ac59a800f011a02540ac8155167e2ccc5dd8a4c811b1b5405d8053001e0334695864d16760a1c59f82cb0cf219fc356867b0d9a002c00781350cfa023418e41358cf219ec65a819d009e0c54674824304a615d42c985770566394c5a280a31de2108c5a3408d96660bac09a849909462d141f990a50ecd013e02780a3168e0e340fb8b3d001e01ac59a808d0c9a0a1c645408d968607f40fb8b3d045a2cdc1158b39001e2d34029804f01462d1c0098b4f0a8239d434186c9011a0fec0f8404f83ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1404f803d160207f40fa804f167a088c5a6404f800a027c00780d50ce62d1c5a783e90aa22d0a025c005013e067c0fe860303e9000602780511672000416a800383fa00f45808c830a7900060098b3100060154027805116720b540004031972e388a000c0051c2205fc00180070c8e1b8c322871b0c7a1a140098b3102ba2ccc0b2804f00a22ce40008053167a02c404f800f15c22b8c6ff8b3b00122cdc2dd853b169a17348598d9b082a12e47314009833633fa001c04f00a22ce40008053167a004c5988005016200f4580804b195e00a40018031005e32cc5a08b3705920182000c01316620014058809f007a2c04007807100de023c000800916762ccc02e83010c7a195c6af810080a3004c5988c0900a22cdc0cc80570c7a329c16781d880af014459b803d160200bc604805680a3016459e8c09009e004c5988005013e00f4580800f00be01440ae816502ae2ccc5a58b351c22001c31e8647194e1b8c0328b4321362d3c681862d05920cb469981fe80cb00140098b3102ae2cd47088165169605745998c090142026c01e8b01001601945a080e5054101960238345004e065c0ed846d0a763572028cc0900a2001202fc01316620014058803d160201c4037808f16762ccc7418c9a80b3004c5988005016200f458080d1166a055c355405380262cc400280d1166a055c028c0b1007a2c040258c86809f004c5988005016200f45808b3f02c6013c59c83571755013e0098b31007a2c040028051167a034459a804f167e02c46408b37005e014c63c805d001215aa029c03d1602320459b802f000a004c59880d5168e058c058804b03fa40a459d8e6f0c82198a028c04f007a2c0402882150412016459b819f1671014600280b1007a2c04025801316622cfc0b180510d863374382863d00a62ce416881b080a7013c0098b31167e058c01e8b010096001405880510e0a18f40298b4100be00a40178b3700c3067c002809f013600f4580800b03f614ec0138fb9068a2d145a18cb11699017e0098b31167e058c01e8b01009600140588051195d014e01e8b010062014a028c04f167e004c59880710002002459d8051166e068402c856b00a50166002809f007a2c040fe820903e62ce2029c005016200f402e8b0080a32cfc01e8b010012004c5988163000a02c41668052809f2cfc02780511671015e00280b100b9014e0808c9920610146028800900020b240098b3102c60014058803d1602390467c405180a200145a38e1101aa1c5a028c0131662058c01e8b01059201446618b3c80a3001401e8b0100262cc4164801103da041a027c01303a60b6a009c0570c0a003c005810e800f42f4002c00b001e001c5a18053000a10245a58165166204440298007168600142048b4b02ca013c5984005800e2d0c01e8b0100262ce402980511662058c59f800f00b2382459d80050c7a329c6c5405180a2015e005800f0221001601e8b01000a004c59c82090d120192028c057167e014c02880071686016401e8b01000a004c59c8209001e013c59881651696314404c404f809e2d1c02880071686004c59c8005007a2c04235846f16922d2c27d80d90dbe0d4a02bc053000e2d0c0b181670171014e02b8b3b00a2001c5a18059000a004c59c8271007a2c0410486890096003c02986c300e62d1420180af051e2d3c02f853b192d017e0098b390eba1e0a02bc051000a004c59c8271007a2c04344804b00e21b0c029c03d1602001400980d91671013e0288007168601640028013167209c401e8b010d12012c00783fd00a62d34057828f167601c402b86c30c82013a02bc053000e2d0c02c83fd001e02bc14a8b3f02ce057c5a59009166501560ab8b3480a72d3c0038b4307fa01440028013167209c401e8b0104121a2400780d9021a2d3439585c90a821abc2ce8319167d01460038b4300b200140098b3904e200f458082090d12003c1f2805101662cfc7048b3b00a62d1c02a8b4f070a2d04018805d0c7a2d3465385410cf1014e0298b4b000a004c59c82710d1200f4580820900a202cc59f8007168601641f68c51169d01560298b4b000a004c59c82710d1200f4580820900a202cc59f8007168601646284053800a004c59c82710d1200f4580820900a202cc59f80071686016400783eb07f20fc45a38b4f168a0a5465e4051800e2d0c02c803d160200140098b390412002c007810f02220b242378b4b07d60fe41f88b47169e2d145a68cbd051e2cec6998ca70c7a013e6d785e4800f002c007804f012a01446ba8006809f004c59c8933000a09c401e8b0104121a24319400780a2015402783ef000e2d12027c00500262ce4138803d1602082434489330205001e0278b47001e32f40028013167209c401e8b0104121a245c28b4f169a0a3c2a18b3b0cf21a0c65386c90c7a0dd4003848080a300140098b39007a022a027c00500262ce4138803d1602082434483e9126618ca009c013023a0012009c057001e004c5a38cbd168a01440278b4280a3004c5a38057001e351a027c013168e015c5a68343000a1a2401e8b01001e02bc2008b4f1c061b2432390348027015c0028297007a2c040078b4d044602bc0098109168606045a780bd081a101c0fd8b4b168a0b2408b839908ca1b6c7fa800300c1004e5a6801306fe2d0a009c53b07ca) (q (ReplayFast.packedGroup 6 0x96e28f85570a5509662f68ed684ab2f841068b2284a30e8c611424b8d2a0972122c299054625ea121c5ed0bde29da120c2e90f2108fe4a2829f1225088e1a3835f0b0a0efa06fc2290076037c652809f0c0614a2110c51d02de145210ec1d301a1086e25985230b160e9210bc6130e121c84394876f079a399a10ac0ab0779084e21985dc8423184430b8a1e841730942c241cb88f620fa0ddc1bb119212ec51e41b1839606c445e42098252139c25342059dfe12fc25e88ca840725d44bd897d200225e2100c7ff101e11ec40041ff95b22b7c2ab8ad083f3136c25440e5820203920fbc4270bbe0f7c06381f387be34341ee41f18a3207b605080ab031907861228fd083bf0c1c0ea41dd8bda025a0edc5ed1ecd07661858f8e8167131c05941d7865a0a1c77441d59c8a208a0e9c5b30b05073e25f811b0872127c81740b3823612d405941cb83622282075c8410f5203ac3fb4187890a061c72d41b38c0a06ca0ddc4b9098223c20d9c5f706163ad20d8c315062622ba0d0c4b7113d066e55c8abd1e3e2afa0ccc3151cb9047608e8df4832f3b8c432419390ce06143d3418f9726275a067c0cf045d061e5ed84d9028d060e08c8dd883030c543c4417794b22aca0b8c3b113fd05a60b7851082bf00840af4095850a0252002c0d50009059e2038eb282cb17bc2f441638c263bb20b0c6111eed057e00b8fa282bb184c379415987ee0a6a0abcb271e8905562c1858708163aa20a9c4211eb1052e17f8c9e826f185c693413589720d3c23f8de480d712dc035412b8a3e00a42ab870f00b9047e2648504823b37dc28341179c7e14d2088c431021f0e846ae839e821b17bc6eb41098bd63af2083c4b502361bba082c4bd1e35040e16280fc8203040456a859115b504062c6858f15a5039656c8adf0b162b7206fc2291ff5037603b84c11866098a06cc42d092d035e1da8e9081a3161c2c1828f0b81013e2c7804e819741442ef40c19d8e1c1a05bc58f016d02fe30b82bf0e8102f62728dd28177184451940b988f21232014c4790051022618a862480e7022403940b798fa189a059cc6f0eda1a8c3788f7f05ed02c62028d08814704b409981750949026e00c802101f5026604f8f0e812f185c3944095845607d2049c23d1e9502463a285e10a55023e2be86a505e902366e68c728117296455f4089841e2c7a039cb1f041a080458a407189be3e82037c0250492093c1478e8680d711fc67240658042005c0e640619c8e14b202fc5a71aed01761a7852a80b7416441d4059880a386a003c00716de2d9412a8b6a80af10841f14055951e1324551405380a621a4420847910a1014e0298f71106d014e23f883280a32b945738ed8809f155c28f85cf0e7214aa026c34d11e5012e08c82f109560e8c795403d80ee13041304031847a40e2017c45307221152014c437069e12f4224401f872631942ef401d82f613d2009c3b50b0d004646984bf097629ba007ca590c4100362c585230d1d002e14a8e1e80132c3c18b8a60800f001c5f9825917b9001e12d825717b1001614485d5056d000e2dc85c1080e161a000c0131662003438e800d0592002459c800700262cc401e8b010006000400280b1013e002c0078c81166e00bc2ca805d167618f40d186570062381c193400f801a0b240048b3900022cf413a826f169e2cec2a78c24801b002459c8013166200f45808001000a02c4005800d167a09bc1398b3b167e2d340d19035006218f46808b32801b002459c8001000a00f45808011001a3ac459d400d801a2cfc0048b39000e004c598803d16020014058800b034600c45998cfb005200bc59b822704ca072a006c00501aa2d1c0048b39000e004c598803d1602000404b809301620a0431f8b4f00ba18f435d8db48013001c0098b31007a2c040018b350002024c00280b1013e026c005800f04e20f2413f827d04ee2cf45a38b4f167e2cec1678cc1192a002459983011c46386409b8b37030e0c3c82f84ff049a14ec5a5832d0b46359a004c01316620014003803d160202c405f4007807a2f52001c001000a00f458080d1167a09c41398b39167e001c001821500962cda003c001000a034459e8273167e09bc59d8275169e09c459c80970126004c59880091686001c31e90bb08b203742328b4903062d2a004c00104e62cfc1378b3b04ea2d3c1388b3905aa30c2000c01316620014058803d1602000404a800d00120154708400d80b22cf401e8b010412013c59c4009800200f402c800501ae00345a28b3500a22d0c0098b31013e2c040048b39009a10bc00f801d169d00360098b31007a0fcc1f8800c8013016459e8057000201445a18009166e067c7078053169d002601e8b0100b22cf402b80050162027c00790310c7a1a1402d8b3b066e002459f405b8c8a1a7431e86cb00b22cf402b800100a22d0c00280b1184a30c429d8b4f169a1724153833704a62cfc7c586310c3a15d42cb404f80b22cf4000803d1602013c34b4059800202540098b31000a02c401e8b0101aa2d1c02ac0552159015e000809500262cc400280b10142027c01e8b010592015c0658b3880af001402a82d9168d01560288b43007a2c041f583ed16962d3c2a8805a80a700141f68e111fa901460098b31000a00f41f483f707ea2d1c708800d969e00345a5404f833e) (ReplayFast.packedGroup 6 0xb4401180170c12342c302849700563f0c070810b00b2020c01b8c0b02a1016621880c9122d00ae30486050c06021c09980a700560c2429a85331f56409c29a8fab00a6125c0dc82d11a1601645fe839f049201a4114858505b6169402f801d1f421cc202cc431072613c48298125152e01647e98bbe81070f9c1cf402b814e0c343028133010e0b4401186091a16029c0af84ed0786180c24b853300a6005c0fe82c910aa0f4c60b8083072600ac829812106e9020e60c83cb16f200dc041402b81920e4c01540a78266021c80786050266342c30488bf1eda343c3088533069a0b9c3f385eb0e8a1b9c05387e8826311fc23d8a2a80572de45968ba300562eca043c1331b9e1ebc18686090266180c3d785350c0a125c0de85330572071c0e481731a1606440438131066e0562098c7af026604c429a81c70c12180c3028497063e0dfc182837286ff1ebc09981310a6a180c0de834305b50556087839f014205521b9c5351f5631ec8138372863f04cc30181310f5e14d40de834305b618140e385331a160dfc207841f08620e4c18f8fab1f821ae41118b190b121f243de8ee50f710d0e7218f970b0904c63d7830d0261020e04180a1021d04c63d783050f5e04cc1f481c71f7a07243048d0b010e180c0c88605092e06f41d8802302e6056419b813106863f0463d85db0b360dca098c41f1dee3f5c09843379f860cda0acc7910ac21e8a098c191068631c47e08fb302623ec4256885502b10fa629a813287630ae4299437f86fe0ec425b84b907b71584492437f87b60dfc25e856114710f9e2cd85d687cb07d47cb8f3882e7016c2b087b708fe1ef2098c173026231c425243db94d2158449543ad93ce11f44f543a994e211f452f43838f46061443143438a6a064416d8e3f177d05665d98c13182e2fac5ff8bf9183e40fc0ac433f875a13d2099c5ff026506666e483a903ed04ce0cc834302650666301855902660c341cc413383320cfc1c18133085a3d94247822103da0bac69f436f8b4a017c26f818a833306641b78342868b0d144244199867e04cc1b7842d20ce21cc3d088390c222df4182819910390f261f2883a86df180c1b7830d07910f1e216848b1f0a032c28a436f8ab204cc19f83831e46180c1b783c9107615641e383e507b6184443d43e588f6212a1edc7a31056212c25f8f4c878f15641e681f7076a0c1443d85eb0f46212c42c881f097e0c54773436f8ab2180c1e4883b0c06156419f848b10f6180c2ac82c102660cfc1b7860b0c2217ac1e343d7897a23121e3c7a310560f1c25f834f0db23c741d18d9d10b10f366e48427130607da1e4c55907310f1e3f8830b0fb50ec625b84b914450ab62118d5506ba0ab41d5d0271e810ea62c48e70874f11f4425433f8bfe0cfa1c6cc2b1df10cfe1c68861071a21cc1d3838d067e21241d8847d099212ec0c283a91bf10cfe19f838d07563df407a906687570cfc1c681910c161e840c282e70fde0c2c2438d7b103a1f64414831500ee2f145b08c7b01090cfe1c68861071a21cc1c68839071a181419f884907560ec61a187a08757061405c83a9862a20721d3c38d067d0e96430847f10710e361c685590c060e92077c35901dd0e9617383050fe10e362ac860310c61564301887b0c16180c2ac8133071a0e6617387f0871b0c343d184bb0c2217ac0c2881f062a0e320aad02702a90e367f28d271d7e1db414b840f1e32188a1c1c6030706180c2ac85670f810e1e012801b03990cf630b833c87071efc2b0886c8703129c2028e9086ff12dc25e892686f302747af43778b42175a1bac41f086202ba190ca5b14cd0c7e18f8321015d0dce1cf8eef19490d4e07b835286e340ec229436f884e3c2c065831c86db1f9c23d87e886cf0c243f1435790a611ec421433190a611f443541a1897e0682099c3310ab2158c301887681c7038c099435590ce11f4427435381e2009a1a4c51d0a2e137c151434588f620e209dc13b04bd0d0e1869066867f0c14833433d8c26282a19bc0e1127d0cc6437855d0c0621b2197c315099237e2193c8b3097e23aa18dc0e301f502ce18d80b286471214228431d884e147218cc4771f9d0c4e11e8724860716c42d980ae86030614028c07700a10bfe08d843b0942394217ec23d1ed50bde383871f1ed5051e229901b09ba051a0b6c62f02da3a2a179c40f07bd0bc6118864d04690bbe0638084814b02947604155814a0552065c0a501950bae0528f0880b3029402c418b814a062a02fc0a500bd0b7e05286a68017029400542d9814a16ba169c0a51fb50b460528fde859b02947dc40ef814a03ba165c0a508350aee0528f7a857302941b342b5814a3872155c0a50e290a9e0528c50854b029462940af814a02ba151c0a5185d009e0528026854313746e9429d8b462c3214dcc8d0bfe129c6ff8fee8523137464685ff1fde37fc80d428b9b3212a2082c1051d750a1e07482c68497092c72a42818d26308411d858484ff069c163424b84961c4213ec5a30b0509ee17387f284f3137428b4277896a1bba13ac615187909ce2f1863a84e310dc086426f9e6a14c2136c58b1eb5097625e8ce4814f12fc12e40a5814e09b43c382e7014a1dda136c78705c61de2053c5f3189a17dc3bf877d014d09ae1038b1284cb162c2e74261896a025a12ec47b0ef5))) (q (q (ReplayFast.packedGroup 6 0x11ec40b40bf861602fa07fce91077e02ac07f838083cf01141b540bfa01e180c05f418b88c6376a05fc3050942079c233813b0c0217ec1f584271b92348c2d584ad0b1216a414b831f017e30b4261818b06fd02fe09d84ad0c1a1d2c390908f017e26944ee82fd12a902fe09d8427095a423c306874b0e421a8c34885eb094610bc3ef834d08860f8c75580750746098c2bd8527017e286a1f5c42d16da131c09d84ad0c1a1d5435a82c907d61cbc2c487690bb6130c14b8f24898f04ec67284ad8c1211a2250c30508ce079c30085fb0941128e09d908f11e621fa250c30d09350c7e5b6831e8937123c2168f65083a14540f68d5688cf119c24d830d06e5119e24d830508cd126e24d830d08c1126e18286010bf604ec2f58b6d093611dc21a876105c61c3440584490edd127e0d28fcb0461126e09d82e3021220420f3c60303cd00c601889b883cf079c0d0448d939612dc4dc448990b612bc433448591fa12d4556448394d612ec46b4481955212bc25a88f488e711cc25f84b1114d11ce4d784b5114911c64d984b71389079e301830d03cd11be18a877088db234425b89c288bf2a1c5be890883cf0c140f3837f08bd11ae4a88b7d1119117e22f8b6d03ce04ec3048ce50c0211a222fc1e708be04ec3048ce50bfa11a6171820088cf17ec2f58b6d0e521d2c09d82e3082e18321fdc2e307f50c9e1718416863f17ac394874b027618320f3c30d060a079a119c8c7063e130451d41e7864e376c23181b703ce08cc0d2446386b20d4c6f143278c0604ec22f832719ca118617187970976201222fc6170c262082193c60308ee0c9c224c34d08a10c9e23b8c75064e180421a43278bd60b8c1938ac110150a0e0f38231046a06941418069056d08ce61c8fcb046615520afca130ab2283209dc15f002e2c9c80780170276158c0ac44359f062182219ca49098223f2218c839097e1e82217ca8713ee39f44b6403195062a2c4b4803113e510ae567855915ad04ee09d801703411076247845118ea3bf48258359077d041e21d84cf020d106e832886e882b008c1df40c3882a157406141cb8396213a20cc4111d7d105e402847f0ffd0fee20b83fb1361105e23f847d13591056480855911f1104e00b89d30ab227621fec3fd096e12fc47643fd94d212ec46a43d787fa41bc1eb44038806227425e889a880712fc260898482ab0554201440988fe11ec4c74405880a236425d8a6c880b12dc25f88f08807289426088d888030d741f1417d865206440be43858aaa3ae41c2845087ff15641ad43fb88f626fa1d4c3a908fe2a6209dc13b0616057a1adc99f13b502060408236827704ec1ad900f02bd04f6157885e827324e409c813d174d0c86549832080ab01542638ece874b005c1fd405b80b615641d240a7885a029c51043fda0de23521fdc9c70ab2271209dc13b07f3005c1718e6a87ef3e647b943ab884635ec1ae83ab1aa90fd64828b7d15010fc64da8b7d11550fbe17189c687db3d5c4c584bd130d0fae1718315132612f44ca43e787ce26a425e89b087d3272425b89b687cf12e425b89a687630c347c74165869e0592164c2e3102104ee09d830d02bd04ee1d8813b019710b46e180cb1ec904ee09d815f07620b2400b83db85c60c9e19384bb098226a21e5c3cb11ba12f446643cb897e130451443c385c603221d8c13b002e0dfe17187ff097e1e5a1b9c2e302a305444d884bb11490b26211835d07c618dc1cd845501ee01fc2a68f0c827717ec304813b002e336209dc13b02be005c17188110bd6005c17182c90e520c142168aa71cb90cee73687fc8277057c182833b002e0dcc19482e302760ccc19c81910ff6202c3e6823d17710cee00b815f060a0a5c09dc5eb05c600245b687290eb61d8435986a10d260cec0c289cf133627244a982f9047a04ea1b9cc390bb10d6e00b8b26864f228c25c88a8863f231c47742c98c22184c4ee40c98192269c26088a4819312fc25e88a2818f032425f80c6856322cc1938a6682a7054c83a892a845323dc2608a42838f130479941b9896612e455141a185c620320b9c173119212cc4724173898212d4518415f802e3e3a0acc2e3100d055625f84bd1191054e25f84b71111054625f8f1082670b9c796412186ea177a08bc0a1056d040e1448236819b16d41de40878342227425d898a802f17fc00b4059945a12e46ed8a94802f04cc02c80170c060fa40e282e70fea15743f84059802e180c0438058819324942608886818f12f444240878ad2158443b4059802e180c3e0855d0f89005e02c830b002e016479187ae80b304cc02c900f010d029e677840d03e1021e099801700b20b4469f842d0c060abc510860b010e14d42d2805f044e042c16d800b02f61462043c49d010618247b686110c0a008c69f82af144210b467780ab080e10340a983d31e62057c299834d097a392c78e84371089020e17387e680b31ebc18681330c06005c5108d3f085a03b41588f99019a33b43d7860502aa11dc299835b0b36342c2c4849d0a660d3429a80ed022e0ac406680c718da14642618cd5060a040c7e08fab094605645aa893b1f4e016425f906f09820f6a02cc6210eda1b9402c8b03044a3f1202cc939089a083c2a1892c806f137c28c402b896a130451740178266373c09980870382029c09980870c06) (ReplayFast.packedGroup 6 0x10be7ca8a1e87e316ec53e8ed280632db425687290c361db43548031085e3b841f8444594e629e42c78a74876716d413885c885131d846ea8e4b0e1a1112037c06f0765027e04f80a10b81045e14482b68207045c1498102822f170408b8080885f10bc4de45c9932e27022e3c581059116ee5458ecb150d11ce3088f5482ef0b8c239405580aa05da2d5c0bf134616aa2dbc5a1144112b62568a82836306c425f85b48997132c53184b511b50ffe5078acd15a22454561435b93460d6c1ff851f0a82184430b82e3134916d64fe8315062e2652251c239094608d22d9cabf154229540148a8c8b57283c4ea8ac9057e16aa2d8c6110c2e2ba445e89e500ee2572112c587044a160a2d7c9fb1f9a25ba2d5ca0f1c6e25d22a1c46906fe210425f87a888d3002412184690422208c44087dd101e220c3d481cf057e0a7c662854301ba130c6e9882e88d311a42d4c1a1201a0562215c42b110221e4666887088570b8c2a641ff885607fa2cfc87d104622043ee8bf71105167604c8c4b047116660c88855198a407c57a85968b27164c3ef440580120ca42024597a03e1eac809886a832f08f40cb4405832213b442a8bc718de407a1fec2b1080a155c1fe456d832215b22cac2c91105164e3e887d70dae1f4a2c0c3f90e5d15f61218569064e004427c45698ad2203c44187a9023a21a22b4c3f90ad115e600882431ede05f22bbcaf719c9106e0c9841b0ae721e42ab88808837158c20d4545817e00442a2457180a62efa2b7c0a9013a02022b6c5ed05fa2bc2089c81b104a205c36b881481c7044c07184ed02f915ae0c88611203e2bca2b4c76905910ffe0c783ff1345159e28f85408ac32f4419c8c028607044c07184ed02fa151c1818606823f22044348851110641ac08f4555899a220a2a9c4c118b515364068809100e4004408454b9c3208da293c4f70a3102ce1948191001202cc5aa879b0f3e1eac3d287991cca1e5a26cc32903220bf426c818f0a4e2f222a3c0bf146e1516411880f057e150e05f80090fba208c438887d0bda38da0fdc09f03f515062f68eea8a7f2ebc66c415982b221c229ecf9b0b0514de01184fa813b02a404e82b683270ca40c880091792407c0c982fd20020e0a295c4ed10aa303a294c2b720b5149e5de85cd1785146e72a8ead15a50bfe43e87a910a221744118871105e0bfc3ee45179e4e0432289c85110d221044388879105e04ac440451187763a42287c6150c2e280a286c6150c2e2802283cadb1ec22b32282c171004d13fe07285d0885710ac2ae856315890c0e181855489fb092412a44fb877627a227cccc51105139e1c084e689a728146ea8a5d151a236c531810713e9073e3d484d310ba203c42081cf104513d641a84bf09621e72279c22d021d0ece1d9858689e33ab443844ef9e9e129a273caaf19fa29fa272cc351bfa21d202ac0551562131454e417780aa2aea045ca59011605dc2628aa089c72e9460a8c1b183a119442340b38f9a1e4c3e787d70faa02cc3ef44e1846606ec51b8e131e5d13664b98ab513a62b3c53a8ac71cca2832106c1bb19c904e6582820d0271034639880d089af400c1de44d592e225f2269c85110ba133c44144d1860607ac2c183b7015d0a3e749858484ab000c2c24225851e0922103c225040e08345924225963a087c5f1401b8046006c07d420f844a134410784d2844b0894106825517de15dc5f44219843e08641068bd289a72c5c58d44d196562c8c2bb8b2e899b203c8278822899712fc25888e6895b29ec8008a86895710b432d82211b1d06e60dc8a2f095e28e2015c02b1189120e3f284b30fd5119e46e84b514c910a621484c109662252214c891096a257a1f9c7090e421dbc6e3857a819303241a384aa86a32a944f043419b7a3dac1a083f306a1105e19985d0829f053c03f84290a3910264a884b712a50ec623e8ce4826b26544cd899d026a264a191c483096e12fc4774201882230a20edc74b0e9a1c2404841d989863c820ccc47b0209060e4a484b7129905062838183028104ee204898908fa262a088c0a1022103267d284a6817f066417180c902761ffc20b86090402184c1d8879716fa1db417387e10bfa20440ab8305017e07643fd8809122a203209dc13b0c123e3c233815682770b8c06484770276182440384ad07621e5c7c78157017e202426583230bfa0d3440881db148212d41d18d9d1005132e230844903b512b61718807019211dc1d88797095a130463a87fc895b0b8c064880108fa201409d81db09430d346ed40c981922c9a235c83f16fa1e9a1f8c9b9136a265448a89bc84db407c5e741d987ee122c2168f8504420632064c0c903330b8c40540c98c26128409d82e31f1e02fc306874b0ea218e425680c9076207645be83f108d609b445640c9895a04ec7c780bf0c1a1d2c17184a106160ec42f580c90e42184c5be83f100d6148c0cc88a88193184c0648728898f071476d44ad85c612843ff44a3850a07ea250c13b0c1a1d2c3a682e31f1e119c40586131f1e0c3438485eb100e1dbc3a2834d1bb61182233c3631885110e783879482d3109c1f140d381a605a2121c5eb048510963098dc4812317b4048408d8c2e02321f5c61308490f262608f9e87030f2443c431f897a23020a1c4bb02850bf676e87a0852f0b8c3fd4263902a)) (q (ReplayFast.packedGroup 6 0x2da42ec8e19058d061e07185f50062310c185830d060a026c2a281038b422da47e385d881c717d4018830506160c346e780e3023e040c1ae8546823f34fc24784aa82071154182830b0062038c6e785f5061a0b1407b832500fe3b342a340e38b422da41bb8c370709027604e809b058d027608a84a28063038c04e830d02063134182900f0362403c071809d061a00c4081811506160b1c022801b01360dac0ac859d1cc1038e04e830d0062040c626830506520d7407180bf0b72039420e89a315f23e342aa40e38206038c1628de281c700c41ae809d061a040c08a8c4d06160c140c381a2813b0c340188103022a3134185830501c602740c781c5023d063e62681ea813b040c071830d189a0c2c182900f013a047e300834a822b01a41ca83930319027608180e300620b1c807830b061a0c14022801b013618041b5842101ae08941d78527049216142a78231013a0bc2071c03106160d6423181b701c5040e018830b061a0c1408a900f0bee17d430783950926040c0048117058e069c0c941178c1e124c2fa830d058a026c0ac4115860a0ca4185830d022a047c08b80bf0b7203944d18af906b5045e08a8305201e00242b88115058a047c186809b060a0c2c0d18069022d05661ca84a2823f0c34018830506160d741b1854700620d8c08f830d060a056408a827f0835047e182830d061600c408a835d01e2113c08f8607031e0f6c51b418f86520d8c004856d02060e2423a84c3198a0b2427c411f9f7632746c284a70156034208ad00f022a0c3408f83050616151208fc031022a047c18283290616403c0c781c303a618041a3849700a60dac1da852a831f00c408a811f201e0b1c182830d008a006c300836b092e014c12a411f860a002208ac30b00620d8c1ae860106b20c341a6830501c6069c162845308ee00240ac8115146e06ec2b185ca822b16a408f40e3858e0a0c1a94031860a0ca4185830d1886038c62685f70bea183c23b8493022a2db40c781a7001215b40c98637072e08b41f184d9117e00c43b08289069e12b43868ead1059064e194856d0ade064c2a683fd16da1ca430d876d0d5210142778119205e206c4128625102d063e1858c43022a0c145b680e30c1e124c23b830d189a17d42fb8329058e03a400d809b094618dc033839707c603ec45f83b30ada1ca43b68405025740dc7a98e90822b038c3078493061a313418585f50bee310c1828329020618dc034839707c622fc08b81a7036e037c27e80a9022a00242b5856d0e8a186c37386a90a9a04ac2778119205e206c40e8813102a00a440b411787420b1c04d81168207040c2c28c370a9608d2071c30501c602fc4d181f101ca310c21540e383e2310c182830d01c6069c1628455031d038e16381f101c60c14185830d041601a46ed809b08ad0a8e2458606831b08840c6851c841707c418684871bb6038a0f8c0e318860c2c18682a3017e07c422a820b034e0adc31b8057063d0ade1058c43060a0c2c0f8845501c60c347c3834a84170b1c0f8c305054602fc4d1830b18862db40718329061a0b146ed824303d618dc02b809b040a093c30d86a9041638ec2c4859e83d702fc4d18329046a08e40f58c3703e20ada151c0e318860c14185830d06061154151863700ae150c0d3860108d20dfc102454381c60c0c16342a381c60c0c22a8c4306160c341828f8705460d2e0d3854286070c2c18282c5054601a418183a10a9e08c2151c235047207ac61b809d054616142a8839a81c7310c071834b017e039418280bf134610ae18585ba86b702fc4d18b6d00221ca430d876d0d52188c10541b1834e063e215818f03620d6a1a5cc4301c60d2c18280090ae30b1c0d3842a86970c342b8834b013601a4182830b01c60b1422b457d8032128a2b8c34b058a038c18684878136128a1a5c451058a038c182830b061a0d2c24344d181f6019c25144878136128c0348457822e0e821dbc4c30af90e861818585186e08c21a5c4870c0d082e05f897d017e2b7450f8e7d13bd038e071830506520c341058457058e18041a5822d06f706442b8434b86160c14071820b058e070c3008457061a0e8469b83290322014c0048b75178a2e3c149c13f19b1082e07184550415038e621830b061a0c14071829308a21512149c30501c60c2c62182c5061a0a4c31b839707c6151a149c547047208d414280d481c70b14185830d060a038c228829300d20644181860100a616d2181cfc9056d0a4e1d08239073a02747e4874e81c7038c105c601092d038e18582c50506310c18683050c020d4c1bd851100de0d2c07183b7041601a4268830284170e6c7188238834713f47e48293041608ba0b3c585186e1734117400382ce000c0f181a4830f068c303818701a107c62df859e81630d1c7a180b103e20f12293c0a90132149a0e9c1d317ca161a2e7ca0f047a25d22e6cfc901a9095619480d70a55035679b82b701aa0f8a0d1c0ad0142095415b81a3045d0c7e43e882f10e20c7c4204529950a2a3471e8a7e859f2e541678bb6822f045c54882308527027c08b8529052608ba2e5c60d0e963f8c0ac45ab93462db42d58e3b0b9339cc56e45bb90fa208c438888306261f722dac329177d04ae2768855173a20043ff880d10121ff4403812b100912b6525896113c628e44d58e6514a1) (ReplayFast.packedGroup 6 0x1d4431c874b02b612fc061812f122a0c5408d808507ad04be30c870907ea0f2c4b68e2b023630a41a6840f18d5030e06189f7025e27ba0adc60d0e9230ac3a886390e9604fc0ad815f88de245418a83d711fe0216042872e82b71864390870907ea0f2c44c8e2b1852024c1a6840f18d6242209fc0c3117a22e4097c58f1eb5041600b860d0e9617ac0848729025e185c50889f702fa04144f2412f802e17ac38487290bc2185c309833d0a5a27c40d3828704e5016e23384bf00b5046e1f88f5b12ae259c48a896c8187223c25f8956814b04fc25f84b512c50246182830d001202442fd812f018611dc05281930bfa06845a985eb05c60a5c7bc87cd1002098408d829f08761cdc13b85d309863bea052c00909ba09e45c0809903da029480d40c3801202442fd812f01862d4c0a1819319ca12d47bc40c3812200242fd815b025e030c0bb8ce48187056c0978009017e0a841e18ce4817b206425a879881230c3400485fb060a024400480c3017a0c9c097837319c904be09782e313a615744e8412f8ac6156417189d8817b02fc30b86190326057c05e8135025e05f630683b503b60d3463583e11a6e00641124135875a11ec23f89f881870c1404880090bfa22fc30485eb026a185c394874b07f6183452280c30bd60b8c1d28419082504d60af82e30269024618680090bf605f4182809108c235ec1fc8193030e33920afca0902bd064e30a861705c626620bec30502fa18042f581a107f2118414b80970e6e0b8c40287cd04021ff20bec0090bf60c140be818785c6201423e880082fb0fe42308ce502b7185c14b40f581ea3a42048c30d001217f41828147012211dc1aa843508a20d3423082970c2e09641d383ee828f17ec0044091860a17ac5a983f90c1a1d2c3a9874d0e1219b43818461028e025c048834d08aa03a41718141133505662d18ff10bae3f1c0128c40828f17ac3a587290c2e04ba0a1c48f028d04fe44984b1112904be171899c82570f4461441179592291c5618ad117ae2aaa089cf990425040e216848f0319038e211840081b71ea425d8868816729fc25f8902814731a47ad40858b122c32040c045007e015a02dc4b111d1010e1b08b9880670d641a9403183962202016c005022e0e6a004c031060a0ca4185830d01c6016c0168de10066108c683835d0bae0abc0f9840719de0ed40048c4d0bee183c62a88cf08ee061a004c4230bae101c67783b50b120d74182830d0012010c25584770916171c0e7404380120d744678243140a38ec2ca403380620c2c186802d0086016c18280331aa6020462682c7036e0b7c29e89e9014602ca040c03101c60c340be8033005a354c186802d00b600c4182830b058e06dc16f853d0a8900ce0718f3d00b63df4303402d80b6038c018830b061a0c14031802d0bee183c163812b072e00c4186830b01c6018c016860f060a17dc02d82c702560e2c6218c4d0652040c004856d117e064404280810baa38642c2811301b600cc5b8813f1781036e3d187ab1c7a1e92040c5d920aa0202019c32903222d546d2856d117e17541138e190b0a044c019812f203e04fc6628b0716a22dcc5b380db08ca3f9a097cb5d059e0cea089c191170e164c0898197171904ae2eb81171ec5018e2118d0707c60abc31b82690afa01fa016c1030062310c02d80e306160c341828085005a018c036c4ab1a7d018e19480090b62090c0c888bf00da0fe43b1866f00c501b65c88b7705262f22016c30d060a0c2c071805b0062310c081808503fa00b4510842d091601b408bd0270b36102c012853d19dd00b6160802d071e0e5c036cf63058d00b624b84590652002445f84770b62090c01683f91b9a01b2042cd1f064a0212036c1910652018e3d48869105e1f745d48142805b06441948c0717222f245948033005a018c2b48bb10c7a056c6d286571f6a2e8202dc2c50a6a0c340958045061600c4162832500fe045c0718305065201b400d809b063603ec1b58159094603841c98d07022a07cc2eb8fc703220024097853f200e063c02d85791105063e72b8bf480db0c340958045061600c4162832500fe045c07183050652113c1ae811f032200242b6806d0726175c2c4818f07f228dc2aa418f97922ddc6088c0d0a06209c3cf406d860a0c3418580e30256045c1ae8031023e113c1628325046a128c11c8c2503c6181c03685d50b0a151a036c39f0bae0df4036805f0b8504ae0718031061a04ac626817d9a7e0a8c255412b861a040c04d801b058a00c429c80e3060a0ca418584a30c6e019c0ca831b01f605f42a285f70c1e11dc1cb85d719de0f8c20688bf0256061e004856d0b3105f62518637064a14e419481870c1e11dc1cb85d707c6017c45f817d098600242b5856d198a165a0c3c63703220ca4004818700a6125c29f4187830e107c21190710a7a0dd410483bc830f00242eb805f076e05f2081c0e31e7a3a9c30340e380620c1418685f501c6040c2db8a21017e16243d48883108217bc25f84cc8207038c2fa803106160c341828103031e061c0e28544830f0c3418280310206063c2fa80e3061614d42a24103830e17d4071803106160c3418282c5008a006c04d900f064a0dac0818243084607cc78280bf0746162400885aa830f0c342fa80e300620c141858c43030e15140c7c3050b42)))) (q (q (q (ReplayFast.packedGroup 6 0x161205ac305000e05cc05a80cf002e000c3028c37044e070c0db8d3f01a600bc2ef40d3861a0644078817d09da21542b040b5860a033c3028003000e06dc02d80df044e18242ef80b501b20e7205ad0270a7902965f68b7b17f6300405a819d04ae1a6202dcd5305be14f2005c2270bb1001e0678605000e0c3400182ad000e033c1868305058e05cc00180170c12026c061805b044a161481383af0b4e108c6838325046a3cdc0ca83e305b60e5408a800b152e014c271405b8136030c00b82250b0a409c1d7858905aa108c02d8d070456043a02dc0d7013603a423b8d07012a3cdc1a680d31162029402d8315031d034e306874b0dca281422680d30b023f944f640d3940a3f944394007819e18140678305058e05cc001800701ee03c4069811f02f606c40128192836314f41668451072e08d20bdc1e5186e14f4166858508a20e5c0cb411f858e03c418683050a6e0d4c0f281a5048e0682069c0cf058e001c0788173061a0c14001801717e205ec01281e5034228140d1858901a611441a6811f009e10d419881550a3e02f43118e690ed902f62f58e4d062a02f20d1c583077a02ac7458cde8343061c66f82db02f23694253417b819e0b1c00380f101ee05cc0018bf1061a0c1400b80270a7a092428883470b0a1144069c58908ee068c027ca050c1a1d246158ce5116a28d418a8622800f033c1868305058e000c04d801b0186079c0038039046a013c0cb8584809f175c2cd8094800f033c1638305061a026c00d8173000603ec003804f01c2006c04d80d305b6075c10a853c81a7006c0f3809b0bae364404a4007819e0b1c18680fb060a026c061904702e6000c00b903702f6161430480d901a6130c2c48005064a001c02f8f9309be30b4136417b819e0b1c18680fb206e038418281730006068416d817b03ad0686163830d01f640dc00d8d8703ce026c0018095873602542ef406f80de009a0c9cc410326160a0cbc0050471064e0028230818730dc35c8fc701860b6a0c3ccad152e129a0bec0270776161a0b9c5ff019f0c1400180bf019e00242d18f05025f05640db812f001105660ad8008819f000c00480bf0b460c14163830d02e6161461b8583019e3c140ac40cf8b46160c2c283050a220a6c1dc835309d6091c17580af019e17720b9c01b013602fc2d1815b1e0a057e2d1804f0bba3f1c7f7415b853613ac27482eb1fe104be29e809182b23fba027cc410a7900ae7f88e191fdd000e04886030122181400181b7005604bc23b8453006604bc015847708a1000e04883050006013c09fc1e5093d013e0158477025e013c1634003812204bc16380f1060a056c015847701aa000c02781e5034a114406880ab1956337a027c03308a1000e048812f060a0b1c07b80f102b60354015830d08ee005c22889e90a2204fc1a6800303ca161412381a106aa10d4198861102aa0964715804f0e0e1404615891506a105561d38862827f114c2888352825f024430183050122005c015815b0c0a18241ab8263200a072c1c080a3922a163c051412b89f60aea08dc295051a1612061c195045d00ae0488603060a030c0488187036e056c09f802b002e069c08d830d025e05f2015c1a7061a005c0af81930c1a1d2461587510c721d2c38481550a6237f41a9806f02e610a4095802a8327005c08d415f834e0c3400b8455069a18343a587510e921c2431c8c2b023614c40aac155090904fe0c381a70122056c00b815f0c1a1d2c3a887490e4218e4615812f027e0556436815510dd057e0618187038606dc048830d002e14dc1a9815f076a08920afc455069a114c29b81a72082057c13788c2830f0244061830d02b6005c0c98b6d032e061c6728b570902238c45a846f0911061e00b86050c1218340c3875102e610a431c829f1852138420781a3891e370c66a818c832f064c04880c3058e03c40ad830d032e05c41a981e5034a093464780a919bd065e74883a3002e18340c3874b0ea21d2439086391856065c219822902aa3c045634197832e10740dd41979d220e8c20e8f2f046616342bd41938122030c0ad830d002e065c0c980d5858e0c34037835303ca0694123835d01aa08c20c9c1870c1a1d4431c817308523d6c2c485850476064a0cbc15b0122005c06182c701ee183418685111d220d4c1da800303ca161411d8247030e18640d08197041906866ed9041022a0d24625822e832f1d2461581930fbe1f3c48a87da83271d4431c874b0d223d6c14f8c2904be0f54418858f1055061e306874b0bd61ca40848617104905f642b84b50f41057e0c88e4905fa15da061c30d0185055648a858f1eb6256209fcac5159e28444bb8093159504be306874b0e12139208dce490a1a3392061c0910c060c140ad8091002e030c50284f519c9030e0ad8091002e18343a581050c32055406183f50e961864235874918561d4431c811b097e057c09f40c382aa024400b815b020a1834218874b0e1238ac1a68619018611ac3a48c2b0ea218e43a58619025e046c22f84bf122a04fa0aac09102b60414218815507ae05de06b83b5058e06dc112415582b6024400b860d0e961c240828dfd034e0b1c06b80c3818605520adc5ff012104be132832b1b7d030e306874918561d4431c80c3025e12fc2228f5b12c904be47e815f116d030e30687491856) (ReplayFast.packedGroup 6 0x246073812905b607a402a8227024102360c38e8520d901a600182c7038a08442298de308ee28dc44187a910a221c443485ed1de901766d2810b09dd0136004853701e20aec08f403d8c0a0022015cac9158600ac6ef402d804e0024302802c805f2854481808d155d00b601380090bf200b4162802e805b000c01e8205005a009c502853500ba090c03480a701161ca43b1876d0dd216cc0268f1f012231ba034c003004e0c2c01780e9007a14d4034409195ba0c5450c403d805e000c016830b05fe03c4168402f804e00242fc802d004e0c2c16381c5034e2814001802f016a090c10280a70116024401e87290ec63a643b686e9033616cc2398f1f085e022454f40b5804e00b4163802f000607140d38455069a029c048ca37140a01742f6815480bb017408b402f805a009c16381c5034e2814001802f04860814019c7290ec21db4386803307fd00be00182c7005a06dc0c58114805b009c00485f9005e0b140488027001200b4185802f0136006c061805a8123009c001830b201e00b401780e900d3281410282430e521db41ff87630dd21cdc441888109ce24542c785571eb6256a02dc4d70a7900be016802700120c2c8078003058e06dc2fc802f00b6034c2ec8589040a090c06988831a7e022c239402f805a009c004900f058e17e40d38003031d00b601380090616000c01780e9208e17e4034802d02f901a6001802700120c2c01785f9208e03a403481b7012101a607880090616015403484fd1f9208c2034c025034a091c0d185c101560cb466f402f804e0c2c16381b708aa0d6401780690bae16941de853c80d313f405680d080bb3b24568405583ca07a427e40278bfa009a026ca9b14fe293c0148ab8807b013c52388fb12ea00ac01e4033826a3a647568adb14a62eb4544402b8b9e2b22013c5ff0be6000c013802b061606440749047016900ae013804d0056137481b841d00360aec02a40278be601340158003009e033451b802700a6378403440278006013c22a82c7069a03240d381b7038a070c02e802f06b2009c2ef812900650336185804d0056000c16381c51a3e107408880ce80d304c4438404d8be6000c807802b06160bfa016c10500d2040a015c5f3009a00b4807802b02b60b1400185ff0a26015604d84dd206e1342015c5f3058e00ac001830b058e347c026900f019d0136016830b0006013407490470be6050c0be404da01e00b418582c70be617fc22a84530a6e070c0179041069a000c0ac804d1102016402a402d825e00b400d900f01360c2c0af80030be6143c513888102e621c2016c5ff0be604bc185802d036e000c07490470123062c0be402d86160244001812f01d20c2c823817d0616062c012802d019a3094123823118963f82066c585019a161a0bec191016904be2ff82c7038a069c18585f3012204bc0be830b058e17cc6f1812f838a069c001812f031f143c513824302cb1d14385816482fb000c2878a3f02f7000c02e834d08a905ce417887910820d3c12c4165910213c443c4131901e208c15f813082ab316409ac52f1c2e147c569405d90e2017462d4131905e21e442888410a3e10dc0b24115910220bc43c885110ba21a443e843b098a086a088c291022209e406c8fd8822313740f6901b094a10547ff4091812209f2082c103091e044206fc897120e240c0ae88fa819f090c10288810fba20bc43c884110e21ea41a7855700ee2bb476b40bd9206155c47d40b5946e1f7441787a9060221a202ec88100b321c42ab887880ab22043ee882f20d61ea457d83d8809f185c3098a18809b17b443840038616000a019cf5105d5000e8078002805b18a480585828007000c2fd86030011000e18280030c0a033a003c4231a0e0abc0f94003800600cc01680030066001c0678609009a014c21385ff00b901360018033000e033c02685ff061a0f32026c0330006108c00380cf002e182424b804315fa17fc1fb830d00fe339419182b1009a0f8a019c0cf0c0a000c02a8007061a05cc24d8055009e11dc02c81b708a200cc2294059819e01540278477061a05cc1988155086a001c5b680170bd60b1c228834d06b2393471580ff04661c1c05e838c809f05cc00380cf00aa0c34001849b002e18343a48c2b0e961c84384830d16da339479788c3046602d43b781a7069a0b1c02c804f0b2206e202cce9107463c0402c81c713c6022451c40b5918630d4119405d8c1211dc802838104c620f41ab83450a2a0c542c8823d0986324a005c1e9044e002c63b85de80ab033c302800702e62db4067830d002e000c06f80a70bd622fc05a875b0ec20c8409a83a918561c34585805514ae147c02e813081bf05cc067830d000e000c304810500a6037a082ca21085a33bc05584db080e0a2a06fc8bf020902d645f8ce4800f0c14003402d861a0eaa003c173005a001c00180cf058a029621181c3036e177c2eb82af044e01bc02f810b05b6052c073402d860a029400380b5005a08dc1628455072a114a016c003014a033c0b98007016a18140db82a9055e08b470c80df0b0a00cc01640df861a040c00b845508a611dc1c885d70b12013c0d0818700be042c16d40a5819e181418281730006001c0db805b016a033c00b8609061a347c06985750b8a07f469f85d9092e014c2d382490149034e70c822d005a)) (q (ReplayFast.packedGroup 6 0xd742528ddd02ea0cfa02cc3b503ed014602c800300a214d401e40598a6a419c028c05100b2000c04ec2e90f6901661e7805180b2014409984b90982000c174888880a301640c8809d00060b1c120830b01d2411c174907300a21eb204ec0590322024400b8609013a3db417384430bfa3d242bb409d80b2024400b810905ce18147a4405980b20244304804d00ff17fc7b6405980b2000c03f84c1048101fe02c8091058e03a418583050006184400b85eb0c3619c417487ad0f221ecc03b8315028a05fc03f40598c1201642608d0e80b3016404886030c2217ac00b810908ee0e642248e4c80b3024402c80958c2217ac00b8083004e024e301839881232c9c30480031d6902360d680dc811711ec08440819daa11742a4407f82120c643ab406f815a0872034c42d20d1018e173836c80bb04242fe8f6c80b30b9c20140558bd638ea027c61712450136304800f00063e9a021c2e9018d00f617487be8077091411f402d847a00b2019ccf51ec900be165800b05561472007c5ff001d007600e87c6805b0bdc72a402b80762c6200ac43f0029009e1a78e4c804b04e43d4401d8f7a11f43dc401b8abe240a008c36308a9003e0018f4500062c9a004c5211fd5000e0048603000500260a38003800617e400185f30011000e182800280170b2c1ef4003861a000a003c3150625000e00380090c0a002c074802f004e0094003830b000600b405380530422090c00887450dce00ac441801d062a043413885e70b5d002e017802700360094003800900060b1c6f081b70386084412180a700221d6c615800b1106003c282805d01ce0b6c0a58d06801f21f443c8591001d00be01782c5004e009429a8243000e00bc185801b0006035c26580330322125c02984ed01162f3479f88828067132c12180e9084e341c79b84ab07c611dc1a684d2805f006c012800700120c2c05282c6804f0c2c0278025804a001c01e4025805e009400380270616006c001802d0086090c07288711106013400880b3010203ec019903712d62a247ce84c3053e155c05b404d8422220c072824301d21d1400e8e3b0dce00cc18a8045007e015c0154043805e00b4003802501d2000c01380e50616084412184cb0eb630ac3a286e71102139c44180591eba24544ad403381f640dc74884c3074611cc05984bf1e52241a017c025058a006c0128027000e0024185802f02e204fc1a9402f800e000c01380e50b72006c5ab8ded09da022c57f84731105009601380070616000c16381a7038a0094121803301ca08443a2875b0e1630ac01783ff00862d6c0ff40438a36141a013c0070012181400d80070616000c0138043005a090c074821101ae132c44087450eb6016444186e71856139c76a858f1eba1352021c01b00120c2c07880f700de06dc06a40278616006c0bb802500060b1c0e28026804b379c00d4007861617fc2fe801b004a000c00387dd00aa125c0298063053a01a404d82c5009a093c5b182af1e0a108c16c804309d60c6c2534069800e015424b80250036341c7828423058e16b42794063800e015424b80250036341c7828423055e168c2d6804300fe0f02003c0250036109c0038fd903da341c80d82eb02523ffa003c0631e0a001c2d180b080ab0094027c3ab003500961858024806700cc059804f097e23ec4858897017a3da4483404f92d629dc5448a85053e155c1254033917612fc4fa402f942a283c7568a1c805727d44fd8dfb140d009e0d38068804b17fc2fe8003005a006c01388810fba21c402c802500a60044017802b058e069c0088b7f0e6e17b47ad858900661d8462c82810a3500ce30b8822805703a406b802b108100be0018027005a009402980110a1e01a40d382c701d2145c72f4025804e00b400d8025034e06dc017817106a6379a017c00310e217b444080590a1e37b42a0817b0a3e03a41c1802e804b006c0018027005a220443887dd058e03a401280f5076a31d423b804f01b617b47f2876301be1c0433781411572057455e4025804e0b1c07b801b000600b443885ed110201643ee850f1bda3f9439b835d0006143c6f6801b1eba30a42c4840f07ba0f8c31b804d00fe009405081670789009e001802d003600cc02a81a7084201a426e82a1004d01a6121850f0996059202ac01b00660274163809b00ae013631b8f37007e08bc0fd807e8067006c02681c3091e00cc6f8404d80360b1c07b803386ba123c0a78056805b131c00d402b809e17bc3ad871f04e22a6c4fd8093153d009e7ec81ed013216f40b6401d9f3a14a200dc30d060a009c00e803d003500762fc8008803700b400e802b01fe006c00e802d00060c2c015904701d210740be402b803a0b1400e8027005a0134004830b201e3a441dd81e7204e00ac01982db032a08d2019c1e5186e01542c28095085a065c2ea839706f500ae08d8186803b009c00482c7011a000c0d381c5005a01a4102802b0016029c00e82db1b4a129c0bc84ee8057090c1088032803b023401382c7038a00b403482430006081418581a704220c440c380a9015a00ac01183bf094a130c00e80a7040603943948cc50e6e07fc7ad8ade805727a409683a3094e13bc26180a701ca00ac66285c8811b009c00482c7038a00b4034824300060814185812b011a02446d284a71106130c66283151045) (ReplayFast.packedGroup 6 0x58c18387dc80e3000c25f8066806b002400185ed1082214443c887d0b163db403586130a3e10dc0ea8035084a38ec1768be6806b21747b68879108212fc03f8d0e804f17fc00480030c0615cc43c888110a2008442080150bda3db4308858f00d621740388259006a009c1a6840f18d60f4a038c003097a12fc1e98d0f084202d46e9406b899e12c423940218c0a17fc00a80cb0006180c004885100e221f4010806a80e30024001888110f23db43088015012621e444084a104b101ae7b685ed1102163473984730746130c26784a510b90086004800310fa3db400a80890012000c2b9888110f200540358015000617b42608217011a343c3b6802103ca01c4762831119bd024e00180090112000c7b680a107a613040468d0f004207940388ddb19be0d3418880c104b502362608d0f091e0dc4061408990ba12cc035cb5707a5005600a806b0c0a125c029800900062144420808b061203f40758aef04e101ae2ff8009002a1814001808b0bda024a00ac5ff0c0a000c7b68089002a0024301887910d201ac428808d07a60c1c18483aa811b132400180090bda331418380670c2217b43fb87dd06660232044c6050bfe00243018879002a01ac0018f6d001221a410885ed011101fe2c881d5062a188c392876d047a012c351830f0302253a035c5ff0006002443484b907a612bc42e8de70976343c7b68d5501c602841d1814d10fa02b425340158c0a002400186030ae622042f6801500d601fc308875b0e5230ac39b805d10f101ae43484bb00cf0c2468740158012000c301857311021104434806b03aa1fdc2f686170eb61a8417d88510f0a21e428f825900ce104400a409390d208447b680898eb630ac0ea808910a101ae00480030bfe21a425c83d3095e217425d8d0f0ae622047b680a1061e21f408081d5062a37cc669872500d61db44c8804b129e1a8c0c0408b90d212dc42040818e0e1c24615873700b901ae39a8f5a806b18442c78e4e802b155c28f8541006a06a41618be7087a005202ac58f00a901762c7805c80d313243088f3f1de5019e2f687630a8237ac38182c30672142439f845b0a15017620b8ec480ab13242394051961a37746e985a50b4e048c1bc80ae80931f9c25b87ec8013014402a860500060ba4120804d002e1ee400487b7097e022a004c003048201343088017001211dc04b81a708a231d41a6855301390026024800305d209040268611002e1834672874b098212d43848721013a1eec00481a71bfa180c3e0400980061eb418282c70f66029407a87c30746002202ac30d00a31494024860900d6015404080670106025468780170bda0b9c3e5805d08ee01442fe8f6d0c2201a43b187eb0cde10e4049834d088e10841ee8057074601d413a81d90289024e2f680171c9a024a028c0830c12343c292805107a6069c6a68d1f00ee0d3c5758c5a80cf40f472d80f90042074403340958c12343c26084bf07a635ec04140818102021403180550102021423b85ff0c1217b47b686110e8a1c2c04a809798ea014204ac017034e37f40494085802e1824084807e8103182402a8d0f098212fc1e980830bfe02c417380170c12015468784bf010612d43f584c107a601243e5806b0142128404b405585ce01ac0408085002e01243e58083014e017423b86090bfa3db404a83d306ce18447f2876d0c123d1c18a8b0b00aa130c2c48f0b1dbe3464064839880d337a4034827b02c2346202ec60900b9029e1738609097a12c41e987eb1bd237446ce8bdb04f607541d181190a4208f42bf87270bfa1aa417c8f6c810b020c17380170c12018c3f480b3033212c430683d30fd61d2c03f82e7002e0d9c17383150e5e021413d846f0b2234640538398810302040358609002e17b46ed834d0bfe180c7b680c7073102ce00b8ce50c2e0d9a040c60500920b9c03586091e8e005c05984771bb60d341b2835d0186120c01081e50bfe180c0388f6d0732337c28f8e2b06221c1c3848c2b010231bc8088d188167005c306874b0e1201ac6ed834d1c56024a035c605002e01ac82486091a1e12ec0c880b705ce110c2bb406ba092005c18480b3010618240ea861700d502ce824801705ce1fa405987eb0c2a12bc1d840b38c12412405e82e700921f2c05b80170c1a1d2c06783d30e42110424c83090166075413d8097186a08f40d78340819f12e40ee8366817b02dc82480170c123db4306874918560b9c3f4808906cd02062c7873701023d6c4a540a7884e0ddc6e480a70fe5025e306874b0e1223cc6d687f280930c2c02440679af60142024c1b30c06182400b80490106018c187860d1a1e1d2c25f81dd03bd01261cc80bd012e123c3048f47002e012406181e5036a07842ff827b1eda164403340bd812e182428f8d0f16ae0f4c02884c1034e005c30483070179025e05b9049002e18343a586090bda0c3c68784bb012e077a066cf971c7e1772055c0a90156170a040c7130eda0202064c58f0c221cec1998054818f1844726407b85ce04ea033c451034a0d3411d8722809301ec0df806706ca03cc02440c381de114205ec5410c2e075205bc2e71e9101f603e8eb6816b0ed426d84df07be01e410e80ae8167374c3148b0c816311dc63a40ad89863ca2050cc75091e0282053c58907e502961da89e900420892050c3b51af6))) (q (q (ReplayFast.packedGroup 6 0x7648c84b71239006e4de84b7139d006600b830f003200042044019802e0c3c18682dd0305005e0008151002e0b7404340178002054400182e102a500560018014801f003c42640158002055a008c0010121002e0008eb4801326ec25b89cc800f161c0378be4800b1e4425f87b6800318143018001061a001400082c50a6a001a002c0050002001c2fc801108a601b41638305001e0c2c0018015009a00241af800a801318440218009006203241c04015834e1f74108803b11021f1c42085ef1a1620bc00c80dd0035002e02b842100161472008c0050002001c16381bd060a17e4007830b000611dc00880151a7e03641f28a2104d231947e080ed0b120b6c6368fc30a32130c00e8017185a013200ec0250f8d005616381bd06160c140078003002a14ca00cc7dd042200ec4408205105e21042f7872901ba1cdc3b6890d00ba240a00ac2b308ee069c1af8395002a2c641a18b6d001221e4411887d0fba00ec0068880802b008400487c6802300140008007058e06f40c54009802e090467284c1013900160008007058e07240de83050bf2003c18580030322004424b8053001214cc1af82b91a3e00541f2801f163233b47df8fc71f82043c16d8375000a0cdc83882230482083c483401580a6125c0c882b3002a006416d820718f6329200ccc7f177d00561598053092e064416b8bbe80130644839801d002e2f3a003c0010006001c2fc803d10e1000600a80010382001c83385f910e1000600c85fd0002002400390670c12009c24e8d0b01060f4c25e80848033002401583c70002182400390670c060e6400c8f6d0c22005c2f580091a32163c01183d3093a020c25e8f5c804700043048f6d002e008c306874918561d4431c805c805700043048f6d0c22001c83380170012009c01583d3005a032c12e8082805b00043048f6d002e00240039067004e18343a48c2b0ea218e468c860300ba0e62015c001000e342c8334027893a018a011c001000e419c23b83690c0a018a00cc2e70f95000600a86050bfe180c00c802b0012009c2fc898d05a234fc216813d144221444208023086e166c000802d07a600cc28c82a5054e05e47e940339eda0624169805f024a21f47c8885c805b3b6c1af8f628003342c000402b8c0617e43fb85ff005500061e987dd1a1e03f40758000805700642fc88790fba22040138841131a3db4308858f1a160f4c25e861b1c7619c418a833503aa0f2403340278032127400440198012001c6268870800301dc000863705de347c11c40158bf23d1a004c5ff0c0a17e47b68015004e00643088009002a005c6e7802a80330064299402b80f63392013c2e7001100661af836307d90056004800720cd002630285ff0bf200247b686110a6621441b180531082022c5ac400b80820312004c5f910e2001e3018605009e0c3403485f90016002400c802700fa013c1858009001617e4027800f00561f7418282c5000e06ac019809b006e0054022803f02d200b201bcf9703ea0a1478a4033801e0c1424d802a800f251c4a0894312421644003402b80760acc03840278bf2002c004807d009e0c2c004800b0bf200640278305058a1f1c013809b0686005401c8072802b002400585f90fba06ac027800f1f5a038416d8c7b1f82329400a40278012002c2fc804f001e01a400c8305058a009c078818b005610b401b402b801600242fc804f001e0c14162802700661f743e381ab03de2c5410f8bdd18da3f045da833517bd009e3ee8525110200ec159806b0356251c4a080a312410066034804f0bf2003c00580090a4a0c14163830b034e1f74032807d0032009c43e904d0e121cdc0158de3005a109c01b819f019900de02380590152075a016c87d040a3d82015c881007613fa013c9471282250c490859100590066004800b0bf2013c18582c70a4a01940d3830500d2003c013802b006e00640cf828f0b4e10b402cc047197e2a5c28c404799be0b6c0b581790a3100de1c38065039a0d0c020804702d210b45f8826700b6061c66f82db02d600da015c2b300b207341a1802a80b300640cf828f1632027c6524027842217b44a3888b128224bc4908027020e01e44a28931098201644944069809e0c2c034407d8f8e156c43c40698012002c2fc804f001e0c14186860500d101e62b3894080d317b400e87dd110621a406d87a91046061418a8299026d00768398935128e01a400e892f065e2482038c5b901ca3012035c56517b901a649a84bb1115013e2fc800b1e8d00d623c8068804f02046fe40218c22013a00ac21904d62c42005c5f90c0a17fc00480030c06009c42880211082005401a887d1e460fdc03587dd108221e47b6887d085a164400585ed07d639cc239823d0746130c0ea81270a323b0c254400b885a12f425f83d31a1e372403e80ed19de02ac20384db03f2002c0a48518806b000c7b68009004e21440108841002a17b4038885d006a2882038c009002a000c0108841004e01c403c8f6d0c22214421b85ed085a288469f85a505d61d1411083090dce11dc075844a80f3000c0ea8f6d0c2217b4510858916b501c600184bd097e0f4c6878427076a0f7c03c8a2101da0dba035c85d00063db426784370bda30fc1e98dc9006b162403540278042180c01385ff001221e4440887d0b1615cc420803500e2) (ReplayFast.packedGroup 4 0x1fbc6268015002e006200ec0110fed006e00887f70bee1f9c3f480070be200d43f640198fd21fb400887f70c4a1db437280291e7a1f9a00bc0110fee17e418b87e0802b17dc005400f80163cf400580010ffe17bc0078007100a17cc2fb8811006a2002009c5f30f91003e626800b802a002a006c00b189a002c00087e10be61fe42fb87e90c1e11dc3f68d951e7604743b687950d461bc4184830f0fc61f2c6138e7d04761fcc009858704a21faa004c5f3001d001e00b830d000e0b740244007802e00040168001003a123400b80270032094c236830900420af41738009001a11c42f9800700360fa418a8022801b00041738009003206b400685f50055003600c8001003a123414f8017004e11b418480211d5a155c28f800d0e1201841f4873700ea0ed417985d2803b0074000802708da0a7405f85f300110076000801f005600c400e8003004a0b9c2fa8008806300040188016803f000400b801f003a00c6172802d861a009200fc00100060094236801b004e005c1848021003e0fa417380090bee0142015c001136a12dc4e34007800e14d2013c017004e0c341f6402780020b741f34007876a001a011c23d004500964c084b712fd008e17a86a90eea37ca010c995096e266a00fc2bd062a16442918623011e1db4351804b0301)) (q (ReplayFast.packedGroup 3 0x17dc3dc85f90f62004c00387bf00120c5c3de90730171000600b87c700021f242fa8011000a1f1400b87c7000e1efc2f687c10bf202ec3d840119e7a002e00887c6800f002c6268dcf000e1edc00587bd002a1f142fb87b90be610dc23c87c90dea14cc3728dee802b002c00a87b90bea1f0400987bd1b9e1edc2f7800700a9002630e87910a76116400c84c1000a1ed424884270a2a002418e40198c2217b43ad8c2b092a17e421685151f121ec2004c09903da109c719816f09ee0ad40c6802f076a044a000c0010011005e0008b26801b003400885f30fed003600687f9003a313400d400d8ff2003400e87e51b9e) (ReplayFast.packedGroup 1 0x1000a0032000c00300020b84007400585ba003a000c30d000217d4005400180161f0400080110f6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27411 : (runProg 6 (evenMask 217) (s27411,get4 s27411 0) p27411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h54 h64 h69 h76 h94 h96 h100 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s27411 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4804 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z972 28),Z5560,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2013 71),(R Z7728 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u123 (R u121 Z3058 121) 123)⟩,⟨⟨(R Z295 u69 69),(R (R Z4901 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1149 7),Z5782,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2264 u12 12) u36 36),Z3505⟩,⟨⟨(R Z514 u12 12),Z5048,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,Z6713,Z1487,Z1487⟩,Z2465,Z3759⟩,⟨⟨(R u32 Z768 32),Z5320,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u100 Z1799 100),Z7061,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2761,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4822 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z988 28),Z5710,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u100 Z2067 100),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4952,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,Z5816,Z1198,Z1198⟩,Z2320,Z3589⟩,⟨⟨Z626,Z5113,Z626,Z626⟩,⟨Z1591,Z6817,Z1591,Z1591⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨(R u65 Z843 65),Z5427,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z7263 u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2852,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4866 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5737,Z1046,Z1046⟩,Z2136,Z3353⟩,⟨⟨(R u7 Z344 7),Z5005,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5854,Z1288,Z1288⟩,(R u62 Z2368 62),Z3644⟩,⟨⟨(R Z675 u30 30),Z5185,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1666 1),Z6893,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2620,Z3835⟩,⟨⟨Z903,Z5480,Z903,Z903⟩,⟨(R Z1921 u69 69),Z7453,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2876,(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4883 u12 12) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5761,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2198,Z3430⟩,⟨⟨(R u65 Z415 65),Z5031,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6029,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2434,Z3694⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1751 100),Z6942,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2675,Z3876⟩,⟨⟨Z943,Z5535,Z943,Z943⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7576 u116 116),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2942 57),(R (R Z4784 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4808 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,Z5572,Z976,Z976⟩,⟨(R u71 Z2021 71),Z7787,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3071⟩,⟨⟨(R u7 Z304 7),Z4914,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5786,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2271,Z3521⟩,⟨⟨Z519,Z5053,Z519,Z519⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6732,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R Z2478 u64 64),Z3776⟩,⟨⟨Z788,Z5373,Z788,Z788⟩,⟨(R u100 Z1848 100),Z7075,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2825,(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4853 u12 12) u76 76),Z35,Z35⟩,⟨Z999,Z5716,Z999,Z999⟩,Z2071,(R u123 Z3254 123)⟩,⟨⟨(R u71 Z330 71),Z4959,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1215,Z5822,Z1215,Z1215⟩,(R (R Z2345 u110 110) u125 125),Z3596⟩,⟨⟨Z638,Z5146,Z638,Z638⟩,⟨(R Z1601 u96 96),(R Z6854 u116 116),(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2576,Z3818⟩,⟨⟨Z873,Z5457,Z873,Z873⟩,⟨Z1894,Z7298,Z1894,Z1894⟩,Z2857,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4870 u12 12) u76 76),Z87,Z87⟩,⟨(R Z1070 u69 69),Z5742,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2157,Z3382⟩,⟨⟨(R u71 Z364 71),Z5009,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5858,Z1341,Z1341⟩,Z2407,Z3651⟩,⟨⟨Z680,Z5198,Z680,Z680⟩,⟨(R u65 Z1698 65),Z6897,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2634 u59 59),Z3858⟩,⟨⟨Z910,Z5490,Z910,Z910⟩,⟨Z1925,(R Z7459 u116 116),Z1925,Z1925⟩,Z2885,(R (R Z4767 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4887 u12 12) u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1114,Z5769,Z1114,Z1114⟩,(R u123 Z2223 123),Z3446⟩,⟨⟨Z440,Z5035,Z440,Z440⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6067,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2441,Z3713⟩,⟨⟨(R u71 Z733 71),Z5274,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z6978,Z1755,Z1755⟩,Z2684,Z3880⟩,⟨⟨Z948,Z5543,Z948,Z948⟩,⟨(R u7 Z1984 7),(R Z7621 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u57 Z2948 57) u59 59),(R (R Z4790 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4812 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,Z5576,Z980,Z980⟩,⟨Z2044,(R Z7792 u116 116),Z2044,Z2044⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z309 7),Z4926,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5794,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2280,Z3528⟩,⟨⟨(R Z541 u76 76),Z5068,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,Z6793,Z1553,Z1553⟩,Z2489,Z3783⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5410,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1855 100),(R Z7143 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2836,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4858 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5729,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2075 100),Z3317⟩,⟨⟨Z334,Z4969,Z334,Z334⟩,⟨(R Z1229 u96 96),Z5831,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u62 Z2354 62),Z3613⟩,⟨⟨(R Z649 u69 69),Z5170,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1605,Z6884,Z1605,Z1605⟩,(R Z2586 u54 54),Z3824⟩,⟨⟨Z887,Z5466,Z887,Z887⟩,⟨Z1902,(R Z7368 u116 116),Z1902,Z1902⟩,Z2863,(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4874 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u69 69),Z5746,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3388⟩,⟨⟨(R u71 Z368 71),Z5014,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5862,Z1358,Z1358⟩,Z2423,Z3666⟩,⟨⟨(R Z700 u110 110),Z5212,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1734 u36 36),Z6908,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2658,Z3862⟩,⟨⟨Z915,Z5494,Z915,Z915⟩,⟨Z1935,(R Z7486 u116 116),Z1935,Z1935⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4892 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5773,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u123 Z2234 123),Z3458⟩,⟨⟨Z476,Z5039,Z476,Z476⟩,⟨Z1461,Z6313,Z1461,Z1461⟩,Z2450,Z3735⟩,⟨⟨(R u71 Z742 71),Z5290,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u36 36),Z7001,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2691 u36 36),Z3884⟩,⟨⟨Z958,Z5547,Z958,Z958⟩,⟨(R u7 Z1992 7),Z7639,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4794 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4818 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z984 28),Z5582,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u100 Z2057 100),Z7843,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z317 7),Z4936,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1193 32),Z5801,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2295,Z3546⟩,⟨⟨Z599,Z5092,Z599,Z599⟩,⟨(R u32 Z1563 32),Z6807,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R (R Z2504 u110 110) u128 128),Z3795⟩,⟨⟨(R u1 Z814 1),Z5423,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1865 100) u116 116),Z7198,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2848,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4862 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5733,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u57 Z2089 57),Z3335⟩,⟨⟨(R u7 Z340 7),Z4974,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1233 u96 96),Z5845,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u62 Z2362 62),Z3632⟩,⟨⟨Z653,Z5180,Z653,Z653⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6888,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3828⟩,⟨⟨Z894,Z5470,Z894,Z894⟩,⟨Z1911,Z7425,Z1911,Z1911⟩,Z2872,(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4878 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5754,Z1082,Z1082⟩,Z2189,Z3424⟩,⟨⟨Z387,Z5018,Z387,Z387⟩,⟨(R u123 Z1387 123),Z5868,(R u123 Z1387 123),(R u123 Z1387 123)⟩,Z2428,Z3677⟩,⟨⟨(R u7 Z713 7),Z5229,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),Z6928,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2668,Z3868⟩,⟨⟨Z938,Z5500,Z938,Z938⟩,⟨(R Z1950 u54 54),(R Z7510 u116 116),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R (R Z4896 u12 12) u76 76),Z288,Z288⟩,⟨(R u7 Z1143 7),Z5778,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2243,Z3498⟩,⟨⟨(R Z487 u76 76),Z5044,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1471 u30 30),Z6597,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2454,Z3754⟩,⟨⟨(R u71 Z749 71),Z5305,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z7031,Z1791,Z1791⟩,Z2738,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z968,Z5552,Z968,Z968⟩,⟨(R u7 Z1997 7),Z7682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u123 (R u121 Z3048 121) 123),(R (R Z4798 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4805 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,Z5564,Z973,Z973⟩,⟨(R u71 Z2016 71),(R Z7730 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u123 (R u121 Z3059 121) 123)⟩,⟨⟨(R Z296 u69 69),(R (R Z4903 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),Z5783,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2267 u12 12) u36 36),Z3506⟩,⟨⟨(R Z515 u12 12),Z5049,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6715,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2472,Z3762⟩,⟨⟨Z773,Z5325,Z773,Z773⟩,⟨Z1817,Z7064,Z1817,Z1817⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4824 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5712,Z989,Z989⟩,(R u100 Z2068 100),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4955,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u32 Z1200 32),Z5818,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2336,Z3591⟩,⟨⟨Z629,Z5114,Z629,Z629⟩,⟨Z1592,(R Z6827 u116 116),Z1592,Z1592⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨(R u65 Z849 65),Z5429,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z7287,Z1871,Z1871⟩,Z2853,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4867 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5738,Z1049,Z1049⟩,Z2141,Z3355⟩,⟨⟨(R u71 Z361 71),Z5006,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1290 28),Z5855,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2401,Z3645⟩,⟨⟨(R Z676 u30 30),Z5188,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1672 1),Z6894,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3839⟩,⟨⟨Z904,Z5481,Z904,Z904⟩,⟨(R Z1922 u69 69),Z7456,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2877,(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4884 u12 12) u76 76),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5766,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2200,Z3441⟩,⟨⟨(R u65 Z418 65),Z5032,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6031,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2437,Z3696⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1752 100),Z6955,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2677,Z3877⟩,⟨⟨Z944,Z5537,Z944,Z944⟩,⟨(R (R Z1976 u110 110) u118 118),Z7584,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2943 57),(R (R Z4785 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4809 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z977,Z5573,Z977,Z977⟩,⟨(R u71 Z2022 71),Z7788,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z305 7),Z4919,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z5787,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u100 Z2273 100),Z3524⟩,⟨⟨Z531,Z5054,Z531,Z531⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6733,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R Z2480 u64 64),Z3778⟩,⟨⟨Z799,Z5375,Z799,Z799⟩,⟨(R u100 Z1849 100),Z7078,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2826,Z4179⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4854 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,Z5718,Z1002,Z1002⟩,Z2072,(R u123 Z3255 123)⟩,⟨⟨(R u71 Z331 71),Z4961,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1220,Z5826,Z1220,Z1220⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3609⟩,⟨⟨Z644,Z5150,Z644,Z644⟩,⟨(R Z1602 u96 96),(R Z6872 u116 116),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R Z2581 u54 54),Z3821⟩,⟨⟨Z877,Z5459,Z877,Z877⟩,⟨Z1897,Z7300,Z1897,Z1897⟩,Z2858,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4871 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u69 69),Z5743,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2159,Z3384⟩,⟨⟨(R u71 Z365 71),Z5010,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1346 28),Z5859,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2408,Z3661⟩,⟨⟨(R u94 Z681 94),Z5199,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6898,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2635 u59 59),Z3859⟩,⟨⟨Z911,Z5491,Z911,Z911⟩,⟨Z1928,Z7479,Z1928,Z1928⟩,Z2888,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4888 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1125 u118 118),Z5770,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2224,Z3447⟩,⟨⟨Z459,Z5036,Z459,Z459⟩,⟨Z1447,Z6071,Z1447,Z1447⟩,Z2443,Z3729⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R Z6980 u116 116),Z1763,Z1763⟩,(R Z2687 u36 36),Z3881⟩,⟨⟨Z950,Z5544,Z950,Z950⟩,⟨(R u7 Z1986 7),Z7627,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4791 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4815 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z981 28),Z5578,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2052 u36 36),Z7827,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z314 7),Z4927,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z5796,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 Z2282 100),Z3531⟩,⟨⟨(R Z543 u76 76),Z5071,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u32 Z1554 32),Z6795,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2498,Z3786⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5420,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1857 100),Z7158,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2839,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4859 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1019 u116 116),Z5730,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2076,Z3318⟩,⟨⟨(R u7 Z335 7),Z4971,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1230 u96 96),Z5837,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u62 Z2356 62),Z3615⟩,⟨⟨(R Z650 u69 69),Z5172,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6885,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z3825⟩,⟨⟨Z888,Z5467,Z888,Z888⟩,⟨Z1903,Z7392,Z1903,Z1903⟩,Z2864,(R (R Z4754 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4875 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5750,Z1076,Z1076⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3390⟩,⟨⟨(R u71 Z369 71),Z5015,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,Z5864,Z1384,Z1384⟩,Z2425,Z3670⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨(R Z1735 u36 36),Z6919,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u123 Z2659 123),Z3863⟩,⟨⟨Z917,Z5496,Z917,Z917⟩,⟨Z1937,Z7490,Z1937,Z1937⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4893 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5774,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u123 Z2235 123),Z3471⟩,⟨⟨Z484,Z5040,Z484,Z484⟩,⟨Z1464,Z6315,Z1464,Z1464⟩,Z2451,Z3738⟩,⟨⟨(R u71 Z745 71),Z5300,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u36 36),Z7002,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2692 u36 36),Z3885⟩,⟨⟨Z964,Z5548,Z964,Z964⟩,⟨(R u7 Z1993 7),(R Z7641 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u123 (R u121 Z3045 121) 123),(R (R Z4795 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4819 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z985 28),Z5583,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2058,(R Z7844 u116 116),Z2058,Z2058⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4941,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1194,Z5809,Z1194,Z1194⟩,Z2310,Z3547⟩,⟨⟨Z609,Z5093,Z609,Z609⟩,⟨Z1566,Z6812,Z1566,Z1566⟩,(R Z2505 u128 128),Z3799⟩,⟨⟨(R u1 Z817 1),Z5424,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7199,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2849,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4863 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5734,Z1023,Z1023⟩,(R u57 Z2095 57),Z3337⟩,⟨⟨(R u7 Z341 7),Z4977,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1234 u96 96),Z5846,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u62 Z2364 62),Z3633⟩,⟨⟨Z654,Z5181,Z654,Z654⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6889,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2613,Z3829⟩,⟨⟨Z897,Z5471,Z897,Z897⟩,⟨Z1914,Z7430,Z1914,Z1914⟩,Z2873,(R (R Z4760 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4880 u12 12) u76 76),Z141,Z141⟩,⟨Z1088,Z5755,Z1088,Z1088⟩,Z2190,Z3425⟩,⟨⟨(R u1 Z389 1),Z5019,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5869,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2429,Z3689⟩,⟨⟨(R u7 Z714 7),Z5233,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),Z6933,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2670,Z3873⟩,⟨⟨Z940,Z5502,Z940,Z940⟩,⟨Z1951,Z7518,Z1951,Z1951⟩,(R (R Z2927 u116 116) u118 118),(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z4897 u12 12) u76 76),Z290,Z290⟩,⟨(R u7 Z1145 7),Z5779,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2245,Z3500⟩,⟨⟨(R Z488 u76 76),Z5045,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1472 u30 30),(R Z6683 u116 116),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2459,Z3755⟩,⟨⟨(R u71 Z751 71),Z5310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1794 100),(R Z7032 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2740 u54 54),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z969,Z5557,Z969,Z969⟩,⟨(R u71 Z2007 71),(R Z7683 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u123 (R u121 Z3055 121) 123),(R (R Z4799 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4806 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,Z5565,Z974,Z974⟩,⟨(R u71 Z2018 71),(R Z7732 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u123 (R u121 Z3060 121) 123)⟩,⟨⟨(R Z297 u69 69),Z4910,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1161 71),Z5784,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2269,Z3517⟩,⟨⟨(R Z517 u12 12),Z5050,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6716,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R Z2475 u64 64),Z3763⟩,⟨⟨(R u32 Z774 32),Z5363,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1845 100),Z7069,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4825 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z990 28),Z5714,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u100 Z2069 100),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4956,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1201,Z5819,Z1201,Z1201⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3594⟩,⟨⟨Z632,Z5138,Z632,Z632⟩,⟨Z1598,Z6835,Z1598,Z1598⟩,Z2560,Z3806⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5430,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1879,(R Z7288 u116 116),Z1879,Z1879⟩,Z2854,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4868 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,Z5740,Z1056,Z1056⟩,Z2145,Z3357⟩,⟨⟨(R u71 Z362 71),Z5007,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1331 94),Z5856,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2402,Z3647⟩,⟨⟨(R Z678 u30 30),Z5190,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1689 65),Z6895,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2629,Z3840⟩,⟨⟨Z905,Z5488,Z905,Z905⟩,⟨(R Z1923 u69 69),Z7457,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2878,(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4885 u12 12) u76 76),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1103,Z5767,Z1103,Z1103⟩,Z2207,Z3443⟩,⟨⟨(R u65 Z424 65),Z5033,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6041,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2439,Z3708⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1753 100),(R Z6957 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2679,Z3878⟩,⟨⟨Z945,Z5541,Z945,Z945⟩,⟨Z1977,(R Z7586 u116 116),Z1977,Z1977⟩,(R u57 Z2945 57),(R (R Z4788 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4810 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z978 28),Z5574,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2023 71),(R Z7789 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4922,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5788,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 Z2276 100),Z3525⟩,⟨⟨Z535,Z5056,Z535,Z535⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6764,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2485,Z3780⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5380,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1851 100),Z7109,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2827,Z4619⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4856 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z5720,Z1008,Z1008⟩,(R u100 Z2073 100),Z3257⟩,⟨⟨(R u71 Z332 71),Z4963,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1221,Z5827,Z1221,Z1221⟩,(R (R Z2347 u105 105) u125 125),Z3610⟩,⟨⟨(R Z646 u69 69),Z5152,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1603 u96 96),Z6878,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R Z2582 u54 54),Z3822⟩,⟨⟨Z882,Z5464,Z882,Z882⟩,⟨Z1899,Z7303,Z1899,Z1899⟩,Z2859,(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4872 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u69 69),Z5744,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2162,Z3385⟩,⟨⟨(R u71 Z366 71),Z5011,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1347 28),Z5860,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2411,Z3663⟩,⟨⟨Z683,Z5201,Z683,Z683⟩,⟨Z1712,(R Z6899 u116 116),Z1712,Z1712⟩,(R u123 Z2656 123),Z3860⟩,⟨⟨Z913,Z5492,Z913,Z913⟩,⟨Z1929,Z7483,Z1929,Z1929⟩,Z2897,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4889 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5771,Z1129,Z1129⟩,(R u123 Z2232 123),Z3452⟩,⟨⟨(R Z461 u12 12),Z5037,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1458,(R Z6095 u116 116),Z1458,Z1458⟩,Z2448,Z3732⟩,⟨⟨(R u71 Z739 71),Z5276,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z6988,Z1765,Z1765⟩,(R Z2689 u36 36),Z3882⟩,⟨⟨Z952,Z5545,Z952,Z952⟩,⟨(R u7 Z1987 7),(R Z7628 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4792 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4816 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z5579,Z982,Z982⟩,⟨(R Z2053 u36 36),(R Z7828 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z315 7),Z4929,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5797,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2285 100),Z3534⟩,⟨⟨(R Z544 u76 76),Z5073,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u32 Z1557 32),(R Z6804 u116 116),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R Z2501 u110 110) u128 128),Z3789⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5421,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1859 100),Z7193,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2846,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4860 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5731,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2080,Z3322⟩,⟨⟨(R u7 Z337 7),Z4972,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1231,Z5840,Z1231,Z1231⟩,(R u62 Z2358 62),Z3619⟩,⟨⟨(R Z651 u69 69),Z5176,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6886,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z3826⟩,⟨⟨Z891,Z5468,Z891,Z891⟩,⟨Z1905,(R Z7409 u116 116),Z1905,Z1905⟩,Z2865,(R (R Z4757 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4876 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5752,Z1077,Z1077⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3413⟩,⟨⟨(R u71 Z370 71),Z5016,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u123 Z1385 123),Z5866,(R u123 Z1385 123),(R u123 Z1385 123)⟩,Z2426,Z3671⟩,⟨⟨(R u7 Z707 7),Z5221,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1736 u36 36),Z6923,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2662 u113 113) u116 116),Z3864⟩,⟨⟨Z924,Z5497,Z924,Z924⟩,⟨Z1939,(R Z7499 u116 116),Z1939,Z1939⟩,Z2914,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4894 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1139 7),Z5776,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2237 u105 105),Z3488⟩,⟨⟨Z485,Z5041,Z485,Z485⟩,⟨(R Z1469 u30 30),Z6339,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2452,Z3739⟩,⟨⟨(R u71 Z746 71),Z5301,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1789 u36 36),Z7005,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2719,Z3886⟩,⟨⟨Z966,Z5549,Z966,Z966⟩,⟨(R u7 Z1995 7),(R Z7658 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u123 (R u121 Z3046 121) 123),(R (R Z4796 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4820 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z5584,Z986,Z986⟩,⟨(R u100 Z2061 100),(R Z7849 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3211⟩,⟨⟨(R u71 Z320 71),Z4942,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,Z5810,Z1195,Z1195⟩,Z2316,Z3550⟩,⟨⟨Z621,Z5095,Z621,Z621⟩,⟨Z1579,Z6814,Z1579,Z1579⟩,(R (R Z2506 u110 110) u128 128),Z3800⟩,⟨⟨(R u1 Z823 1),Z5425,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7224,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2850,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4864 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z5735,Z1032,Z1032⟩,(R u57 Z2097 57),Z3351⟩,⟨⟨(R u7 Z342 7),Z4978,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5848,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 Z2365 62),Z3635⟩,⟨⟨Z657,Z5182,Z657,Z657⟩,⟨Z1659,Z6890,Z1659,Z1659⟩,Z2616,Z3830⟩,⟨⟨Z899,Z5472,Z899,Z899⟩,⟨(R Z1919 u69 69),Z7435,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2874,(R (R Z4761 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4881 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5759,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2194,Z3427⟩,⟨⟨(R u1 Z392 1),Z5020,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5871,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2430,Z3690⟩,⟨⟨(R u7 Z716 7),Z5234,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1749 100),Z6937,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2671,Z3874⟩,⟨⟨Z941,Z5505,Z941,Z941⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7520 u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z4899 u12 12) u76 76),Z291,Z291⟩,⟨(R u7 Z1146 7),Z5780,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2248,Z3501⟩,⟨⟨(R Z489 u76 76),Z5046,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u94 Z1475 94),(R Z6695 u116 116),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2461,Z3756⟩,⟨⟨Z754,Z5312,Z754,Z754⟩,⟨(R u100 Z1796 100),Z7055,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2741 u54 54),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨Z970,Z5558,Z970,Z970⟩,⟨(R u71 Z2010 71),Z7701,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u123 (R u121 Z3056 121) 123),(R (R Z4802 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4807 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z975 28),Z5570,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2019 71),(R Z7774 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u123 Z3069 123)⟩,⟨⟨(R Z298 u69 69),Z4911,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1163 71),Z5785,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2270 100),Z3519⟩,⟨⟨(R Z518 u12 12),Z5052,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6722,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R Z2477 u64 64),Z3775⟩,⟨⟨(R Z780 u12 12),Z5366,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1846 100),Z7073,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4852 u12 12) u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z997,Z5715,Z997,Z997⟩,Z2070,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z329 71),Z4958,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,Z5821,Z1205,Z1205⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3595⟩,⟨⟨Z635,Z5141,Z635,Z635⟩,⟨(R Z1600 u96 96),(R Z6837 u116 116),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2570,Z3809⟩,⟨⟨Z864,Z5454,Z864,Z864⟩,⟨Z1893,Z7294,Z1893,Z1893⟩,Z2855,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4869 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1062,Z5741,Z1062,Z1062⟩,Z2151,Z3359⟩,⟨⟨(R u71 Z363 71),Z5008,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z5857,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,Z2404,Z3649⟩,⟨⟨Z679,Z5192,Z679,Z679⟩,⟨(R u65 Z1692 65),Z6896,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z3854⟩,⟨⟨Z908,Z5489,Z908,Z908⟩,⟨Z1924,Z7458,Z1924,Z1924⟩,Z2884,(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4886 u12 12) u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u94 Z1107 94),Z5768,(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2222,Z3445⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5034,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6043,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2440,Z3710⟩,⟨⟨(R u7 Z725 7),Z5272,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1754 100),Z6962,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2681,Z3879⟩,⟨⟨Z947,Z5542,Z947,Z947⟩,⟨(R u7 Z1981 7),Z7602,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57),(R (R Z4789 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4811 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z979 28),Z5575,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2030,Z7791,Z2030,Z2030⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z308 7),Z4923,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),Z5791,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 Z2279 100),Z3527⟩,⟨⟨(R Z540 u76 76),Z5067,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6789,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2487,Z3782⟩,⟨⟨(R Z806 u76 76),Z5383,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1853 100),Z7141,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2830,Z4667⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4857 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1017 u92 92),Z5727,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z2074 100),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4965,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1227,Z5830,Z1227,Z1227⟩,(R u62 Z2351 62),Z3611⟩,⟨⟨(R Z647 u69 69),Z5163,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1604 u96 96),(R Z6883 u116 116),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2585 u54 54),Z3823⟩,⟨⟨Z883,Z5465,Z883,Z883⟩,⟨Z1900,Z7366,Z1900,Z1900⟩,Z2860,(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4873 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u69 69),Z5745,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2177,Z3386⟩,⟨⟨(R u71 Z367 71),Z5013,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1349 28),Z5861,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2413,Z3665⟩,⟨⟨Z689,Z5206,Z689,Z689⟩,⟨Z1729,Z6900,Z1729,Z1729⟩,(R u123 Z2657 123),Z3861⟩,⟨⟨Z914,Z5493,Z914,Z914⟩,⟨Z1931,(R Z7484 u116 116),Z1931,Z1931⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4891 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5772,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2233,Z3456⟩,⟨⟨Z473,Z5038,Z473,Z473⟩,⟨Z1459,Z6155,Z1459,Z1459⟩,Z2449,Z3733⟩,⟨⟨(R u71 Z740 71),Z5283,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,(R Z6990 u116 116),Z1779,Z1779⟩,(R Z2690 u36 36),Z3883⟩,⟨⟨Z954,Z5546,Z954,Z954⟩,⟨(R u7 Z1990 7),(R Z7632 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4793 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4817 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z5580,Z983,Z983⟩,⟨(R Z2055 u36 36),Z7837,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z316 7),Z4935,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5800,Z1182,Z1182⟩,(R Z2291 u76 76),Z3545⟩,⟨⟨Z545,Z5086,Z545,Z545⟩,⟨(R u32 Z1560 32),Z6806,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2503 u110 110) u128 128),Z3793⟩,⟨⟨Z811,Z5422,Z811,Z811⟩,⟨(R u100 Z1862 100),Z7197,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2847,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4861 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5732,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u57 Z2086 57),Z3326⟩,⟨⟨(R u7 Z339 7),Z4973,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u96 96),Z5844,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u62 Z2360 62),Z3620⟩,⟨⟨Z652,Z5178,Z652,Z652⟩,⟨(R u32 Z1614 32),Z6887,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z3827⟩,⟨⟨Z892,Z5469,Z892,Z892⟩,⟨Z1909,Z7414,Z1909,Z1909⟩,Z2868,(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4877 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5753,Z1079,Z1079⟩,(R (R Z2188 u110 110) u122 122),Z3422⟩,⟨⟨Z386,Z5017,Z386,Z386⟩,⟨(R u123 Z1386 123),Z5867,(R u123 Z1386 123),(R u123 Z1386 123)⟩,Z2427,Z3675⟩,⟨⟨(R u7 Z710 7),Z5225,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1738 u36 36),Z6925,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2667,Z3866⟩,⟨⟨Z935,Z5498,Z935,Z935⟩,⟨(R Z1949 u54 54),Z7508,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4895 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1141 7),Z5777,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3489⟩,⟨⟨Z486,Z5042,Z486,Z486⟩,⟨(R Z1470 u30 30),(R Z6343 u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2453,Z3750⟩,⟨⟨(R u71 Z748 71),Z5302,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u36 36),(R Z7007 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2735,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z967,Z5550,Z967,Z967⟩,⟨(R u7 Z1996 7),Z7659,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u123 (R u121 Z3047 121) 123),(R (R Z4797 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4821 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z987 28),Z5586,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z2062 100),Z7850,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3231⟩,⟨⟨(R u71 Z321 71),Z4945,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 Z1197 32),Z5812,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2318,Z3551⟩,⟨⟨Z625,Z5100,Z625,Z625⟩,⟨Z1590,(R Z6816 u116 116),Z1590,Z1590⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨(R u65 Z840 65),Z5426,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z7262,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2851,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4865 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5736,Z1044,Z1044⟩,(R u57 Z2099 57),Z3352⟩,⟨⟨(R u7 Z343 7),Z5002,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5852,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2367 62),Z3642⟩,⟨⟨Z663,Z5184,Z663,Z663⟩,⟨(R u1 Z1663 1),Z6892,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2619,Z3833⟩,⟨⟨Z902,Z5474,Z902,Z902⟩,⟨(R Z1920 u69 69),Z7440,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2875,(R (R Z4762 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4882 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5760,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2196,Z3428⟩,⟨⟨(R u1 Z398 1),Z5029,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1398 28),Z5872,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2431,Z3691⟩,⟨⟨(R u7 Z719 7),Z5260,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1750 100),Z6939,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2673,Z3875⟩,⟨⟨Z942,Z5508,Z942,Z942⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7537 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4783 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4900 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1148 7),Z5781,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2254,Z3503⟩,⟨⟨(R Z492 u76 76),Z5047,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1476 94),Z6705,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2463,Z3757⟩,⟨⟨Z758,Z5317,Z758,Z758⟩,⟨(R u100 Z1797 100),Z7059,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2744 u54 54),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z971,Z5559,Z971,Z971⟩,⟨(R u71 Z2012 71),Z7727,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u123 (R u121 Z3057 121) 123),(R (R Z4803 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27411 ok27411)
