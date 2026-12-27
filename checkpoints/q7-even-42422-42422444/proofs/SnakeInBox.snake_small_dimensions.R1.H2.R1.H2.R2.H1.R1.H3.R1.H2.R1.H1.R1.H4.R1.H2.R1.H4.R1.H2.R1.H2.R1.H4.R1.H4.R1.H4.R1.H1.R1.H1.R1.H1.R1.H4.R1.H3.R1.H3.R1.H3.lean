import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s41694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 130857454469230) (lf 57349)) (node (lf 87421711769747) (lf 900803496411463704) (lf 87421711769747) (lf 87421711769747)) (node (lf 483357) (lf 954865383100809274) (lf 483357) (lf 483357)) (node (lf 119311240331416) (lf 828744804740546580) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 79791760605869319544422404) (lf 3260783) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10805813393) (lf 12482723880) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 1053958868554301524) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 6493974572352735019030) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 11543085067) (lf 1140957193) (lf 1140957193)) (node (lf 58826892337187) (lf 900814491930394668) (lf 58826892337187) (lf 58826892337187)) (node (lf 8043708269824413548682) (lf 1044917586049024008) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407344877774) (lf 7305658338692754096160) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 84022336846697872777953286) (lf 963872583899070522) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 13691240524) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 828743704692031500) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204357) (lf 3457353) (lf 127557845057604) (lf 1204357)) (node (lf 18143888236565) (lf 1035911485635477528) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292319) (lf 8486421118188385828936) (lf 12819292319) (lf 12819292319)) (node (lf 712735) (lf 7969714097152671875092) (lf 712735) (lf 712735))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 15235080355) (lf 954865381221548072) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1053959969005453398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 7305703369191469744150) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940553) (lf 13422911560) (lf 14026940553) (lf 14026940553)) (node (lf 8633913991695816810634) (lf 1035922480751755308) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362968260748) (lf 828753600028393480) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023635) (lf 127555698163744) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551422750854) (lf 1035953267949748324) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 125358956118106) (lf 12550824099) (lf 12550824099)) (node (lf 14295908500) (lf 7674539165976971395084) (lf 14295908500) (lf 14295908500)) (node (lf 3162391) (lf 127555698245674) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 86321998758028) (lf 117658213859356) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 8634112164368642523208) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 792714902841458708) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293049477) (lf 9060728843) (lf 95118293049477) (lf 95118293049477)) (node (lf 125355399856260) (lf 126451354222632) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101460473106039095304) (lf 126452293894246) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630363545429098570) (lf 127553415708694) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013723795) (lf 15436177510) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 12214730806) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 891813890416492552) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 1044953871543894048) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 7822122132363240767512) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 15704457322) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270019068102) (lf 7969759128750899150860) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211553) (lf 1044939578966261808) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 10671579287) (lf 1026906485403975708) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 8486484170782192386124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 972858889278619668) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 327687) (lf 1187979) (lf 1187979)) (node (lf 127005875364007) (lf 11543707692) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 6051198663690790535176) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 7305631313796454940698) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 86321931657349) (lf 1138814) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (node (lf 114912791199944) (lf 7969885227341442498568) (lf 114912791199944) (lf 114912791199944)) (node (lf 3227907) (lf 7674737337554715590692) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394313) (lf 125354526933016) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 954863184614424630) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 1071957875780075532) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260715) (lf 111063023042628) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 7674737351848366751806) (lf 548869)) (node (lf 120407060603027) (lf 7896161310237346398232) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 963872583295090746) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558295504352788506) (lf 1044917586854330388) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (node (lf 2617548835) (lf 14362001448) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 116556689244244) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 7674566193072293806102) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731785) (lf 1026915279751708683) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 7896161321232462676012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 6051252706886319079432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407076245678) (lf 8781415878990712094752) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84023517546408279781031942) (lf 102263642062906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914795126800) (lf 126458065109076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 7453151215494289850380) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 7674737338654227218470) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3244363) (lf 8781587036667273412678) (lf 1204359)) (node (lf 1946378253) (lf 85769960357916) (lf 1946378253) (lf 1946378253)) (node (lf 12819308721) (lf 7896161336625625464904) (lf 12819308721) (lf 12819308721)) (node (lf 8523571287) (lf 6493992585651732906004) (lf 8523571287) (lf 8523571287))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351717) (lf 102263037575208) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1026940570264436826) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 101165136642070) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252833928) (lf 14227767303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131685) (lf 94566053969964) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 7674593206973476683784) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 891800691847757856) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346069) (lf 126453166243942) (lf 48929945346069) (lf 48929945346069)) (node (lf 30239992635415) (lf 14630715482) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401623) (lf 720652910756888588) (lf 5973401623) (lf 5973401623)) (node (lf 3293463) (lf 8781623050071129653290) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 2483134469) (lf 2483134469)) (node (lf 2214846487) (lf 128653330300956) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 1053952272424058952) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 8781442893991406600212) (lf 6913024067) (lf 6913024067))) (node (node (lf 6346382602072256233604) (lf 10200743947) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239724216359) (lf 8456634408) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 5460866824533992112136) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962059) (lf 8781541974282720559126) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 15704612970) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96768634470564) (lf 112162668904506) (lf 96768634470564) (lf 96768634470564)) (node (lf 1712209) (lf 1071957875511640072) (lf 1712209) (lf 1712209)) (node (lf 135805122822326) (lf 7969741127546529169444) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715631349911) (lf 1026904284635398168) (lf 101715631349911) (lf 101715631349911)) (node (lf 100617327796375) (lf 1032312) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270018969750) (lf 7010555458514021908492) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (node (lf 1318945) (lf 85770363666460) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1035940072937799756) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 8781541973183208931348) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695889) (lf 100059182333963) (lf 1695889) (lf 1695889)) (node (lf 1035927981531652230) (lf 8486322023603420708908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 666607516205088776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856897071) (lf 7969786158045244817434) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 702645114753925252) (lf 918834384642424839) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (node (lf 114912791167120) (lf 1044949471886704648) (lf 114912791167120) (lf 114912791167120)) (node (lf 3318163) (lf 1071984265669754916) (lf 3318163) (lf 3318163))) (node (node (lf 7969714099905612644488) (lf 10201530392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 963870384271835190) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 127552744620044) (lf 8120901657) (lf 8120901657)) (node (lf 3211569) (lf 130854232637508) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 8781623061066245931070) (lf 286731)) (node (lf 120409073901723) (lf 954846691940007960) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 8634112156672061128762) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14698496154) (lf 7305604288900155785236) (lf 14698496154) (lf 14698496154))) (node (node (lf 900803497552822404) (lf 3482023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6644097059) (lf 15704342568) (lf 6644097059) (lf 6644097059)) (node (lf 127007083520195) (lf 981902374564741206) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 828753600967917590) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 12214919222) (lf 5436088337) (lf 5436088337)) (node (lf 129204227498147) (lf 954857687458938924) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 720650711733633032) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 7969786161343779700768) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 118208171548823) (lf 963886877550231636) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318457409680) (lf 14228111444) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 8781623047872106397734) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3440973) (lf 7969930299621600002122) (lf 1335435)) (node (lf 1946329101) (lf 8412490002516081475612) (lf 1946329101) (lf 1946329101)) (node (lf 1564849) (lf 954873080219074632) (lf 1564849) (lf 1564849)) (node (lf 12913288354633530064926) (lf 7010510426915794632724) (lf 12913288354633530064926) (lf 12913288354633530064926))) (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 55528088969221) (lf 963886874261880872) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933703852103) (lf 119855224127578) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638249700) (lf 1071957876451164182) (lf 15638249700) (lf 15638249700))) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 109963377180726) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 828759097586614280) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1071944679626932256) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 126453166358630) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 15301738596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839052823) (lf 1044923083875680268) (lf 5839052823) (lf 5839052823)) (node (lf 3522841) (lf 909828291610361904) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 4228112411) (lf 7527091322972686172188) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 8634031101774372962380) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 972878684514615316) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 963853892201398296) (lf 253969) (lf 253969)) (node (lf 56628540203047) (lf 112161729380396) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668971721) (lf 630578719186059272) (lf 128107668971721) (lf 128107668971721)) (node (lf 130857656139978) (lf 1044949472826228758) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46731190542357) (lf 1138800) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 7969849198544423469064) (lf 62127843418185) (lf 62127843418185)) (node (lf 25233924184) (lf 1044928583044513828) (lf 25233924184) (lf 25233924184))) (node (node (lf 119309428007063) (lf 774702707247513624) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 8486403093894271664182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1044931879968833548) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 7969930285327948841008) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (node (lf 2214830097) (lf 918828887084204072) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115943860034904130) (lf 963886876006727764) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369781412) (lf 8781587009179482718228) (lf 15369781412) (lf 15369781412))) (node (node (lf 1302663) (lf 125353654517800) (lf 1302663) (lf 1302663)) (node (lf 26940786663433) (lf 7527109346167288709164) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 1044916486537379848) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324271) (lf 891797393312874522) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954848892909928580) (lf 981884783385329718) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819226795) (lf 116561923440716) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1071984263790706696) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 1044931881713664038) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161560200) (lf 8486322012608304431128) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911211163) (lf 1026920779055136822) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764505) (lf 8781541968785162420236) (lf 119311441764505) (lf 119311441764505)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 1071965570347876420) (lf 548899)) (node (lf 8043618172539944263818) (lf 963853891194765336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 1053944575842664506) (lf 12819325111) (lf 12819325111)) (node (lf 745551) (lf 828750302298767380) (lf 745551) (lf 745551))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 12013838499) (lf 981884780365135912) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1026938371241181270) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 7969759134248457289750) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 12482723851) (lf 11879456909) (lf 11879456909)) (node (lf 129205167055019) (lf 981879284283686956) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920055308) (lf 1044923083607244808) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 101165807730720) (lf 811059) (lf 811059))) (node (node (lf 6715326495144419672198) (lf 117656200593419) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405331) (lf 128657222615126) (lf 3691405331) (lf 3691405331)) (node (lf 119311307530389) (lf 8781325796003048243212) (lf 119311307530389) (lf 119311307530389)) (node (lf 3391763) (lf 7969786166841337839658) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1597603) (lf 3211601) (lf 1044953874765119568) (lf 1597603)) (node (lf 88521223348365) (lf 102265050841116) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515681) (lf 963880279876485192) (lf 1515681) (lf 1515681)) (node (lf 5973352481) (lf 6494019607249497178132) (lf 5973352481) (lf 5973352481))) (node (node (lf 112709673787525) (lf 1105931) (lf 112709673787525) (lf 112709673787525)) (node (lf 125905692565637) (lf 1035947767908483112) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 125352782200932) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638233288) (lf 1044939577221431318) (lf 15638233288) (lf 15638233288))) (node (node (lf 10403094675) (lf 14630871130) (lf 10403094675) (lf 10403094675)) (node (lf 3288702989) (lf 119858981978166) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 7969786148149640167432) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 8781541979780278698016) (lf 8523800663) (lf 8523800663))) (node (node (lf 10330573015638421454868) (lf 9060728944) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101717107957911) (lf 15435956326) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 7674593209172499939340) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 1071957878195994672) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (node (lf 516127) (lf 7896161312436369653788) (lf 516127) (lf 516127)) (node (lf 46734143692867) (lf 8412679180088710447180) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 1044939577087213588) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 83571944439832) (lf 385055) (lf 385055)) (node (lf 88859811120685952419553286) (lf 125355869110316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882211819656) (lf 7969624018563054534664) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1071985919098699946) (lf 1071984264730230806) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 83418980732527781374738436) (lf 1138808) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 12483231802) (lf 7449485359) (lf 7449485359)) (node (lf 7583965201) (lf 936823494653018120) (lf 7583965201) (lf 7583965201)) (node (lf 3162371) (lf 909828290805055524) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 112160387203096) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 900819989488533558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 909828289194442764) (lf 5973401625) (lf 5973401625)) (node (lf 3457321) (lf 972881985465417790) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926082057) (lf 3441003) (lf 40134926082057) (lf 40134926082057)) (node (lf 10805829789) (lf 1035922479140667432) (lf 10805829789) (lf 10805829789)) (node (lf 97926681115943860034904068) (lf 1026937271729553492) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13208400242012121219142) (lf 7010456384819777716246) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695903) (lf 9329115176) (lf 1695903) (lf 1695903)) (node (lf 1333088032240467976) (lf 837764097147093036) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410416439491) (lf 675614715459846152) (lf 120410416439491) (lf 120410416439491)) (node (lf 110621361578709332299202606) (lf 7305649331493499338784) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 30238650343447) (lf 100064887177270) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 126457528238156) (lf 16040583343) (lf 16040583343)) (node (lf 6107586579) (lf 6051198665889813790732) (lf 6107586579) (lf 6107586579)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 7527172385566955733016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 8486421110491804434490) (lf 104466155389082) (lf 104466155389082)) (node (lf 977398781112287384) (lf 1044953870201716748) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244349) (lf 127557308973136) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 90117) (lf 3309887) (lf 891817184522174526) (lf 90117)) (node (lf 102815008792731) (lf 900803496814116888) (lf 102815008792731) (lf 102815008792731)) (node (lf 368669) (lf 954865384040333370) (lf 368669) (lf 368669)) (node (lf 1794139) (lf 7305586274501646270484) (lf 1794139) (lf 1794139))) (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10805780625) (lf 13422362664) (lf 10805780625) (lf 10805780625)) (node (lf 98530627489893313900199942) (lf 1053958869493825620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 828750302432985110) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731789) (lf 11543863340) (lf 2214731789) (lf 2214731789)) (node (lf 58827831877675) (lf 7896125292435443646508) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 5903651732698609958920) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877742) (lf 1044926383752790048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517438318590189256710) (lf 981886982408585274) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695639569) (lf 117661971955796) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698602707) (lf 7010429357724455305228) (lf 14698602707) (lf 14698602707)) (node (lf 3195149) (lf 1044939578295173158) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335429) (lf 3490121) (lf 130857453862980) (lf 1335429)) (node (lf 18143888236557) (lf 83571340410904) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 918844282663174216) (lf 105015911309487) (lf 105015911309487)) (node (lf 1040463) (lf 1044923084412551188) (lf 1040463) (lf 1040463))) (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 12013887651) (lf 1035930175722176552) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 117655798153302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 7674638250666331865110) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879587985) (lf 13690830855) (lf 11879587985) (lf 11879587985)) (node (lf 8633913990596238000266) (lf 1053936878321745964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758972044) (lf 7010510420318724866056) (lf 13758972044) (lf 13758972044)) (node (lf 2023603) (lf 1071957877122252832) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 125352782102535) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (node (lf 14497259668) (lf 6125039685380314759180) (lf 14497259668) (lf 14497259668)) (node (lf 3211543) (lf 7674737340853250474026) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 87971467526284) (lf 119857237147676) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033730115) (lf 1035937872975020104) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 7305703368091958116372) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479093893) (lf 83571943735320) (lf 112710479093893) (lf 112710479093893)) (node (lf 125355869642884) (lf 126452293746728) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101460473106039078920) (lf 128650914431082) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630363545429098538) (lf 1071939182068793366) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161207443) (lf 15704342535) (lf 14161207443) (lf 14161207443)) (node (lf 95119232770189) (lf 12214796342) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 936849886690279432) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 8781623044573571514400) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 702645112806801432) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669463) (lf 15704506474) (lf 135802102669463) (lf 135802102669463)) (node (lf 972895731106496662) (lf 1044928581433901068) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244321) (lf 891809487940780080) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 12819095707) (lf 1053928082765594652) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 981896877409255500) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542276) (lf 1071938082557165588) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187975) (lf 1105960) (lf 1187975) (lf 1187975)) (node (lf 819750800901554310) (lf 11543756844) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829174317131) (lf 6124985639985762959368) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929839) (lf 7674566195271317061658) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525703317) (lf 900819985864507399) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 1044943974328483848) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3252619) (lf 1044946175230820388) (lf 3252619) (lf 3252619))) (node (node (lf 119309428072601) (lf 126454038577176) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341803) (lf 954863185017077814) (lf 4228341803) (lf 4228341803)) (node (lf 66526426865689) (lf 7969849200743446724620) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 114361557975108) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 7969885257028256448574) (lf 286727)) (node (lf 120409073885339) (lf 8412670144302153367576) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 8634103149472806371386) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 6125012668180596998164) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 684626317392527492) (lf 3408241) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2885984291) (lf 14630469672) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8412697199984778100822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 7969714098252183502870) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 1035922479140667399) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 8486457131592242069548) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 6125039683181291503624) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 828759099197227040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 100615582834835) (lf 102263642112058) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914795094032) (lf 128657088397396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 7674512144379207122956) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 7969885243834116915238) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3260747) (lf 1044953874094030918) (lf 1335431)) (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308705) (lf 8486457146985404858440) (lf 12819308705) (lf 12819308705)) (node (lf 8523571279) (lf 1044925283435839508) (lf 8523571279) (lf 8523571279))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528088969251) (lf 963880277192015912) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453701) (lf 1035947769519194202) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 936849887629803542) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 94566456623148) (lf 3288703019) (lf 3288703019)) (node (lf 5436465223) (lf 7969741112153366380552) (lf 5436465223) (lf 5436465223)) (node (lf 135255098540210) (lf 936836688792551456) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768329) (lf 126452897874022) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 14630764634) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 7305631306099873546252) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 4228128799) (lf 10469900316) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 109959216758856) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 855785094202769428) (lf 6913024035) (lf 6913024035))) (node (node (lf 7526974222789667537028) (lf 819738704125280280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628003282983) (lf 100067101294636) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107668906183) (lf 5682227753418909384712) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962027) (lf 1044946174291296278) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 917511) (lf 1220629) (lf 1220629)) (node (lf 96768634470540) (lf 116560715481146) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843434569) (lf 855758700554993672) (lf 62127843434569) (lf 62127843434569)) (node (lf 206716307161176) (lf 1044926384021225508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307817394327) (lf 94568200896536) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642742935) (lf 7822257256844736544822) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 7305703363693911605260) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227941) (lf 7969885249331675054128) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 2214846493) (lf 11543085096) (lf 2214846493) (lf 2214846493)) (node (lf 46734412128261) (lf 112158240014412) (lf 46734412128261) (lf 46734412128261)) (node (lf 15571132642) (lf 7674755343157132083220) (lf 15571132642) (lf 15571132642))) (node (node (lf 1302667) (lf 112155286634503) (lf 1302667) (lf 1302667)) (node (lf 8486322024707295297670) (lf 8633895976193365557292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 7305577260705321746440) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574767) (lf 101165405077530) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822122132367603810436) (lf 954863185621057590) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 13422690376) (lf 12819243183) (lf 12819243183)) (node (lf 114912656949392) (lf 8781587002582412951560) (lf 114912656949392) (lf 114912656949392)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576596) (lf 10201579544) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11584834533905444192282) (lf 981884781841825846) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426767385) (lf 1071933684510654476) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244337) (lf 936857586492899398) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 936857579513495620) (lf 548875)) (node (lf 120409073868947) (lf 954846692342661144) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070832476190) (lf 1035930176393625658) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 120410617757850) (lf 7674539170375017906196) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 900803498022609030) (lf 3506545) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3422904355) (lf 917544) (lf 3422904355) (lf 3422904355)) (node (lf 118211393167559) (lf 8634103164865969160278) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143526599) (lf 7010510428015306260502) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 12214255627) (lf 5436219409) (lf 5436219409)) (node (lf 129205167038635) (lf 8412679162496524402732) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 7305631303900850290696) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723467824) (lf 1044931881311010848) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 118209782161559) (lf 116557293224020) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 5903633720499123699724) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260687) (lf 1071984265803972646) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1044949476315889738) (lf 1597579)) (node (lf 88521223397525) (lf 774704905331245084) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564833) (lf 954873080621727816) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 7969741118750436147220) (lf 729169) (lf 729169))) (node (node (lf 81000834017453136196747268) (lf 3441023) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773096719422698307588) (lf 1053958868151468072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453641) (lf 8634112179761805312100) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 7305766419586253045782) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570224147) (lf 14362001419) (lf 5570224147) (lf 5570224147)) (node (lf 3020251149) (lf 112162400469046) (lf 3020251149) (lf 3020251149)) (node (lf 647243) (lf 792708305771692040) (lf 647243) (lf 647243)) (node (lf 8121147479) (lf 7453376406470775062560) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233365) (lf 128652189499498) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512780695877238806) (lf 15301804132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 7969732107153134878732) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162395) (lf 936849889374634032) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 10000343173) (lf 10000343173)) (node (lf 253979) (lf 8486322014807327686684) (lf 253979) (lf 253979)) (node (lf 14161633475) (lf 954875278705459276) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 127555698065428) (lf 15369789603) (lf 15369789603))) (node (node (lf 385041) (lf 981868290710913048) (lf 385041) (lf 385041)) (node (lf 88858040197222780681601030) (lf 116559775957036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013001) (lf 7305541231908302716936) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857656139946) (lf 8781587010278994346006) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46730922074117) (lf 983047) (lf 46730922074117) (lf 46730922074117)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (node (lf 7583965261) (lf 1044939576281907208) (lf 7583965261) (lf 7583965261)) (node (lf 8523800687) (lf 828759099465662500) (lf 8523800687) (lf 8523800687))) (node (node (lf 88520954912905) (lf 100065759117336) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 8633977046484216512566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 8781442889593360089100) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 1044953872617635888) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134925950981) (lf 3457383) (lf 40134925950981) (lf 40134925950981)) (node (lf 2214797329) (lf 954857684640038952) (lf 2214797329) (lf 2214797329)) (node (lf 97926090784102505085681668) (lf 963886876543598676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15571132580) (lf 1044953870738587668) (lf 15571132580) (lf 15571132580))) (node (node (lf 1433735) (lf 126453166161960) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 8486340038001930223660) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 5903633718300100444168) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 7674737332057157451802) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954848893111279748) (lf 1026920779927552054) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16040452267) (lf 117661435084876) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 5534689831825006821388) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 8633895965198249279512) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1035927977907241014) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441666201) (lf 7969930265536739541004) (lf 119311441666201) (lf 119311441666201)) (node (lf 3522871) (lf 936859785516154954) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 972891874627551300) (lf 77978150488493595035746308)) (node (lf 8043618171440365453450) (lf 963853891597418520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 102263038017594) (lf 12819325103) (lf 12819325103)) (node (lf 1040475) (lf 720657308803399700) (lf 1040475) (lf 1040475))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 15235063971) (lf 1035927976698888232) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1035945570093285462) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 8781415873493153955862) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 12483387450) (lf 14026940557) (lf 14026940557)) (node (lf 129205167022243) (lf 1026915281496997932) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082829) (lf 828752500516749320) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 891813892027105312) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 1035947770123173978) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 14362214486) (lf 12550856883) (lf 12550856883)) (node (lf 14497259730) (lf 6125012663782550487052) (lf 14497259730) (lf 14497259730)) (node (lf 3178773) (lf 1044931881982099498) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 8781623070961850581072) (lf 7158066364012550996100)) (node (lf 720662262378037388) (lf 109961632350236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1450145) (lf 981894677446475848) (lf 1450145) (lf 1450145)) (node (lf 193519952724000) (lf 8781415872393642328084) (lf 193519952724000) (lf 193519952724000))) (node (node (lf 95118293082253) (lf 100064618266635) (lf 95118293082253) (lf 95118293082253)) (node (lf 94569074278532) (lf 1053962166686400552) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 125352782266468) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 8781505945485701529622) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 15301640199) (lf 12013707411) (lf 12013707411)) (node (lf 3020201997) (lf 125356540198966) (lf 3020201997) (lf 3020201997)) (node (lf 909391) (lf 1044931879700398088) (lf 909391) (lf 909391)) (node (lf 8523800631) (lf 7969930276531855818784) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421454856) (lf 9060728952) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015777091751) (lf 15436021862) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 7969741114352389636108) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293467) (lf 7305766433879904206896) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 10805829787) (lf 954848890963263516) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128323) (lf 8634040108973627719756) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442819) (lf 8781505944386189901844) (lf 15772442819) (lf 15772442819))) (node (node (lf 647199) (lf 10470088732) (lf 647199) (lf 647199)) (node (lf 88859811120685952352403462) (lf 126455380754476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249747592) (lf 5534689829625983565832) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 6125039693076896153626) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 1032199) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 12483280954) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 972852292208853000) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 116558433779736) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 8043699250522946633782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 936849886958714892) (lf 5973385289) (lf 5973385289)) (node (lf 3162411) (lf 127556101013566) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10805829785) (lf 1053936877918584872) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 8634112170965712289876) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 7674539171474529533974) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695919) (lf 8456044555) (lf 1695919) (lf 1695919)) (node (lf 1333091880732508168) (lf 8043681230626878980140) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129206509461699) (lf 7305586267904576503816) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361574202983892762670) (lf 1044925284241145888) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47830836387863) (lf 100064618807350) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 128656551526476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 6124985642184786214924) (lf 14430150867) (lf 14430150867)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 7822320290746845429784) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 918836587021303866) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311374647448) (lf 1071984264059142156) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162431) (lf 1071971072872398928) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 936853181466968126) (lf 155653)) (node (lf 120407194837147) (lf 7896125281440327368728) (lf 120407194837147) (lf 120407194837147)) (node (lf 173726729863196) (lf 8043744288718243676218) (lf 173726729863196) (lf 173726729863196)) (node (lf 6107586635) (lf 7674521155976508391444) (lf 6107586635) (lf 6107586635))) (node (node (lf 84122371432581) (lf 3309935) (lf 84122371432581) (lf 84122371432581)) (node (lf 725166411895472272) (lf 13690830888) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 116556286525524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 720658408315027478) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 918828887084204043) (lf 3288473613) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 8486421102795223040044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478226456714) (lf 828747002958528520) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1076488969238724782) (lf 6494019613846566944800) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546404981246148614) (lf 1026922976333217799) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 666609715228344332) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 891803990382641190) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3162443) (lf 7969930297422576746566) (lf 1597573)) (node (lf 15944730714125) (lf 10469310492) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 918844283200045128) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040415) (lf 8781370836397368541204) (lf 1040415) (lf 1040415))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 15235113123) (lf 1053944574500093992) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 117656200806486) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 7969786155846221561878) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027071633) (lf 13690830859) (lf 14027071633) (lf 14027071633)) (node (lf 8633913991695749628042) (lf 1053936878858616876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13960323212) (lf 747672309497905160) (lf 13960323212) (lf 13960323212)) (node (lf 1859795) (lf 7305766425083811184672) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 125353386295396) (lf 18143619768341) (lf 18143619768341)) (node (lf 837769598262853778) (lf 128657491050586) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 6493974566855176880140) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 8781541985277836836906) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 6644342851) (lf 1035937873914544200) (lf 6644342851) (lf 6644342851)) (node (lf 6778806307) (lf 7674638249566820237332) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552835717) (lf 10200743943) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368103) (lf 128650377510952) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 128651317149802) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545428901930) (lf 7674737329858134196246) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013756563) (lf 15704580202) (lf 12013756563) (lf 12013756563)) (node (lf 97318390243469) (lf 12214845494) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 972878683709308936) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 1071984265401319456) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507029) (lf 10200875032) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841255) (lf 983152) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068054) (lf 8781415867995595816972) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277089) (lf 936845484885573680) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 12819095703) (lf 85769960947740) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181701) (lf 1026932873280389196) (lf 42336097181701) (lf 42336097181701)) (node (lf 195719848542244) (lf 7674737328758622568468) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1302673) (lf 327691) (lf 1302673) (lf 1302673)) (node (lf 1035923583015338118) (lf 6863008545114027376684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 6493920521460625080328) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 828753601236353050) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235077) (lf 900819990092513334) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 7674755336560062316552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260675) (lf 1044949473765752868) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007049) (lf 128653061865496) (lf 119309428007049) (lf 119309428007049)) (node (lf 3959775259) (lf 8486466144289054965814) (lf 3959775259) (lf 3959775259)) (node (lf 8120901705) (lf 1044939576550342668) (lf 8120901705) (lf 8120901705)) (node (lf 3391789) (lf 118759604551748) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 7969930293024530235454) (lf 548871)) (node (lf 102815008776339) (lf 8486457120597125791768) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216672815) (lf 1026922977138868282) (lf 69823216672815) (lf 69823216672815)) (node (lf 14698561738) (lf 6493947549655459119124) (lf 14698561738) (lf 14698561738))) (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2886000675) (lf 15301640232) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 8486484176279750525014) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288199) (lf 1044923084546768918) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957257) (lf 94566456066055) (lf 5435957257) (lf 5435957257)) (node (lf 129204361732267) (lf 954857686519414828) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 6493974564656153624584) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 7010555469509138186272) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118207768879251) (lf 918844284475113544) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702701) (lf 14227996756) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 7969660049559096819724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162383) (lf 1044949473899970598) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3342667) (lf 8781623065464292442182) (lf 1597575)) (node (lf 2214830101) (lf 7527046286976412385308) (lf 2214830101) (lf 2214830101)) (node (lf 1564857) (lf 8634031099575349706824) (lf 1564857) (lf 1564857)) (node (lf 8523571231) (lf 6494001592850987663380) (lf 8523571231) (lf 8523571231))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741763391493) (lf 981896874993221672) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166964805) (lf 1053962168028708954) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608659657) (lf 972878684648833046) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 14227767307) (lf 1543675923) (lf 1543675923)) (node (lf 26941055131661) (lf 94566456688684) (lf 26941055131661) (lf 26941055131661)) (node (lf 663631) (lf 1044926382142177288) (lf 663631) (lf 663631)) (node (lf 2023543) (lf 972865486348386336) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 126453166309478) (lf 48930482233367) (lf 48930482233367)) (node (lf 65424633159703) (lf 126459138850916) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151175) (lf 7674566187574735667212) (lf 5839151175) (lf 5839151175)) (node (lf 3424537) (lf 101166881472560) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 4630683653) (lf 4630683653)) (node (lf 270367) (lf 10469965852) (lf 270367) (lf 270367)) (node (lf 13624729795) (lf 109959619412040) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 101165002424340) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 837753102634795032) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540153895) (lf 102266124582956) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125705) (lf 5903588682303826657288) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 8781559988681230073878) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46730922074131) (lf 1106032) (lf 46730922074131) (lf 46730922074131)) (node (lf 95119165653132) (lf 117660227125306) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965263) (lf 7305766411889671651336) (lf 7583965263) (lf 7583965263)) (node (lf 25233924214) (lf 828755800930730020) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094462601) (lf 7822194189957278826520) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322663) (lf 837769593765707830) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 7674638245168773726220) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 8781541988576371720240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 2214846489) (lf 837764092583575592) (lf 2214846489) (lf 2214846489)) (node (lf 55530505150469) (lf 112158642733132) (lf 55530505150469) (lf 55530505150469)) (node (lf 127558718603428) (lf 7969903248337021779988) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1433739) (lf 116553870016519) (lf 1433739) (lf 1433739)) (node (lf 26940786663461) (lf 819749697698054188) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 7674512142180183867400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 891813891624452122) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848893111279762) (lf 963870384875814966) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040468655) (lf 13422755912) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1044953869933281288) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 828759099599880230) (lf 3482023) (lf 3482023))) (node (node (lf 7969822186296669536392) (lf 7527091320773662916632) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 8634103147273783115830) (lf 105015911276715) (lf 105015911276715)) (node (lf 103972048106303450790821912) (lf 7674737324360576057356) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3309873) (lf 972886383511928902) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 972886377069330500) (lf 286739)) (node (lf 6862900449933387776138) (lf 8043744270026546003992) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732696719070564040734) (lf 1035930177333149754) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 120410617757850) (lf 6125039689778361270292) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 11208532131) (lf 983080) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1026938370301657174) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 6494019608349008805910) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 12214951990) (lf 9731940489) (lf 9731940489)) (node (lf 102816082649251) (lf 963864886311043116) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 7674566185375712411656) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974947) (lf 8781442900588476366880) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 116557293273172) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 7969669056758351577100) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293455) (lf 7010555475006696325162) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3490125) (lf 8781587038866296668234) (lf 1335443)) (node (lf 88521223397517) (lf 774704905868115996) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416589985) (lf 8043744296414825070664) (lf 12416589985) (lf 12416589985)) (node (lf 729121) (lf 1044926382947483668) (lf 729121) (lf 729121))) (node (node (lf 86321394720901) (lf 83571943604235) (lf 86321394720901) (lf 86321394720901)) (node (lf 10773348923200854310916) (lf 1053959967663112232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 1035953266137808996) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 7674701301061115166742) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 82814444134824463330082835) (lf 14630838362) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 116560447045686) (lf 3288703013) (lf 3288703013)) (node (lf 7449731147) (lf 7305703361494888349704) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7674737335355692335136) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 128652189565034) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091763) (lf 15301853284) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 1044925282898968588) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195163) (lf 972878686393663536) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 4228112407) (lf 8633895967397272535068) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 954875279242330188) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7674701299961603538964) (lf 15772475619) (lf 15772475619))) (node (node (lf 647185) (lf 1035911486239457304) (lf 647185) (lf 647185)) (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 7453115184498247565320) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857655943338) (lf 1044953870872805398) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46731190509573) (lf 1106040) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (node (lf 5436448785) (lf 891787497708224520) (lf 5436448785) (lf 5436448785)) (node (lf 8523735103) (lf 7969786163542802956324) (lf 8523735103) (lf 8523735103))) (node (node (lf 101715631349909) (lf 102264782405656) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 900819988549009462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 101164465553420) (lf 5973401673) (lf 5973401673)) (node (lf 3309863) (lf 8781623053369664536624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3359083) (lf 22541666230281) (lf 22541666230281)) (node (lf 10625473221738958618640) (lf 963864884028997672) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681079912863791333380) (lf 963886876946251860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8781623037976501747732) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 128652189450280) (lf 1695879) (lf 1695879)) (node (lf 1333091880732508196) (lf 8633913990591875072044) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206375243971) (lf 6493929528659879837704) (lf 129206375243971) (lf 129206375243971)) (node (lf 110620845065368920025317422) (lf 6125057710773940551712) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 1035927979182309430) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 119860458373196) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 5682263784414951669772) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 101166210383910) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 819738702581776408) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 1035927978309894198) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311307448473) (lf 1044949472155140108) (lf 119311307448473) (lf 119311307448473)) (node (lf 3391803) (lf 127556906319946) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 127557308121156) (lf 1106053)) (node (lf 8043618172539877081226) (lf 981868290106933272) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 7822338331533634011208) (lf 12819325087) (lf 12819325087)) (node (lf 745503) (lf 7305631310497920057364) (lf 745503) (lf 745503))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 11476983971) (lf 900822184887795752) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1035945570495938646) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 828759098526138390) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715081) (lf 13422878792) (lf 10805715081) (lf 10805715081)) (node (lf 6862972516324592599178) (lf 8634112148975479734316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13960323274) (lf 7969732104954111623176) (lf 13960323274) (lf 13960323274)) (node (lf 1666396739890462770) (lf 936849888300892192) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026202252887867526) (lf 1035947770391609434) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 14362280022) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708308) (lf 693631312992616460) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195157) (lf 101166478819370) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3293521) (lf 1071984268622544976) (lf 1089541)) (node (lf 87971467575444) (lf 112160655638556) (lf 87971467575444) (lf 87971467575444)) (node (lf 104465954111648) (lf 981894678385999944) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859683) (lf 828759098391920660) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 112159246352395) (lf 112710479126669) (lf 112710479126669)) (node (lf 125355869642914) (lf 119854284357672) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 1053968764695822438) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 891795194289618966) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 11068262641749675245580) (lf 126456051843126) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 855785093397463048) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 1044949473497317408) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421438472) (lf 9329164408) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091735) (lf 15436071014) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1044926382410612748) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326235) (lf 7674701315354766327856) (lf 3326235) (lf 3326235)))) (node (node (node (lf 738671712145571973) (lf 3440993) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805829783) (lf 8412679153700431380508) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 963882478497087564) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 891794094777991188) (lf 15772442787) (lf 15772442787))) (node (node (lf 647215) (lf 10469212171) (lf 647215) (lf 647215)) (node (lf 100617059360931) (lf 128654404042796) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044953874296258696) (lf 5682263782215928414216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856929895) (lf 6493974574551758274586) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108257235091) (lf 1106046) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 112163608428616) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 127552476184584) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 127555698196516) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 117657945423896) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 7896161326730020814902) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 972878683977744396) (lf 8120901717) (lf 8120901717)) (node (lf 3195179) (lf 1071961177267748926) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3162479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88521223381137) (lf 94565516541992) (lf 88521223381137) (lf 88521223381137)) (node (lf 47834058006599) (lf 1035944470044786772) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400238163494748198) (lf 7969687076654419230742) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7600842271574581133446) (lf 11543085063) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1333091880732491784) (lf 900814490990870572) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314800843) (lf 7674521149379438624776) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 6494001599448057430048) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47832447000599) (lf 100064887242806) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 13691125836) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 6272559594774731063308) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 7896107267041817853976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855786745484361882) (lf 7896161328929044070458) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 977398781112287384) (lf 5903633724897170210836) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211583) (lf 127557845844056) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 972881979022803006) (lf 286725)) (node (lf 102814874558611) (lf 918817894384107544) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 8412679170193105797178) (lf 1564735) (lf 1564735)) (node (lf 6107521051) (lf 7969669061156398088212) (lf 6107521051) (lf 6107521051))) (node (node (lf 110511187370117) (lf 3342703) (lf 110511187370117) (lf 110511187370117)) (node (lf 1335331) (lf 14227767336) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 116556689178708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726957799) (lf 7305631311597431685142) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 5435957261) (lf 5435957261)) (node (lf 90068884478223274941366282) (lf 918828890439909420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 7674539163777948139528) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407344681134) (lf 7305676353091263610912) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 84023517546408279848181766) (lf 1035930177937129530) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 91882494582086001678942224) (lf 125358553464916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 7305577262904345001996) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 936839987327434790) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3195211) (lf 1044949476047454278) (lf 1138823)) (node (lf 1946378261) (lf 819740897712603164) (lf 1946378261) (lf 1946378261)) (node (lf 860289795624386718) (lf 918844283602698312) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6107619407) (lf 6125057704176870785044) (lf 6107619407) (lf 6107619407))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 8338730055520019054755) (lf 102262098051112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 117656200872022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 8781442895090918227990) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027202705) (lf 13691347020) (lf 14027202705) (lf 14027202705)) (node (lf 1417261) (lf 1053936879261270060) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7305658325498614562824) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1044939577892519968) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 1053968765970890854) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 14630649946) (lf 1499191) (lf 1499191)) (node (lf 5973401671) (lf 828750301761896460) (lf 5973401671) (lf 5973401671)) (node (lf 3277079) (lf 7674755355251759988778) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1053952271484534856) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 7969786154746709934100) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 10201653272) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239321546787) (lf 128651317035048) (lf 30239321546787) (lf 30239321546787)) (node (lf 128107132035271) (lf 8456700016) (lf 128107132035271) (lf 128107132035271)) (node (lf 1630361895557480490) (lf 7969885235038023893014) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161240211) (lf 15704342539) (lf 14161240211) (lf 14161240211)) (node (lf 792728653582860428) (lf 109963645616186) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 127555697967112) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 828753601907441700) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929289) (lf 837753097467265048) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841239) (lf 1032304) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 828759097855049740) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293473) (lf 972874282441408560) (lf 3293473) (lf 3293473)))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 855771900802187414) (lf 85770363600924) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55531042054213) (lf 1026932873683042380) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848296484) (lf 7969885233938512265236) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433745) (lf 1138728) (lf 1433745) (lf 1433745)) (node (lf 1035927981061849222) (lf 7527091331768779194412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 828743704423596040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897103) (lf 828759098794573850) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117108525670533) (lf 900819985864507403) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 7969930263337716285448) (lf 114912791199888) (lf 114912791199888)) (node (lf 3285391) (lf 1044953871812329508) (lf 3285391) (lf 3285391))) (node (node (lf 6789122479188201341064) (lf 10201464856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576115755) (lf 963870383869182006) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 972854491232108556) (lf 5973286937) (lf 5973286937)) (node (lf 3178801) (lf 15570763844) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 1044953873557159998) (lf 155659)) (node (lf 120407194820755) (lf 954846691403137048) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672799) (lf 1026922978078392378) (lf 69823216672799) (lf 69823216672799)) (node (lf 14698561690) (lf 693635711039127572) (lf 14698561690) (lf 14698561690))) (node (node (lf 900799099506311300) (lf 3457393) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3422871587) (lf 15435874344) (lf 3422871587) (lf 3422871587)) (node (lf 118210990497987) (lf 981902374027870294) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805324288167) (lf 1044925283570057238) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 94566456066059) (lf 3288604689) (lf 3288604689)) (node (lf 102815948431523) (lf 954857687056285740) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 828750301493461000) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713616) (lf 7305703374689027883040) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 100615985504407) (lf 963880280480464968) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686289) (lf 14228062292) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1044916486805815308) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 1044953871946547238) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3391821) (lf 1071984267951456326) (lf 1204363)) (node (lf 2214830093) (lf 7822194192156302082076) (lf 2214830093) (lf 2214830093)) (node (lf 12819243169) (lf 954873079682203720) (lf 12819243169) (lf 12819243169)) (node (lf 8523538511) (lf 828753600833699860) (lf 8523538511) (lf 8523538511))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528357437477) (lf 1053954470104891432) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 119855224062042) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 127555698081814) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812111379) (lf 14228217940) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 102266795671606) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 828755799051681800) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 127554086797344) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346057) (lf 126452897923174) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578662) (lf 128658162139236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986667591) (lf 7969714092754625363980) (lf 7986667591) (lf 7986667591)) (node (lf 3490073) (lf 891813893100847152) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 2080595991) (lf 10470015004) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 109959619477576) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 936849887495585812) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046286980775231620) (lf 900803497418096664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56628540137507) (lf 109962706092076) (lf 56628540137507) (lf 56628540137507)) (node (lf 128106595147913) (lf 828739306377019400) (lf 128106595147913) (lf 128106595147913)) (node (lf 129207851638955) (lf 7969930271034297679894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46731190509587) (lf 917515) (lf 46731190509587) (lf 46731190509587)) (node (lf 96768634421388) (lf 119859250413626) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436448841) (lf 7674701293364533772296) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161176) (lf 7969759141945038684196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280507017) (lf 774702706844860440) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322647) (lf 7822320307239519846454) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 7969786150348663422988) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 7969903263730184568880) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 2214830105) (lf 900814488306286632) (lf 2214830105) (lf 2214830105)) (node (lf 55531042021381) (lf 8486466160781729382484) (lf 55531042021381) (lf 55531042021381)) (node (lf 127558718603428) (lf 7969930269934786052116) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1695883) (lf 117656804573224) (lf 1695883) (lf 1695883)) (node (lf 22542605918217) (lf 819749698637578284) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 7969660047360073564168) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 127555698114586) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954846693886673028) (lf 981884780365135879) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11745452199) (lf 13422805064) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 8781623031379431981064) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576584) (lf 8043600154838469885976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276699) (lf 1026920778115612726) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764553) (lf 7969885229540465754124) (lf 119311441764553) (lf 119311441764553)) (node (lf 3359031) (lf 127556637884486) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 127556636950596) (lf 548883)) (node (lf 8043492070650799079562) (lf 963853890657894424) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 1053944574903140410) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 745559) (lf 6493974571253223391252) (lf 745559) (lf 745559))) (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 11476967587) (lf 1032232) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1026938370838528086) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 7674611229068567592982) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (node (lf 129204361715875) (lf 963864886713696300) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495239061920104460) (lf 7969714090555602108424) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 855785095008075808) (lf 811091) (lf 811091))) (node (node (lf 118209782210711) (lf 117656804851798) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 126458199326806) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522401300) (lf 1044917586317459468) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326223) (lf 7305703380186586021930) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1044953874362466378) (lf 1597587)) (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515697) (lf 963880279473832008) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 8781397857995132813332) (lf 663585) (lf 663585))) (node (node (lf 95117487743109) (lf 9060024331) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565667) (lf 117656200593448) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 1035953267077333092) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638249672) (lf 7969849206241004863510) (lf 15638249672) (lf 15638249672))) (node (node (lf 10134659219) (lf 14630469643) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 647239) (lf 7674638242969750470664) (lf 647239) (lf 647239)) (node (lf 8523800679) (lf 7969885240535582031904) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 9329115248) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957927) (lf 128658296356966) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 828753600296828940) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244315) (lf 127555698294832) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 253975) (lf 8486421093999130017820) (lf 253975) (lf 253975)) (node (lf 1017928978064261315) (lf 8043744298613848326220) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504007363) (lf 7969849205141493235732) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 83571944390680) (lf 385035) (lf 385035)) (node (lf 88859811120682653817520134) (lf 119858310889516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 7674476113383164837896) (lf 128107668906121) (lf 128107668906121)) (node (lf 129207784521898) (lf 8781623039076013375510) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10182728842672787832836) (lf 983051) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228259887) (lf 12483166266) (lf 4228259887) (lf 4228259887)) (node (lf 7583965257) (lf 909801896486141960) (lf 7583965257) (lf 7583965257)) (node (lf 1720444884563640382) (lf 1044931881579446308) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307817394325) (lf 109961363914776) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076626847213796245654) (lf 900819989085880374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 891813890684928012) (lf 8120901719) (lf 8120901719)) (node (lf 3326247) (lf 1071984266475061296) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3391851) (lf 40134926016521) (lf 40134926016521)) (node (lf 88521357631641) (lf 981879282806915112) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681115941660810297348) (lf 1026937271326900308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 1071984264596013076) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 9329049640) (lf 1433759) (lf 1433759)) (node (lf 10920688686960707141640) (lf 837764096207568940) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 129207314784459) (lf 828744803935240200) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361578709332567638062) (lf 6493992592248802672672) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 30238247673875) (lf 1053942377691824182) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 125358016593996) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 5903624713299868942348) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 8486340027006813945880) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454618) (lf 100064014762038) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311374647496) (lf 8781587004781436207116) (lf 119311374647496) (lf 119311374647496)) (node (lf 3178813) (lf 972891881070067792) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1071971067906097220) (lf 1138821)) (node (lf 1286173) (lf 1026904286380720152) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 8043699260418551283784) (lf 12819292335) (lf 12819292335)) (node (lf 1040471) (lf 7674566191972782178324) (lf 1040471) (lf 1040471))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 12013854883) (lf 918836583665713192) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 1053959968065929302) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 7010555464011580047382) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456905) (lf 13422362635) (lf 11879456905) (lf 11879456905)) (node (lf 8633859947400709554314) (lf 1035922479812231212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968260748) (lf 1044925282630533128) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 972878685319921696) (lf 2023651) (lf 2023651))) (node (node (lf 7896026205551489900678) (lf 119855828156506) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 14362329174) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708308) (lf 7305604284502109274124) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227925) (lf 891813892698193962) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3342673) (lf 1071984269159415896) (lf 872488965)) (node (lf 87971467575436) (lf 116558702215196) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 1026930674257133640) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7010555462912068419604) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 126452897726475) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026915284114751620) (lf 1053968763756265512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039095364) (lf 126451891175526) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 58830516477995) (lf 936831191234412566) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292645) (lf 128655075131446) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 101164197117960) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 8781587015776552484896) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929301) (lf 85772107743256) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107859607) (lf 15704391786) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 6494019602851450667020) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178785) (lf 7969849220534656024624) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 12819112095) (lf 963856090620674076) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 963882478899740748) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 936830091722784788) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555399) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127005875298467) (lf 11543642156) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044953874766045320) (lf 5903624711100845686792) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 69826572574827) (lf 720660607338283034) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525670547) (lf 1032203) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 116561655005256) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 7674737322161552801800) (lf 114912724066449) (lf 114912724066449)) (node (lf 3219847) (lf 1044939578160955428) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349897) (lf 119856968712216) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416630936) (lf 8486457137089800208438) (lf 12416630936) (lf 12416630936)) (node (lf 5973385241) (lf 127555697999884) (lf 5973385241) (lf 5973385241)) (node (lf 3244331) (lf 108863999754308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10805813401) (lf 12214255656) (lf 10805813401) (lf 10805813401)) (node (lf 56630151028807) (lf 1035944470984310868) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012120989734) (lf 1044919786011836438) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1187857) (lf 11543830572) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 900814491527741484) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 7969669054559328321544) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 828753601639006240) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650327059) (lf 100064618856502) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695688745) (lf 13691191372) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916739) (lf 6493920523659648335884) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 127555698212902) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 900803495874592792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483373) (lf 8486457139288823463994) (lf 483373) (lf 483373)) (node (lf 119311374549144) (lf 6493929535256949604372) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244351) (lf 1071975470918910040) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p41694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204c3ba51918f6a20528c7d0970d55463603684c70d2212928c5c89710dd1e3e06f88270f1d4626223916ea203440406f50d586b643528c3c1272205461640a88279156209a881c0a306ce03f2282c0a50a091e3603080df0f1a22a43ba807f000e435a562c7550c61205e06f910303051e4606f878d0f2222a444c8775102e01f400484828a1302942844ac195822b143768ac8a30701b41b480fca303094404c91808fab0eac3ea518182620eac892517f807e02ba8bec7790fbd45ee03084b3090945de8bb80dea2f320dc2ad51778f221de403f47978f2e037a8bac755082d45ce03081ab030545c609b8170a2df1af4276476380c21d8a8a2c1ab228945b63c680dea1af435c16a5165a2ca037a44bc8ad112e1c728b5c297069d45a603082ef008601ea887c1ab02120bc41aa87d4a1c309148b347d580c2443c42b87d505a6005400390e0a21f01843be87a9221d440688082d8a2cf1d5420a51658f26200644188008ebf006c06f875f0eb91f8e42b87e2a1d3028c874480d913220328b1c2c122c30a5c1a5481d900a20723e6c7cd01bd457e02c834322bb0a5c15d515b8f1e037a3b3c3e901be1d9c0fc5159a25209d28abc29521e9455602d912ea2a7018408080ab00fa45463bc8784860b0fa4182488f80da223a8a7c5710b25453604d8304a29744ec8a4c2f5228f1f6445147f5915a1fd28a2c0610212092413a81810f4a1f0a8a1c83f100a1e2a3c4c7e310ae1e2288ec09f02320d1488e514193ca2e2c0a88a48a27f0da417147d991221f62885c0e501e2442a89ec5710bc622ba3b7c76f108d223e1b4888ea2771cbc3a65139868a090a427c8ad109d44de36d86a2913f228444f47958f2a037a420c8ad108144d61318426a26704740e3808aa263150407e476b822a1daa897c295057544b60358265077a0662379c0650f261f4c06f86f305b51f7618380df0ebe1f723edc8a90fb5426e02a909aa2570a3433b82da8fa322643e851298f861de644c8778a24301941789120a24f06ac13a512580c6037c8818188a24703e4213508b80a6422a890c04100f51e0e4558782a1a343441c3511fa09a218a88ec0590191446e3e7911391561f72880d1010fa143f603291128f9b1e3445487808ed7027c02880c88ed3207406f876b0f2d1d6e3e687d50eb61da43ba881b21f944663c880de8ec7037c3c687910eb61d8c3ba881721fb43f403f51179132205a88ac7d510ae206a889c28d05a9444622385b10915443e03d80050301443602a906e87130e2406f47e981560e143c188ab0fd1442e029808aa2130294883c53d01f9441688180dea1ff43fc06f47a591321e92881c7a5220322643c850ff8f26421c0c043898f2a0e243f6c7690fd943f600484848f4322a43d042ad855a0ac456c50fb8346022a87cc063008604240d590f780f6433e06f90cf0ee943d61ba806d07760b8a3dcc8830f71437686e87cca1e7093c0c050f186ea0f5a877c6ad058143b645487cca1d701a404547b591561ed2874c2970649204e4548812a1cf037c3b3c7b50ebf22ac3c7400d83f61ed43dc875f0ece1e3c41580df001a139a872c10f04ea037c86787be8433028410c50e3826e06623d3c7a711061f4a870c18100f6437e3d090dd91521dd286dc27502ae1f043cec8ab0f390b0e05182c2a1b31da43ea4877915a21da86bc7d501be1da43ca42c386e20c8215ec2bd00460b0a10ec0a10439435614682d2843b04fc10e50d3870a434606f87e7219f22a43c650cd81ca039c21350cb80da0dd4447c29505c5024603480908edb1db444747738e5e1dcc3ab50c9804a00e415d50c7823e0e42862c5490a39430e050821ca09f1cbc82747f38e8e0f740c9839d07a91dc63b887f2a1830a7c150872a915f1654423874f0edf1dbc45247738ee622ba85fc19307ad42f605e85248ee71dcc44d874ea1771cbc3a750b9853600ea85bc29700b20afa3f7c8b10fdd42d62bd85f12167058c2ce50b18ae21652857c17d0761210e45088428f5f1dbc3d750ad806a00dc32f50ab854a0dcc18f50a9850202f411f50a786e20c72852c36f063d428e27b851c8ad7227c450885c8ac31584074856a8ba317442b78592a1430a6414b83faa13f0fdc1fd80a3052e0dc418f509d80d2047c045509b80d2135c0485099827605a2834c44d20d1425e0528543089a142284ac13702d1424e0b48035058142461ab838908261f9c3fdc8a90ff5423e07480f90509423603784a10e86127a845c069023a074c04650899032421e44187a6a10b1284841c6830d1a1caa840c0ef01ea00ea14dc29905361caa2e1c7430b8601bc2a184a0a0ff01bc2a1849ea0fb078c300507b80d204940f084d3011941e609e858ca0ef1c7c39285c4a0eb047412e81c7050941ce08e806903be022a838c1d70c0141be03484d5011d41b6034811f011d41ae1b68708a0d302942a185008b93172439085c2a0c714fc831506780d214fc26484a0a0cb14fc264849ea0c713242b450618e6a17a43a7505f853a0c7282ec74d0cca416e44e8865915a219282cc7290e42098413183d4a0af139430450558d3a410a829c13d028e08f2828c72f0d561b6c827c74d0eae226c826c8b1115d412e0a3821698e3175c2ee8c70a09317943a850478e6a1d3a822c57f0b0200ea821c29d06de0baa820c2cd05e9) (ReplayFast.packedGroup 6 0x2182927c09f022e03f2926c0210575492e85480fd013e08fa8c5d18b0cf51f0613a87c10155105e1f48416a493016c1604e7984a6096412b8e78a48f1e0c40a5245890a464c03f4dc986b20d946e4524380c616c44549089031149060238063020648f444a923f8f421e0291ec22b015548ee1ab8410a4731954368523786ae48d63ca8803082148ce0828511009602ba918c1050a22012c888522f808a12bc242922da32601f2915c051019546ce09f91b2a453160c306522784c204fc10a52258b6a1832911c24b22b1488612a83ab0301487e09c825b046608528cec35b051a467290ec1070096144c057521b842a08640a3860ca433015426b808ea42f134c04951b78cba46da349c6930d321caa90ac4a709b5484e228844f0e55484640e84828ecf026c1ae8766a41f437416a520d8a7e1282905c4cd01194826035826501f9481e01f84b90a26481603e9203a2a202b2900c05b026e070c0b451d1823e47428ffc1cd225a008487551fd8c9e19aa8e8c05323a147ee1b68390a3f3135c0f551a580d646928fbc35f223147d61cd83faa3e7107407e51f18e121c1c8f7c6550dad47b62f791eb8af6166a8f4c44109054706132806b2381479e0cd8037093d1f063c187c0879f0f3c1e3872aa3cb193c36b51e38a2602b2837c12120dd478629f849ea3bf1a24253401b8306421c00d51dd8a7e158a8edc1170ad1476643087970eea207403f80090905475e2d88188a2f321848bc51d586f21c228e9c59102b1428685082baa3a3076487546f790161bda8e7c5a50cea129a8e6c3e103f1472e02a90eaa393110424251c78a7e129a8d4c265234f04dc0cc51a18f0e1f1413a519d81561e24183519780f6437c87941d3823a074c8c4c05321d51fa60828049066e1fa28c0c1250ac545fe1ec819aa2f715c42308592a2e716e48b7c4cb094945b60d590f287b31d1c1e943d187a21c8c1ec5153a22a1212895c7e110021042006c09d00191fa604b87e8a223025c8ce50d780ca435a880c06522011bce1b186f2a10b01bc842510f8226465a3adc0670eb543e612490f88b87170c2e2430581360c12849c09d22dd2b1604e9188916314ec56248ad86c24602455c067225522a629991109143025c8a9489980b6424a44ac2492351224603791a0910f09248b948858492443a441c52b22f521f604b917e90f7016c15d407f80c201fa03dc06100f50206030808080fb018403e408380c2020a0fcc09903f10b4e03282d2815f025c05740b3812e02ca183c09b060d07ee04c81fa83ff02640ff448780ce121a242c067090902ae04b80aa89d30274274448380ce120a245c06709151226033848883fb02640fe42d780ca0b5a16dc06505b50b5603282d485b3019416c418980c606220c1c063030506160318184830f018c0c3418180c60602273c09d09cd13ae04e84ea815b025c05640b1812e02c243ac5530a290c2604d830889db0274276408b80d6022a439c1c9234d21c645088708fe322843f847ad91421eb2433c8a110cd04d64568134905f22b441747e5915a1f923b0c8990ec11f2e44c87ca8f3f22643cf4861915245b23acc8a90eb12096454887c900f22a441247b1900e1ec242fc86110bd211e4308846906b218441a482390c2208a436c89110f521a644888729067224441948219122208242cc89110d11c76458871c90af22c443a4855916221b2402c805110d2136402885890972014426483f900a20fa408c8051021202e42b88848ff3220c42a47f79106212a3e2c8830f891d76455875c8f9322ac405479991561f2238ec8950e3910163fb84048ecb1fe420241358f3204d200dc76500351d863b0801a8ebb1d7400d47598eb2006a8acc10900c245628e2c3e904a20d7420850d580ca4352879c13100c643ca8dcc2472371470e08a805121d5463629f918ca27f01b489f513380d244ca855c0a32155429605190a4a14f028c853509980b64262832c06f20c9418e09090628a03029428040cf813e033a066c09f01994156036905485c701b41714503814a140a283c0a50a0d0bae03682ea85cf01b417342e580da0b92174c06d05d10c960518324863b028c18e431f81460c7a190c0a30641417e051905e8647028c19144a180de12820ccc06b0331067e035819e834301ac0d0408d80d20232049c0690125032e04f80ca8193027c064419d80d606720cdc06b0335023e034808ea097028482542178142085a10ac0a10429086e050821a894701bc25144a580de129224fc06f093d41fe226907ea0db0154836510d82424432821c06d208547061bc9130a37f01ac0289132a37b01ac12e81c9033146ee3288456a2b3456403d50e384ba01ac0df90e2a3730264097822103f146de32d803aa36b16e42cd5121821644828d9c06b04ba071c0cc519986ae043c1c2516580d609740e39198a1f7014408a806921f5189e314862722ca105a253c06f094d46c63d287fea35f160c309480390ae200a416c8051059022e029808aa35b1e043d9c8a90f6546ae04b8105066e012405551a9825a06940c051a780da09741df8198a34b097407e51a3852a0afa3c9c06900aa023a06fc79301bd41ce02a9072a343049c29f80fca33f16c462b519d8f9a02ba8ccd1990331466e0e3806b03364666010913281170704045519789664656386855aa327)) (q (ReplayFast.packedGroup 6 0x3d40718568a783135c04953bf80460b8a9dec77b103212cc241800900f94eee36686cf0d4148ee125923aa7730d5486b475b8eb60b529dbc7250e520a9a9dac32527670e6c1fb52d984c216e40e7819aa35b041c12982250c0e478c8d692d8a76311042568482a75f0a249d6c36305a94eae2cd816ea753014408a808ca74f00940168033007241142cf53a58a52143427384732747203441453a1a10212829cfc54709414e76348931ca7371bf432a86a0a73303a4073870aa5b304bc11281fa8f770d6408291188f0f430417141f987d20cb43c381f9000a005496c47878f761ee43f18787060a001c05553978c0e07fa8bac25906ca45d296cc35325b14e56127813103114e4e08b823501914e4622a872aa71f008c0b4538d837e066a9c5c35b05b505ce11b8172a71309540c4538789de48a29c2c115011d4e0e02d8670a70308fc9bfc2430272430a9bec8db02a224aa9bdc06d05ca00c407e5379913a219433153778e621d2a9bac57b26e71d1c39551c789ba471c26f537180a602429b6c467241f190433151ef8b06183494a85caa083118c33149b38bb626b6233928e935313dc29149a78c9a4db24d0c83510d525e63a385c092ef13c429048638c82218c42b86c092eb1b7432386c092e7031c1a54915814a028c8f748f986fa1c4247bcfe91a9212bc7f848f39a423dd42578f7691e303b401882e312064d5c07780a5013e028c47886b123ca1c141a5834d06fa0aa4479897911ee26a44d982cd11eb3dac7bc86bd1f0123ce076803105c623cc4d6897d11f226d416686dd1f0123ce4ba874d11461f6448a89412082239a478c0ed00620b8c9ab88f112f223dc90789a891e3240c9ab80a5013e028c9b8897311e6479436b88f106960d3436a863d06fa0aa436d871110ce1992479c8f301de03b447a87050dba40024b9c97512064d5c07780ed014a028c4b98fa11fea1d3444e886512ee1c144d386bd200125de052809f0146479436b89a1069a18f4154866492e703b401882e312064d5c077920f12ee25cc382497781da00c4171920f12ee40024b9c977014a027c05191e512e60d2c1a6837d05521c44951886790ce22324bbc0a501461b6c36e86d512ed4dc6076803105c64d5c4d6897d11f2483e1668f7e9f57483c03f491b9d3a3db41d58faa9207240c48d536f9f42377c1968fb6a6db1ab4335536b855e199a9b4c5510e1d4d9e05280a10c21240e1ff8902a6cb41343ab5363813e00bc00f80a102de09029b0c6db0ead4d5e9ab935d12054d7e04f801f014600c4160834ca6bb10dc9adc09f01460d2a9acc09f014209029abc3ff12354d5639a874ca6a7102c82749758e6a1cc44ba5351855e4d3e3208664a69b177c858534b814a02849a450af8e8242ba9a4c57d0c254d1e13f83dea68b027c051834ca687007c01882baa68300fc03d46818d021caa99fc76d0e1d4cf600f803105814cee1d887710e994ce639a83b10e9e1dc63b888a6a66f211c4529046a66b15a42905333814a02848d75331807e01f48a8887ca65f027c050823ea65b027c050827f0475368611582211b414cae07680e107211da63b48482a6530dbc14e82e4a64f437c0c0532586d24c72991c2a3054a1caa990c3a10e560a941fd531f81360d4c3ca531d852a0b9298dc531088e122c8c284eca633049c2b3531780ca0a243ac53158a6a111c33b848aa62719dc24453118262205a987d29d0a114c3604e853310c14c2e1b0825922314c2602b930782320d04066530584c64c0e1f88214a6031cdc3ab52ff84be03f297ecfe509723fda97dc54709494be614b831ca5ef377c0238e52a5eb015404652f38c824172978d05b0e994bbe247803aa5c301ac97052ed8b0649e2975c50f0a1a3612974d25d0d854b9e38892e58eda228a916d22d09054b8e6c681af1ae54b8603785c8a5bf049408b8d8aa5bb181c27352d9865a4b6296dc05b02dd4b66055878922994b5e34e82eaa5ab1ee43c380aca5a7454405551d3809a474a968c0a306e203f2967c6d3212d4b361ba82e2a59704b40988d74a593051486152c78e1a1644586481780c6205a8bed17d22994b1619692c3851a4532960c11d03c2023295fc657257b1d1439552bb81d2039c38352b9871e02fc1a552b786a60a2c1948306a56b03ec07482e50046023a959c70d07154ac6130813f03414a562a19294a20b09248828186a55f0fc485352ad8d86101c17f83f4a55710641cd83f4a553031c12152a786d6109a952c2cd1ee54a8e31f8664a5432154431529f90ca199294ec5830c1d05ce09c821482db05cc010816ca5371b7c3ab52998afa166a94bc11b0acd4a5622684a090f3219c43c52938afa1672948c89d21754a3e42088650cc61c5c2c9528d8afa1682945c82f10b54a260c992878e8e172a942c74707a94a0e2bd859ca5031d1c0c983d4a4ff0c4c1fd46c58dbe1b1293ec64f0da149ee27b860ca4f3082c3075277913a1d3a93ac1670b4149ce3298651007549c62ee85950296090c292826924df152431d526d8afa1832935c09d01361b12934c89f208d499e18986d2a4cb0c4c1fa5263852e0c7a930c09d012e496a92fc09d0136496292ec89f10f1496e2a98516a4b319043635257872a102c1f552558ae2182289ac37107e244d2929c0651036445c86c911900220b52928c09d0a6a) (q (ReplayFast.packedGroup 6 0x22d42d588bb0bca265a45dd2830bb6264a45ac8b509524f0c0348d170c6e359a45ac44905224fd40ea812d1e0e01a46b3852b00da01a4695805f086a10ac69c8d5106aa044c1d5825521fe22d41ee88ba9e0f01a40ea81a51a2e10e42244f018e423be639483da889301a422493f51a860a44779c4ab1a7d116612b85b10305112614884af09664fda148c29108b201bc254844888b310e422c4d13866e02aa1d4c1e3075241f245ed0170972409a22cc06f1a263c6c22c84371e1d11660ea806f00d6344c743812d00da3c040a5829127de03c4014912106aa1dd43ed87a124423c9422c821f117a36ac6cf9305042a3c1c1f092c4917b07541488d1300de116410f814b27de01b478091210efa1fb41aa82f10216038c00e80c9064e0e1222cc06f00d63a1c096814b27de01b478091210eea1ddc3ce87830216010402f81591de63cd4794846108b202b4a0e8dab1e0e457c77c9317013a22f428d8f329de701bc2a484b92799344e9fa8ef31a260a440ea81b1095201bc036806b0c6e3e247628fc9025a44843ba87a1110e1754812812d036201043ba87770f421e7444381590b4a163c2fb4ef3a7ea0a440ea81b1021203c4071806f00da01ac014801d043e08ac11086371f123b146f68ef30492032410a832707c24b0c88e83411ec23e8c8b4828906b645f2961c02901e208541f0806b00de3b140368f891f92507c89082f10faa1dd480487db260a4b0c7d154218efa1fb41c24d13886e344aa0fc06f00520d541b0835b1f764c147cb4d13a7ea01bc31b8fea852301a40378d410872344c25493c3052150461159410a83b026c146875ca823040c05649938bca264aa07c047044a05628d6c79f0f6d35ae02691ac935719ac45fc7250b41075625480f501c615a40ea444b8c020ea69f685fe83ab112c037806903aa350469f84ab1a850756225806f00d2504468a81d5052318dc6af41d588960a440ea81dd095201bc03585ff0c0216642e58743283a504468a85a5281e173429b94010c6e01b4034805f1a5235ac33b88d5135622fc13983a8a83b03d407987089a2b01bc0348d119a2234542558d12a82301ac225829103aa0774254806f20fa17fc2cc9410a83712ac69454199a6612ac69b540180d601a467c8cfd895633f2148c06905213bc6972870e88974fd477884b908960754254806f1fd63994a009026a82f0eac442540183ba01bc0358029003a05bc2cc85ff0d6e4ff63a185ca9fbf0cdc0574ef1889607540378fdf1cba4fd403790130a5a04340ee84a90bfe1694778863727993bc6037806d1f0a01ac75e80f101c60a1421582331de14fe6326866a9f17228c3a8444b889612cc25784a900d64fe47c581ab27863afa7c5d3c308723caa225c4b3095203d4071806f27fa12a40ea84af0966112c0ee9400889712a425784b301ea038c2b48e5f095e12cc07a80e309520754a0b85b10ad24074468844b00de01ac3a185cb0b323e2aa0bc0f501c601ac2b48ebea823172c3a383dea81f01ac034824d04ae33caa05c28905a533ae372867891df01bc03587250e3e172a411c823097d233e39487230b950eb61d68d4109763f7a1d6c4b5095a34fa0eac069281e4fd4a058ceb075a23bc0ea8d670956356a0eac8ef25c212a403484b1119e0754a0848ef80de01a46af86331ac10eb6970806f00d650541d69417097a3b147e485a911dd505e037902509724052a0ac4af096a504e259901aa813042c178835510c2205c3ba800500f523be17888ee99d701bc67594091cce12f47325409896a12cc7374ceb80de01a4a048ceaa82318d468a540f895203d407184370ad2502e037940b281e12d42598ff6a81f3fb425e8feaa81b0a3486b50fd86b643f2a05c06f00d235046a284b11a854fce3e882d4a7bf0bb49dc53d99042130a6b2cd650a22335a9e6cf2909663caa7c5c1dd2799112e25486b688934f749f943ad80de01b47c593d91f110a469ef8cec851f0a44147871c875319dc1b19119222e122c00b844b089244941d683a90e961c7444d540999de12c467654079032445c8439119001e060a9e5d3cb1a59208e41188a4a80b1ae435b94038c9a19c2354c3610fa91a96354871f0d4950069e18e5ea7ff3aa40d58f18a7fb15a47f593fb895e3f8a9fcc4a927e612bc9fbcfe327eb12a49e153f380de4f0c7f54d9f9b3e3b841128daa9b3f08ac1108d9e8edf1d443b785d0a7e31e840c04ef1a00622b477853ef80de01ac74381a71c394fb62bd85a0a7d713dc368531187560d848824d03818e149266ec44709cd333612793109997332c66f8cc904463372665cccb199a08946814ccb8456088466553e9a7ba35029f3c019000e49129f2c04500fa11d43e48776a7c718fc33153df80de4f7c9f0c4b3097239729efc06f00d233a667584ab19d14f46035806927a105de0bc81770ebd4f7625984b91fbd4f6e92380aca45f110491753d980de01b403484b1097a349a4c7c2ed05de34e2467c8cf0bb2179c4c748cf919e175446853d780de01ac2bd85c6a7ab1f2423953d39a8a06b467b53d1a7a24f4c673806b00d2069467b53d380d64f440348d0ea7a34f440d581b11c014f4670c81a71d054f3e16d87a703114f36014801d02dd4f2e1768d3aa793082c11e537da6fa231a7a9c2f105de3d4a9e3c06f00da4f1632686a6a787) (ReplayFast.packedGroup 6 0x4172a96c20b0c1e1c94394909f0ce154ae3a283d6aa53160c4bc55278c161caaa92d0a5287d548e3a381930b8954863a184970b81547e398874ca723114c9c8551d8c8e1bb4360551b8a8a03f2a8cc39b08320fdaa8bc40315b9545602c80caaa270df41a5551188aa197aa87c4070fde0ebaa86c2b90075542e2c582130c1d54262f985c0aa0f1d0c350550587364afaa81c44d0a86140aa80c3f504c6085aa7fc0c50695237646e8401123153f6229814721021422a7dc53d0b3615fc2be8508a9f3340ca7bc53d0ad152fe07380e9297d53d63a186aaa9e741142cd54f182be00eaa77d4a10ee553b65df8bc1178652ec5db506193d641845a254eb8a1214f429254e982d21682a73c0370a11322e30f8c8aa9cb04e40b454e38aae18eaa70d4050ce5537e2cd85a10bea05a2a6ec0f90331536e090808ea9b300dc012816ea4e3031c2ee92710ea1535e9bb8bbca9ab00d486154d38abe03f2a68c1932875215e42b8888a99f0fcc39554cd84ee03f2a65c203047d532622a8508a4e32274452884110be49c2a63c401148553163a185c090d7211c43554c38a8a0dcca5f54c1854a0a5c33654bf864a00e428454b1a9622e12a16c731285a25d2a5ec7250e3e1702a5dc6e50ee552e61ea94b784c204fc10b54b5824a15a2a59c5450e0d52c630d8b90a95f2ea4a56c61b179152ae44e8750a95321dca53c88b0e1d32062ab870e98f731ec64054a5884a0f5263dc6e518f53c2e7d986371e15528e36f86ed188531f636f86ed18f9528636f86ed177130a62eb85e51851527e01d83a3293b161c395549ba51e2272a4cc11322f1525e97e8d44a92b054489e5493804a0b02a48c5dd0b2d523e1c7834ea91b1b7463f548b852e19c2a44d0bb0e961ccc5cf54879882311aa42c6df0ee5520e2af8524a9032f0ca3fc61f173151f615c8670a8f71b94980547984b603f2882c0632209247607a891ca8ef0ae41a7525da4ba4dda43cc8790cc9386672786371c3151d692e86c4a8e31344a385473853a0dbc1925471898a1a92a37cb570802292aa36c5db0bba173c61b4a098bae2822a35ca3f08022d2aa34ce210c6e39baa33c3730e0d516631994590c6a3caaa32c72f0e6a2d12a31cb5108022912a30c5dd0b9e2e72a2fd0bb208e2d12a2ec5db0bba2db2a2dcb5508022922a2cc5910c6a387aa2bc5dd0bbe27a2689ca3b08022d1a0fcc35703f11d9e128876699d7043c68947378e6e33aa9dec10d27794e9622193a48f77025c3dd52b382264aca985c0652615490e12b9242882f0d7420b510f8a5e443a45ec5491179503e097940e9fbf01247ef539784a64e5a989c5392625478e08391e2a8a7049c1c8523d808e48f2903c107240d0c161ae8304a12714d48494ac58a622b12458c259116122ae1af88aa9153019c45448a1807e2282a19c29f28654f7e29493dea6f307849bc5411808e50429c6c25d27194b6609f92d8a5af0ddc96b51ff823e47fa44ac063112921f6080887ca5871a14961538580a24e12855c6cb2155417e1b7905ea8935124a2980cca8ab072c84754538046009418f80fb0a05514633b875aa89f082c308544d8416183ca25c72907f5512607380e9063e00e4281544786e603f2a22c20b27ed510e18580fca8830a54171543f87360f4aa1ec835112550ee2f985c8a8730abc951543786d20ba2a1ac03500420b023c8c7910006004c9165433876e0b9aa18c29505cd50be28091e4a85b49743a7542b8e4e1a9aa14c71325ca1d42a13c72907ad509686f807ca25f015489754238882121aa0fc32923314f9e2a283730d9a1c123add3e70eb54e2e146938a9813016c0b84a5f94be1004604541d9fea400435e8fa0a837100c57047398e7a1ccc39c8cc0917b12cc45e54199882311436e8c4898831b9436f8c40a82b1d1432686a0a5a700fc96954018f4e061a915c1cf09a64ea2518c28906c20b4a517c115245528b65168a3108d228ba9fbc57d0c1d4fd6083852f22214fbe32c803aa7bf110c28684e6a7830fec21353ad8d124e7a852c29d21494b4e08092d300f54de608e93c0a62f196c27a86d0a58b289451582af14891c0e14a82ea8e031c0407d870291670c4c1a447f18dca1d5c45987f110e20ebc38c867aa5871c7c39290c124430da4172517d896e144c025852b088217649d888150f92177c239417b888214ac289804b243a44443c2817b2243445c2414fa3823e4f027b0c093012203a4799c025093d3c1e398863f26f21d324c8c5dd0bae2642148c677275903d607a829127ea3c1a689c22b1a253c1e0359401095e12cc75f4449846a032a0eac235042d03d622480f503aa12a42ff860102964fb245dc8bb1149345614493de9a0f1fac1c249938b9617da45ac249021e205a23ec2bb0ce111269fa829108fa01a44c9941901ea11240f18d1503aa18dc45a81e31a2a043c12481a3025a03c403480291e0e48841d587a90f4a200c3e1923b04ea0f8410f8221042a341a783c069085a353a69cd14d0fc64c7a4cbc22b0f83040c3e04993886e112245ac06d00d2506c692447da7ea0a4425984af03aa03d422481e3034601b445a8f870492042425784b3025a017c21b8fc522420bc41aa87750ef222dc88c87a108fa221a45ac4af00de4f3207ac4a901ea038c2b488b5282a0a4245dc85f0c7522d614881d50296)))) (q (q (ReplayFast.packedGroup 6 0x150483085f32061517e2ee942d177a1d0c24b95cd03e65714a8c8b450e6a517c19986a70be60b14852906107f60fe444d83932a1d517e356945f177a227443b8974a8970fd439485c127b3172c2f98198a66f541c934c37705c51f7e14587610fbe45323acc2972b311c6e3ac880908e91bc61ee928089c7125ca834333ab8a1ab424b87430d4e1704852944a81535164013945d01522dfc5b68b8f17522f042b895ce8153516401393d928ba52c4abc8b3915ae2e945d58b7516c6153c2308937266e164ca4885d10e2e1c6c2ba926909c61cd43a7889d114a20bc43b885f0a3218ec05483330c4a1b0c37887552672069440b526996c6118428a9269106155e6ae895790c362dbaabcc5712af21394acf55d18c362e02abcc4610a9e55e2ae7c4610a9e1394abcc5930a2a20cc42253d9804e5174a2c94b127b252baa45c61b17514f66abc8b7516c62eaca4584610a9e1cbc1ee874f13be2a2c451807927b155e6ae788512af25732ae7c89f0ea1573630d9255170213945e154b1804e52c2ae5c23d0482045c066548ba5564294a8c820704061064a1f83d10e8e066c13f948aa0af15c482b55c98aa6564295ec64d257953b62ef95b8a5d34ba43a65459a8b2571433890a10186016c120546d8e761d5aa2cc20b2b4a5164a3694ed0cd5569601280c329d55166a2c946d29da5692619c5e51865284e2f48a12ab8f0e04ac055a58ce2457415d958787420fd23f8c73b0fe153be2ed8bd6a8b351b4a2c94ed8142194c32888ef2b49516620c841b0406082c050946d0ce20aec865802b007253ac05e823701fa561ca2c849d29e9516635b855d0a3a10cc105802729da5164a5854ed89c2101c10581f3004e53b4a5894af29ae53bc44e8bab109e4952ac3d58729661472ae2c7270ca6557aa2ed45d16da176c5c7545da8ba17945af55b99402176c508546daa5a11f299ac09f014a03840779334985351b461495b8ab8740e431b8f40ab83568c1fa431580560a9c18a80fcab7f127c35255bd814200c4aaf55bb824a42f2adccc730baa30c25fac72f0e6a1cc45fa55b78bca275aadac5530aae2d72ad9c5d716c156562e685a302c64c845ce85d913d155be32386dd0d8530ee2cd956f0b41009ea22802688fb56bc22ac61f0c362e4a013c4550af642d42cd85cd0bde009ca578c3b0af60e6c3a3955d2b2a11f4050955e987756c4acf8c3b17562e0457190610aa6139444e882f28520ce428b4c3b8dbe42ec451861b0eda2dd461d870eab632e9c30d8bc6ab3f2f0ca78c61b17493bc62a88ef0804f11542bd85a1004e19ac338816729e20e8415d40278af616840b3959f004e11f2a78c57b0b3617bc39587430d6d11f62bd85a102ce23bca78445588aa059cad88727074211f2ad8c45502c652bc99081672b62101c1fb83f501424574338865329e203cc18f55b1a95e5204a4494852b5f2eacad6c617173d52265cd861f178d4c862f485d713b9115622a85a10e5252240f99320a913557c11e824100460a0406653218b4616842b685cd08aa52bc9909488ab07097c11e557586ce558608c8390a6432274427948126422e4c30f8baaa643185c82b8b7288ab560caba84550cd619cc39386512b591156ac195752b5e166c2ff89a702ce134428e852508aa558411b87490ce24c8415d55af8e4a1ca42bf86712b5b427c11b94eaaaeb168c2d0844b0b9a15b439287290afe269c338866b213e53ac26881f30186147427094fd052e0fd420394ed295e535ca77889d2aea2eaaac1c16304fe168c2d08243047a1c9439480bd0ce219ac90c95832562079c8af842d07e9560e1ee9582a9af42eca6b55ab87ee0fe405195a2ab53028405183f8ab4f17a42eb85e513f95696ad1803b040e557aad1c3a1074600eaad0c0fb01d20e42acfc65129e2027ca7554dda12e1414a6e85caa9d753ac291559d8a46566e08d8568ab330d9c18f559788ae00eaacac3a10ca61caa61dc5530a9e30eaac9c6df2aef154cabb53019de242ea57ec54f15f94ab632386ed255a4c02ac8c6df0e1d563e0b1958d8bea168aaa4c1632a91562e20c839b07b650fc1ee819aa9e31c94329865129e21682ac4c6530c9a4e82ac3c5410e02269c2b45585911a227c3a65583aa324aac20c82352917522c1b3843cab034b9c89d557f8dca1c3aabbcef12275550614d82ba88ab4aac22a85052a82141aab0c7252aed1156a8c92ab2916039c07d850908a611542cd95610cd655f62688568aaf707cc3045525a5561064a9248bb91761d32abcc1f32a3155de2d087270ca61154aaf8509027203e429e9561042d55d64278608aae7015c06455718332172aa8bd5171491322e30d8c8aaadf058c2ff556d8e8a1964395556baa662b6aab4cae30806293aab3c0790379559685283f4aac7030c29255618a4a08dc2d0555f87f60fdc1b8831eaabb0e6c9ba555b81f2085aaacc72707e9506ea0d8a4caaaf0abc54b5555a0b61d2aaa9c7430e55554619b8b1aaa9f15f4aa6c05b0b41522ea45831eaa974bc4907525da4ba5472aa4c27f0485522e329948aaa8f11a49475545855e4172aa1c2ff0699550607d8039063d2c5e5778b1702fa2742a9fc15113d554f62d88d86aa772b4c2018a3eaa730fbc3955537804644faa9ac403146d54ce2018a46aa63100c522485590aa226aa97c63f0e62) (q (ReplayFast.packedGroup 6 0x1ca41e94cb18c024a242fb4be1a9de2f82627cc4f0bb6322250eca1d0c2e286a647cf6d1ea634c23c8c0670f2131d6102861298df065c9434c6d827604f43954c63828e1caa630c27d2999260630f898098bb05042e343158a9e0c5262bc0bb047d2ac62a885169323162c30748538e623272419c2cd165d15de5be854f16d50c5623085db203500b6189944d13220c4c32786d70da61514b05960f0e461ca495580a509c215dc8348501005a2f7433583f903e6080c07e86ff071a0d2c0538235046e10f42d086b707be542455683150c12214c4198ab10c36496c6634ab198ba18a46364aad9922187c65849918626193c36b86d30a8a582cb078723014a031ca3e897309ea568c83593c70d5a15a4292457793220c4c32786d70da61514b05960f0e461ca495580a509c241a4280802d0ce219ac1548bdd07f2080c07e838d069608d411b843d07be168418992ab2c162f741fc820301fa1bfc5fa838d06961d2c44e884f014e1adc0f98aad0be62ac430492550aee186c63a4ab197ea1d2c44e882f18c2318c30f8c56955b0c4c955960b17ba0fe410180fd0dfe2fd41c6834b0e96228c3ec889d105e029c35b85670b8213645588071155a318692d8bdb991e57d2556cbdb155a4e9c6304bdd883647ca558c3132c164aac1fc81f3040603f437f86b717ea13643a58071113a228c42787d90c1249542bb8bdd156231bc9d3c2cd05f12646189864f0dae1b4c2a2960b2c1e1c8c39480a50b9a4e9ca26961328fa13d4ad1806b0b8a2642b09d3a70b9a0c4c32786d70da61514b05960f0e461ca483485c11852269cb09561584060fe2b09cc7125561b6c5fa874d114658463b686330e1d583e05283fb07ea080c105841b01fa00b4280960d886225cab05c0bb071e0d2a9d3c5cd0c9e0c4c36986d70a8a4e9c394859aa74f0fec1fa820b086225cc1a58501046e4e9ab01d603173d3af63a186a299f33afc67c84b31d7958263209040ab7b0bfcade56078416184ab02c7210b3556f627086c6ab3f190436054ad8dbe4b9c85d544988d25122a3fc865294d51262338c24a523118c9b543158ae215dc6394027a5224bb418a802727df2ed430d8ba0a523009c18a8bb5213f187c5ca43938bba2e1a18ac31527de567a18ac3150e520e4ca2493ef28fe555a1c9d09f07261774a568ad287274fbc84f831507360e4c9489557abfe2b5a948c6412b7a1cbcaab8a8b150e15c444b9290ab7b2d1439a9545152d56561cd8b40a7df4bb49f754ad97221cbcb02547f862a427c1cd947f168a1cbcaab8a7ea8ff427c39a9545152e0cbc39a94aca89317342cd53ef862a1ca493c847ca13f2b84a248bc8a0b71d0c3958b998cae4fba18ac31520b6175c2f485dd213e2e644f290b51715427e84f83150e5e416c2eb85e90bba51fc2e695952b7a42d4b02d545150d0cbe36f832eab7b47ac4ed5595ab2a522a84fc31520b617a484f95bd2c0742d44f555bd8bae2e7a82dd05b0c362f0cade905b2bff186c57155bda0b6186c3208315152e0abc43c5557855e57f2aa2c6412a8952b63209545152551fe56a8ad3216a272a43cc8790cc9416ea56947f216a4bb418a8ad7174a277c2f4905aa95b0c54a3f94ad213d52be1ab811321a5416e54582af20b552b69768ba50c822b5c3979545151551fea3f944508f951fe84f8455062a427c10583fb04160bfca3f948b8bae51845c1547f8e5e51fc3a7889d10ee496427086109613175c2ee8b08a8932a54aff8bc4862b52b418a944517514f662f79282a13f0c545c88bc315c61774aab905a862b0c543948bc924f2522a18ad4af1792082c1fd90a52abe427cade831527b209fc30f823f173a51248d7431584160fec15283f7083a42a418a84ef289d58062c286572aa557fe36f95f89f17201c3c0487990b23e2a197c8791116219443b934f065e57ca82dd05b0ea134e61a98d38abfb1d2c82dd05b269d308e234846718454d969b28888aacb0e6cab2943eabf7030c12155f9855e4d3c4338878abef555c57148798c821c44195833510f257ca647c61b0c3e323aafaccaf0c2e329250ac61b0c3e2852af9c6410d8557c636e8bbcabdf0abc4e255ed823a090aaf5c6470e7e1b74af4c2cd0cf5579e0e181c9047957962a293910a11534e2ae94d2abc700e42c6534984164d22945d28b0a29578690984a690d711a48a7886b0ccd4f66011803527b1577e2a88514abbb08f411f95db80ae05baaecc3770f0d575e2ab9428abab179c618456381f2158aae9c143033957462ab80791acd431627090c4ab9f1b94ae355cd8b0a123c22b55c58bd2543aabcc3810e2154b62c2872aaa1f154ca83c381285152c636f9580a8bf138428e54598f3a2052a25c877209a4ab29ecc16f2b952bf62a98afca0c3217c4494c698dba31a262fc61718be415c63a4851a14a19be1dd83f48ba3101ca3d4027aa5a009a199c6ad0cdd02a623085d0804f516401380a910a22dd45c28ba90bba2e945d58ba70aa6187c5c99031174619343568743092e1a9ca8390a506ee1c1c955906101f20fec199872907464f62830c4970e86080c103944b080e5212818d57f25ca4dda428c851295d138e32684e290a35164054959f29621774ae884e50c362f1c2a98617173e50b45de84970e86517c32686ad0d4e541c42890a506ee1c1ca59889f2556) (ReplayFast.packedGroup 6 0x16ac4fe4dff89c2183267acdff19ea3392b7dc3cb077e10f2b7cc52f0a7237b2b7bc1a51b015bd6408878aa42f048490b56f380aa19ac16056f193ba187c4f556ef824213542b493850ac214f429156ed853a0dbc17156eba882015407390eaac9704fcb25509580a64252b74c05302dd5b9e2a1844d094d5b96009801921ad5b8e96193250ce15b8629d86fa8767018c03283b2adbf13dc30956dd826e0672b6dc37705d15b66132819eadaf064c0f74b0f8e4a183a4e6c5e90bba27324e7cb0f0bbe273ab6ac6e526a55b4e2a884630cc71c3c4338662ada31b7caa5959f2d9f143438756cd8e8a1954351523584b214b491a462f8c5e037aa57c52d04b252bab65c27b2d93108421e569d8b0649ea411c8230e955a6627f860ca23f51ec88f92a2a29b0f7413f843ca2571b7c39786472276413cae3889d1146096443b88690eda1b0c33c806707c65a62149c3e7052644ac8a6486d8c822164436969d0cc952a6a5486c0a52f146c94b56c78c0e3b92b62c6771fdd5b0e29f85c0ad830c641858026a20f096c0508125220d5afe12d8214a32b044c8ca56bd846e085a8bbc06122ed5aee86082e697c301040978221021207ec5f0807cad7350cc25395e100720f0417356b784ae16a4b1f56b58a6e4ec2b59c52b0b564ec2b58c0a306de03f2b57c531088e120ab56c12f048e07ea902c4bb0a2248128ebc25723ad5aae22084ad0b2211cab54d411247e2252b53c6cd28cd4a9608d853d0a36032c01285009bff06c40d58dfea253193c3694eb3821601fa749c77b00f925b632a926692cb436416d4955a10e060a49fc06f00d625b44b2943b119524d61ca83ae859f0b3c498c9310c3e2572495c10904ea44a403e4917895e4072468c8d90c3e2342488c5f50b35236e037806d00d63aec74986771d6522e64b6861f12fd0b3e167891d0bde4b82167d2e112aa17343a187470e5a03cc078806d1222257449f874f123a227445285f310821ebc42f82cf0ae6109c48b840b11c60f7c9524573a5da186c49a42cf805200740b788c7125622e407880e300da0a149be88db0b2a524413785730c4618ec0dc81bd1c2a011408682d1059e05da9ebc5ef27ad5a962d88f76ad4717d494c4d19834e069468c56a18e4e1c7c1eb569f87364992b4ed5f305520bfc1a448bf917e19c2b4dd26706265562b4cc6e50e6225d432386c32afe5604299867b051a5a5e0898d38ad2b1a74b0c4ceb808e33aa959c3592565105e1288416ad1f0694b475693818e148aa61c6cd29853f7e0828fdea47b040c91e538d826e4e320bdc06302f505de0318176a1c30d94870531180ca4c4287fc06321fd48de1259236a80f018ca0351158cee4c5488a82d8ad2319dc8a98290ad1f0924b1f568d8972011403e568b8fa61dec9dec07b000e0b52916c1ab277a12cc8438887002e00149164ccd81323332b44c05521715a1e1c7838d01f95a16029808cad071b6c3875681824a44c2616c5dd0bca30b2b3fce511a8a069c756567d869e0d341c68324acf70cfc21483f8a91f02eca47470781ee03e438356798da6417c3555677ac9e0e42b3ac09f014a148ab39d295241a1472b38c19507ad59beb0d961e995b328430b8cacacdb1c843918148acd704540664dc18ca219aa13ec0e504fa37020fcc10503f133d60d881a519e959a6393871f07a92f863da8776979f2f3c5f056678afa160486156658ca60adc33654c1a9820c92b31c25b21855986121823f02724b6ab2fc39f2185324630d8c90ac5b4cccb16565d8076081cad5565b8b0a115a944cd451eb64a241778f7caa5b430c078803a90a71d1ca9647398e72214ab2ccf671ada0bbc7c7565787861caab2ac5e51505594e2bf85a0a93b1d0ca4e54d58142028c1fd4f4fa9aa0c726e0d0c3047d36ce6d98f991b9e0cc47aa4db39b660ca419b8dc09b6736cc1968f4eaca3586c9b94991841226429b9c58326e556fe75e95be996332c44bc564f86ce0db4369564daac645722b1c0e50ac5592e130819aa3c7012c8f156498e4e19aa613cfe5292e144c613564784c204fc0cc564584c6430a926c0352499590e3288670ac830ffc5714cff99fe388467781ab1c0d58fe096818299ff58f467f81b11d1558f60d281a71a2d58ee1b88324ac73114c2804f9f87ae0f4c132819a9f3b1c943384d2f9f3a34bc2578f9e979f17945e756379a8a3ed41788f7cac6b0dd417256339e8235b47e98ed5110a3e3ab18c5b1199945fe279851c9f9345fc1e84d379a6e3f142578fc89fb33f64b17c7551ffd58b601d962b8b1658a6306860f0a060824840562781fa5896102860e97af19dc9174bcf979e17745eb4f538e8a586c3954d1b808201f2647cc8f1a363d4c7a3562387ae58860a1872aac3f1d1ca4e561b873a586a57fc3b90e55176e57f85db161d584e2dd85b50e55323eb098c8eac3b40fc3aa900eac370e7c01d561986ee0b92b0bc5dd0bd227eaa04c0652811575631b8f22ab73153c31d4c918c3e3242a76d4ed2baa56e2b09c2f305da3482b07c54f098557d66a38fb72a130bc47bf42778402056c13b823aa9df1d1c2c3839f0e552a6630d8a98989f3c846a38eaf1fb63edca0b8f7e8b3b411401d815f0b3930ce62785dd186553360c88266a78f09dc13350bf8e8e42fa9d3c0c70a414b4e0c983d0a51335149698ddca3e7))) (q (ReplayFast.packedGroup 6 0xca46be582188523602c0fc1a11ae55fdebfb8023303b023cc0dc4cf1b1d5fde011803905420a7cc0c811d02423634bfb8d8ab0331334be9849f01d2023ac0ac3ab2e556026c049814b02f0f842135815823a4de40498d8d09aa604e3198d8ab0231354049519bad5e16949bc8d8d0b5635cc12e919ab01f043403f580d9afe602e21a8d80b013077c6c0531f8956361243fd0731af60a54089887f222e202c29c8067300a19d4994931d1afa0dd498f8d8304aa35cc1739807877e3602c02d7e711054efe9df808eaa6f54dc0475803a88235e2c00d5e11b0d5ffeb7697fd87763602bfdc4431b09503604d940caebf026c04e8d7d1b1214f496842d985b2440487680032ebd5fe68868d8ea1370bb41788d8f1af23324839910d1b1541ce6c790d11992360484d90731b1a5fde31c8d76afeb19dc29c91170fa2121400c8290afe73634bf8c1e51b014346089836305e212cca2846f586aa019486b879521a20a1c146880b064e35f437a92af214e1aec1f6955e9f57000c0088faaafdf1a246c757ed885636023eacd7325c61f52bf5d7e709095fa6bee8d80afcf11046c257e5a65235f2bf1c2f31af15f866c097df839a074466484b51b195f761268d77237a04fc6ba82512e5710ac6c156f98852360a8a9c4351aed22ae6c791ff0952361426784d51b0e5be433b844122a622aa8ffc11f22cb5f6404948ab9b0a047c04d836300ca19dc455853908820e9c8b28d771b0247fc0e68d83012612a426a84852e56362abedc02520dd5f660e68d80afaf19dc22085390915585e14583290565426e0f2909a8d031a1c34054138d5a50126b3c0bb0485356e6b394131ab5359e25584af1acd53b6a7689c38bca585a4e0c9c10bba270abeac2f31ecd5f4e2db85b30e555f463198e88af9f3c7c68781af1d05449e59685dd162137f60d781b5036e37f24e7c109224d27364e689ceaf9b16fc39557cbac364a12be4c19103d95f1e3a385c4af8b272c515815115a539aebe28e6b0a22362abe2c5130a1a3622be1c35722ed5f060d58186af7f151cb4a869d0072129abdec2490b56061abddc02509415e5e04d9796a663040499857b980ae05c28a1d1430ab55ede994932506995ed640b94072f67005c24157b19eba3dfc1778d46af5f0fec13183f4aa7f54fc52757adaf523d2abd5c2a911655ea60f29216af4f051410a57a582425a12bd1c591095a27eabd0c4b309563572bcfc11f2f3b0794049567b8af6554a9abc0a12cf64d5abcdc5530c755e66052809f0a3d5e5e1ae90fe9dbb4d6c15d4e4b8e461c9c3504e31a3e21b5270bc1a71c95369670b8da5044a3b72708c1a71c61368e1128da29b3f367c708542b8e4650aa4cec9b10c3626728fac0a3014247d2bcac0a501461b5ab95c81d2e5546464549191272d5e4e36f95c6af2300e401b83a4af1f1624306578d817e0d3c0938524af170d041b583fb04c603f2bc2c27f02c64aa28b5c0c70412081401d978522d625cabc4d789061e5702bc4c03b042656aabc3c4f30a455e16b4384ef0c195e0e327803706260e8c93391e507f615141098500af03028c05291e4aeff0c4c459977d869a046406554cf8ca60adc33854c9818e340cb4994fb0a7a5114a7594c92ca615fc6e0816309a21adc2b485ff024a049c3a1823f299e0d2a961d32925861b4abbdc3410ed55de6278851caeef0de436957758a8a4752bb7d76f171d5dce5cd855716c15dc6096825703055dbe2348b7e830b04b40c2576d855e2b4abb5c20b2a315da636d9266aecf464cb57576586264aaabb1c35505a95d8600c82d4aebf1dd403d575d90262022badc2552c7d5d66086968c941b17a450656ab833200d41754a1d809a5aaa50aca1514395d5e3a283daaeab3af4a7a84970d715d4e32a86d2abd31cfcaf456cf9efe3abc1d58fdaa5d3191c36e92e892eb1b74b678974aea3138491c486d86fa21b2ba7c3750f0d5d36636803aae974a3c93b57478e561aac8609746ae930c3c1fd574786ea0f141715137858a44daba2c11d050959beb37803aa89f13dca27477188161cd449a877122754f2e2c19638926b0b3449a4f4b9e964f2c68f4f4b9e960bc41778f569e973d2c1798f70ae870184031806719f55d061768d2cae7f16d43c3573d852a4922b9dd70105e65082b9cc57b2cd71d1c0c985c6a747110c27493a308e95556028966aa6db4db42f09554ae6f1b7c3615735aa4e0feab99c05b213205a410983f69a0f1f446835731827204f4307568181460dccb404d9b845608846cd572f89e6115a8f9c72123e54b3614a83cb2599514629c9450ae5b040403f572b849604443cb4edf86e60c926d4cf5d1f6e0bb47bf4d9d9b3a08941108da89b3b36741158ede9c2338446c34e0b9c1635ea706c2231c195ca68f08025011d5c9670782231c35384670e82231c21385629c97249c17382c1118e14ae4f36146bd8d870a720a24b92c441095a5a42b91c2af17655616ac28712ae432cec1578acaae03010cb8053d3a7a606dc0d58eacae3f49340b4571d85e25a2ab8dc2e905ca0f048605719806a05a2b8bc13103055c566368168ae270a6c92457118dfe0c5c369570fa6460c72b86c26307e2486ab85c249035624aab84c29d0d160b92b83d323214d5c16342872aae070eac0c3570185e601eab7fc36110c15bf601f807c93fb) (q (ReplayFast.packedGroup 6 0x4442559897090a360c40c8263210e4b2c8eb583180aa0b0432696f2afff039407b82e505d2008c87597bd87ba3602b5cc5391b215acec048d7709ae613426a8d8d1b0a361c6c597bd21125aca03bc0f7199201dc98e82e91af260c4b5c8d7280ef363c66486750d161a446c88d870a7201dc6b9825d1aee0424c4740779b1e1a2c6c886911b0e14e4664807701ee0b8c14a8d792d7333246c082f31afe10d421496b91aed01de6c385b11b2219d412283a7030e1eac40e989d091601dc009801721fe0d941af97ff1b0561c607b97ebafb60b92bb0d089030d508ea118d84a627507c98957039af20bcc989cd8f313235fa8b9c7f910312016402916f9b1a4b8c0db825d1aed20168b788051aed45be6c781a301ee06ac6b98d8122de35ec1df82e930f20b8c34785b5218145be07c81a30a76363c0d58d7322e6361c084824500c209946c1836504c235d404c91190fa2445c8b793130b4a17fc25497eaa6274c4c24580792ec145ce26585b9093e17f422785a0a2df19d433b91731b0d201629d8d8f00c2097412d825f1ae635d46c1989b1b0235ecb81987106ca1d5404c824501f21e5c45688050b4a16c437c8d870cea45bac4dc1ab1aee36040ba92e300c6626cc38c10b30e162762d88488b137097c6c183650eaa14ec12d8d750132091407b80df0f2e20044028d8f2e061be433a82e926520e9c20b8d7cae0703e407284351afe1c34abe8d8aa1f30e9cb768d7d06be026c07b82e3052a35e401182e9048a03946c090f921d6023cbfb81e50952361c6c685390b565ed408897031b1543e666490f91b1e14e43488d86ad73332407b96b9074e51046c08d7905e610dc6bf56b99b1e33240848d8301f262446bc82f31afe3604c4c8d9106ca625c6c3869126525ae46be85a5013614ec882589981ca1a2c8fd93290699625e12283650a7216c4c4ad407220a026cc49c0131afa122c33a9328b123363c664810901ee4e7498e8d870cea1a2c6c88539311f48bc6c2588da2da35d2c45d6ed013635f2c44c33f0721621e1d382e2b10b1a446c758838b6235cac40d7db0b4a00e4a9e987f8a8e129ac2dc35f1b220d4c6bf97db30b55ffebff8d7cb0fb0d5c1b28d7f1b22049c2a09182b0f75bb46be587985c600d40ce587782464692c3ac529088613a2c39d8091aee135cc125809b012363ac38c4351afd61be33a836f1afa018cc1c91171b1e1a446c397e7afce122ac36c7550df161ae12a806307564f3c88c91250fa2005416d53cf801e00449e753b981360a3468a93b91af20bc43c98cc8a72b0b6c3d39394a9331c34a4c58698a763642537c34706520bcc537586790c21efc3ca8803074e0efc91d91c51ae60f846ba81ab21fe273c0959840b0cb092412598639ae661861e58d82b0bf0f2c0d0962182825882c2ec52d1b15616e0938d8b0a5a03fc08f8cc9024635dcc2d8d7b01ce617c6c3985d05c9617e0918d77023e33240938d8b01fe16c4916585d81fe047c66481271b16048c6bb985b1af60a7c150803901d2129cbe99824b0b706ac12482ef0d526166b7c8d80b0af068c0d59855833235cab9dc35306525ceac0fc5a50b62607a8d9c25704a609346b98d751aee46ccb558cc8b0a35ff482197db8d16363ab0bd8351b154ebec108d7ea0cf36048ab8d7892ab1aec19247d38b4a04844aa98511b0e14fc3e993af0cea419cbed8d8e8fa701a43e787d30f32421c0c38183075600149658d8301421e4c13192d11af203f46be836b2c2e35fa9d7d3af0f2635e2c28c5a506c619dcc289853afae3612c28c8191036421c86c81832d23005416a4955895213246c38d85088214e4beb9691103200544aa584f8b4a35cc12494012e0713546c754019b0a04840478793280235e46c382ed2fae36046bf88190852421cb818d82a80301546bc82ed1afe47fc6b98d81023e024c0ef8d770492068cbcf8d8f051200949d68d9106c660946c58429241a41946c186750b4a0eaca0082dab09b133c34892b50941612e00f80e11b1e023c26a98498c6e362ac23c069023e03f2c22c3a707760f2c6b996f721e560de0389836b0870f84c20c21f042960e604d835d2231437686e983d307260fe0e48d80b07b07446c050dd839e4372c1dc35506b635fc8c38d7ca1bb071c29690dd1b1560e60c9852703e20f0c1dc90dd1b16363c295852f1b0e364434495e0a1bb4374090983787ba07c286ec193031e01ac0d183a71b1a5f6466481f1077e0f0c1dc8d7b21ba361c90991e1306b131c6c750dd81aa037429384b50a6214e46c48d91014a03f41b9836d1afa35fc14682f105a643740415833889a4192c18c2ef1b020efc6bd582f80f660b60228d84b0570954c14cd81077e35cac13c7091b21609631c8d8cae130d441a9835506b235f46bd97091b21466e176828906aa044c2a28d892336608e31b8d76af87073c6c6519b813a14ac033931f2336206c88b90d922320b4c12b8253074e35cc8d98d74a337466c6c756aba63e019c6bf811305e6010c03f8775102643b4b558d7b06aa0a2486882d31b220e9c2a28d89261a5abc12b82530b4a35cc9588d74ad574c7c6bf811305e6010c03f877d0fda1dd44098527300a19d41c38d910a8a362404e96af0b4a16c42d38d731b1a072cb55964b079635d46c182512f850e1e6bf82f302260d643869329070e) (ReplayFast.packedGroup 6 0x45bc66482cb095210546c582d1115a361c03b8d7b048a03e4072852d183e068c97a808d1af200942508d850cea12dc06b8d152ffd307e8b78cc9059612a40728c1f22ca35ca60fc4151b1614b48b78cc9301235dc16584a905a222b46c380771af603e497582631b060d841d58c1f0cea129494a85a51b12027488252eba2de332416584a9082a362c03b8d7b25d60d546bf8d812f3e363425b8d84a5d735d420a8d8b0a5a45bc66482cb09520b444568d8701f2039466685a50b52127c6c68d81004a0794046516f859610546c584b91b090b2e20a8d8b0a5a0b2a799d0870ef61a6a60fc0771af6019420a8d8b05a2035c122836122321f444568d87075661ac16d85a5002a3ccc87f89c7835a363206bc4151b160b444568d8700ee35ec07c809d0132035c6c48d75089a09841318d731b0661ac2d285a9093e13346c642cb859635dc20a98488fab44643bc869bad1a3612165c4151b160b4416580771af60914c04825b04be33246ba8d8301320d843c682f130190b460868111138d0b2e33a88ad1b0e10546c582cb199260246bb82d1099a6092168d8091aee22b46c384151b1601dc6bd80f901ca12842529295004a113c2d28d890a3e023404e92eb034606446b993111b06098c6ba86150c0e307a165c675115a361c20a8d8b00ee35ec032824501f20b2c3ea84a1252a10fc6c48d85013a4bac0229119101a11d46c786610d710b2e03b8d7b06c20b441658d832fee61c434d47d5b10236148b784151b1601dc6bd8065048a0114b4687d50eea0b343d088610132003c6ba818104c235cac40c8ad1b0e61e62658d8eb04f12ac8f448ad882a362c4568d7304ba608abcec675304d22b62d888aca84b135c6c748ad882a362c4568d770a5604449168cc9284a36340728d8f09ae5e746c048ad882a362c29580771af6602412d825f199235d46c1810d0b6222b2a12c4151b1614ac03b8d7b0b5650946bb980904b6097c6648d751b0604344565425b13e10566c7841519921354b9f51698346024a518c5371462361a379c1cd0125105603b8d7b00ca09146c784151b06097c13282632fee35dc6b98d752596042404c86f322d2361c5188d81085235fc6c2835505e2011487b4a318a7614cc6c88a311b1145a620a8d8304c635d404c825f1aee04241328d7325965fdc03b8d7b048a03dc29b85b108b25024b1890871afe0d6c3bd8d7d22d262046bc46f38952131c6c28d87008a509422c44159b1e03e407284151ae609743798d76946311349d646f38c6a10d62b484d11b1910566c780f901ca1054abe916e882b01dc6bd83ab048a03e40728415030e16a42d88d8d30f2361a20ac0771af60eac1b0824501f203dc3d490871006436451882ef05e235e46bf8d8128a610d419f8d771afa1054084809b051a4e2c379867520d63642518c0771af60eac12280f70d5228c486a810b1af235f46bf9881867e514ac3cc4c50ad161c686f8082afef097c1328d77035635cab9fc0f92e0703942b447d5a2de01dc6bd8065048a43dc04c8d7504c2098c3ea56b3a6460c92989d82d00fd1f563ea8d82a1c3043c08589c79aee6024664480582165c0234dc25f04ca098c6bb988d1ae501de4e380771992601cb814077938e03dc03b81a3100a45bc6c88d81077e0ba4c3c869b2e7d01dec1689c704ba35dc08482611aea09946c1807701ca03dc03d87750efa1f6c3f690e105c65bb414382951afa35e4a0f83051afe0c9c1c850e1b00e271e4e38d7301ca60246bb8d8f3132438287cd7fd1b054386b8183a721c236446b980e501ee43e46c398970cea0b9401180392d66023a87cc0f72fee43ce34882e4938f43846c88d731992201487c89c6a1c361c4072802321c243acbf898a0a1c3438487c8d72a1c30a5414e8d7d053e01dc6bb825b04be35d41fe8d831b020fa421a8a6d9afa35e46bf8347065229b24e3cd7704be360c12d8d7501ee271c1719871074e364487987a9100643824e3cd7704be360c12d8d7500ee0a7c14e8d7d07fa0fa413d89c6a1f3332403b8109035643e46c89871052a0a746bc8d7d008601ec3ba877d0f421fb4c4093131b056206122826331024b2c0c150f9999206ac29d90f9008662446bc50f9835601dc87c8109048a629403d800f264d6296402806100ee091408490f9232e43dc6ba836504c6360ac51c5a91b193cce07c80e5099a3ccc04758a1ae066024c0cc3dd03d55c0e07b82e301ca008c8758d8103ca3634c0496958c6a35da03bc0e501ee5a546b9970300ee606417180232fb35f648755819ad2a60a2b81d6951ae6039407b81a32e0633248758023300e0b8abffcd8d1b1e3e8c6bf5703ad2a35cc07b88051b223604b8183bf28815a5607b9819074e5ffc6648077100a06ac03c8d911aee5c0c12d8295263a4b2cb4a86751b0e475c2d8853731371eac40e8488b033039407b82e300460a54c0c81a321d6332440297031b21606607b82e3053e0a8401c802301ca01dcc04808f1aee626cc0c84c91b1a627e31c8d8ab13703dc17497db1b0e03dc171802301ca01dc04796ed1afa026c1228d910a720d7c6c784a9301235dc26b84d51b1a362c2d581112f695ffebff8675301235dc0728d8f0d161a446c88d87312e62660d181ad0126135c6c6589781ca36141d398091aee625c6c584d52f7a024ac4bc5390882))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac01b86770a72424c6bb824701be1e54880925321ae1ee440588b1074e006435d848b0df618a4c0b81fea12703fcc0492df263e5144664495589da364429a802f005201dc1f280fd01fe1f846c198231af6019409f8d75013243e40958955032a109c1f0825321ce4e5a4aad0931b0e13b46c88535110200bc014807707ca03f407f87e11b06608c6bd813f1aea43e40958037094e19d44aa509389da3644c118d7b0cee2204017802900ee0f9407e80ff0fc2360cc118d7b027e35d487c812b0a622556032809904a6440406f83a70f726092440c3e50fc2360cc118d7b0286050401b8d8f1102361c84284cf157122063f08d83304635ec27691731b2113b61f28d8f02860504340870887cb1f846c198231af6019409f8d75013243e4095852712aa22046be84ed2126361c8b983e4a127608c6bd8955110235f42938065027e35d404c90f90a86151c6c48d9104a6181c3cb882d2ff6424a55cccc905e24eba276d8231af625544408d7d027e35d40a18ab91b0e150c2a386151b12364412986070d7a13b455d4ab9b04635ec4aa88811afa149c032813f1aea026487c812b15720f966c885451b12094c06f87b907ca4e5a55cc527027e35d487c867704a650324aac7e11b06608c6bd813f02860b444158d8b1b2214fc29e8d870c2a45cc4aa8cc9021604246bf842f1aed25566ba82d11b1614f46c486070a7e3644c048d77021e35fc4aa8e150d4925566bd82d11b1614fc6c38677157122063f08d83110236041de97dc9103149c3f08d83304635ec032813f1aea026487c802101be1e5488c87970f72436488b882d110236444aa85430a7a361c6c58677212e00641489173a1364eba84bc52701d2121444184a909623324be1808c92ab04fc6ba809921f2149cc118d7b00ca037c3dc812b006a3624276832507c24e5a276cd890a4e026487c80650f2e20b435d86070a4e5fec27648818a4e04ac01a85470a8a361c6c48607272e111c4aa47e1b04635ec032813f1aea02640a090f9025600d420382510fc220ac44087b9212e149c2a385450f2e361c6c4882d0c0e4e5c22383e922e613b284bc7e10286050484b93158d02363a84bc7090fc122c630785088d9361fc36497cc91031f84415813f1aea0944c118d7b00ca02640a1814121f200dc06f852d0a6e361c3499617273d20ae014802f00ee03fc16880fd0a82362a3f0c13f1aea094420398231af6050487c812b005200bc01a80771b221f8407f82d101fa362c29f853d1b0e362433b87550c0e22c42d38d8d212e220441596e1158a45ce35d98711af9425e1688d8b0a7a362430387b903f6087c13894551aed22c698a917311611f866c8813f1aea0944c118d7b00ca026487c90970a76037c88c87f9222e1f842d2984b30a6361ac25c5a5027e35d401b8029005e01dc2dc8d8d116218cc30186071b16362490694d320d11f8609f8d75013243e412898231af6019429d8797105a1e5440590d9006e1f8433b8d871b1e5b9cbdf8d891b16181cc2547e18eaa101cc118d7b028204fc87c803500ee5b8435d98711afa4e2c1d387e1033d425e6c898231af6019409f80770cea425c3a18745033e1f8429d86bb0cea36446ba8251013243e43ca880b0eaa1bea3f0c13f1aea094420398231af601940a090f9006a61c46be828d07d21f841828d81064e0734664853b281a0bbc9268d78a12f19d46c8813f1aea094420398231af601940a1814121f2008401a872b0caa1934c388d7d07fa0a341f487e1060a0c9c29d940d057e35e41578755181d1f8604c90f902561f8488987b922b607fc29c85350c06361c84b8d88b0e30fdc1925823b00e608ac27c6970d3e1caa4aac4ed07c22552c1dc03505c9608e01a82e2a1f3608c1a8803521f20b8abf5d3971b1143e6c1197eb1b220d9487c57ebb0460d4401a97eab04700a46bd983b1b160d546bf83611b0610bcc11584ba7be3612c1dc3631b2201dc2a0983ab04b605c9cb580d885235fa364c5450d924c3ac05c42b1aed5ffe12c97dd077a360abedd7ff053e0a84be997daafff00e425197e51b1d5fde66497f3b012608abf2c4cb2fb718cc6c657bf898e4782bdec1270ad15e7e1d59858a72b0d8c2d8867727295c9e29785390a6a362c6c38d89014a22428acc1ab049204ac00292cb30824562b2bc2550ef2018c16898391afa1dd4007886106c235ecbed9328a803095403182d103564c943ba877910261e84be081810b4a003c00b92f51b225efc6c3852b110660e433a97e4a64b0b4434d531184aa018c16880030012001402181811af21eac3d29325103a19d44418d870d3a364497ac52f06ca4462975c5390cee1212759c2f11d6547fe1cf81432cad45beb9397f29c2b60246bb84d5024e024c03b8069309644c46c88d85221a35e48b78d7b051238548318d869c2b60246bb81a3049a38548ff8d730b62500270ace15052236343eb81cf103a35cc2d897d6a2df049c26a80932f7a54da898c36d2261307e17697f91af122b62208539095a19d4242881d0efe01143e98d77115a35ecc05909b1afd22b602284410a7212b433a8485103a1dfc88b80670b9a22b46bf810b05e601f46bc92e322ae0efc6c196ed2fba60e46be48ad895a01148a987d3821206dc03e4415a65235ea165d8851af5035ec048d771ae60924c2787d280ef) (q (ReplayFast.packedGroup 6 0x1a6ec4284948bfb606c0e480370042023c04880e9093e42342c397f10b89036e2fe80db1b0517f624a8189039235cc1d58d7b0d3a61a206dc0db1992149c014802f00ee17f407e837930d117f6090985c81b706241d381c91ae600d42fe80db035614ec6c08d771b224b5c34d45fd892a06240e48d731b1e1a446bd83ab05e20b2e9d78d8281b717f406a80db0a4e125433a81c91ae643e40958037010612a424f85a50306421cb4582ca8bfb12542fe8d8b0a5e5fbc6c845fd806e149c09580db039235cc3ba87a10306169424f84c53145129e6c192d11af9125601b84950942585c16881c91ae6095c29697f7006e125425084a9094e16940e48d7321f204ac2fe8183102e421c0018e928bfb06241d381c91ae606ac6c08d770bfa1a6ec0a8d7a8bfb00d4173449583120e9c0e48d7321f204ac010803501f603a429385430a7e0bac6c48d8b1af6095c04e82d10756360c6c08495102e068c2fe808d085633240d58d768bfb1f846b944958a7e362c16881c91ae6018c293825721f2150c6c4809d10c21dd40c480370b4a05f42d484a31b1a13341f2cd852d1a33220c4c1c91ae643e409580370312149c2a1853f1b12362c12b809d05a244942d285a91b1a0f94c3c84a287cb06240e48d730a4e095c29f8d8b05a204ac87c85431b12027489285a91b1a169487f81a3092a17f42c085a08313008434d86c91b160624a6d8cc883130f946bf80370d36127c2c385a5094207246b9812b04ae062484388ab0356360421c8d769157438433a81c91ae643e4b8e8d7b309e1a740a28d911aea14ec66643e58d92362c014802f00ee0f94093913130d11b2616880370d36128433a849f0b0e16940e48d7321f204ac12b852d224a02649e78d751af60514c27469b83922554843877b3036332468a8d7b0d9235fcc1a8d8b1156438434d46c9806a01dc1f283690d913456c0d8cc912aa421c3bd87a921b212a487c8a6d1a2a35fc06a83e49a2b07246c784cb098e4b8c34d8d8a938f271c03f4a6d85e23acc4e3c00705a525560e48d7304ae07246b9812b03021f863f08cc9115761e497147e1b01213344e38d7687cb07246b9806321f204ac01b87e106d20dac1b38d7b1b0635f412a809b07ca44641688d8b306a127c25085a50cea4e243d3c7a727151f860e48d7321f204ac01b8029005e01dc07e984701fe048c6648d77035609240c090ff210e0264001877b1aea01f40a2814712a91b26b938d910d3a0b9223fc369006a621a1f2c7a50fa206248e7938a857f0e9c17341c9a1f204ac01b813f0282050c6ba809907ca1f840e48d9106da0de41b983771afe360c6be8d7b21c20fa403288ab057e361c3648d89272e14cc87342bf87ca07246c883771af60dcc6be90f906da35fc032813f1aea0de46c183e921c21f8404c812b057e07fc3dc853701bd0afe01083e501ce07246c883771af60db46bf909306e635f468a8d81051a43e416a91531992019487087e1027e35d404c82bf0eee456c23f982d1d650afe30183e5039236441b68379028204fc1b983fd1aea360c6be83e90042039c6bf83771af6424c5368d81051a43e48a98cc901f600dc01a91130f920c1418483270d760afc28486611b12361422384e5095e011423a5153839a43aa849c2f12fb2332268ac3e5039236441bb8d7b00ca04fc6ba83791b060dcc6be83e9051a0db46bf90e10fc203ec04c90f9025600dc3e787d122261ed488c830903fe14c435d9092915707246c8814302824c520e4c7e107ca04fc6ba80990286050487c8d151afe0d9c1b48d7d1af645cc0e488ab199236046c791532106361a8a9cd7b00ca14e48ad89f78212454a0e4d1730f9e0f9468a8d7f06d235ec032813f1aea0dac6c183671afa0fa4146814107fa1f8404c90f90a76456ca2a8d870cee0a444558d811992042403a8d77039227daa2ac3e51a2a35fc1b48d7b00ca1f8409f8d75013243e48b9853b22b60b446c580fb006e60d42505173827e35d41f28d151afe0dac6c183671afa0fa41b48d7b051a1f8407d90f9025600dc88987b5061207fc35d86bd2127180c2848d889a2b34546bd80350282050c6c78d81077e0b9c34797049a2b0f9407380211a2a0bc484d8cc9303a361a68ad0e10fc20f9407d813f1aea026401b853b2126332484b8d871a2a19d4c0d84a09a2b425c6c390e101ce34546bc981b0f25425e87086771a2a35e483997f91b15424e3f08065027e35d404c90f92232445c3ca90d900ee424c6c386770522440400c8007074e122c87b85a50346067a849c7e1027e35d404c90f907ca03ec0a18141006e22044aac4a9210a363a440d82d22ed1f8609f84ed84a635d21f2c13f1aea094c017802900ee0f9407e90931aee4b7c2768d9130ee35fc386852f110203fc3f08d83304635ec09f8d750132255437a509389da364429d909692ab424c6c389551b120f9401b86752dce12846c785b9098e604c6c65097827e35d412383e52126361c01b90970cea12846c784c73091425ec118d7b00ca04fc6ba809921f200bc014807707ca03f407f80df0f72424c6c389551b1222043f08d83028605040958037220250341d38d7d084e0f840ff86030a121b3c39585bf1b1e1a34253509392aa36242768d91110200bc014807707ca03f407f87e11b06608c6bd8065027e35d404c814321f2) (ReplayFast.packedGroup 6 0x1c0c6be8d7901360d7402190f68bfb0da42fe46838fb601dc1ba868f1afa1af43418d870d224e746bc92b71afe0b9401897db1122362a347c5352652204c03b86750d221a143478d87088e122c2d2985f115235ca341c375088e209440388130fb614d456286bd0d064adc6bc869b26391a0e29a8807088e1af45628603104a204c6bf86830d3719d437d862909151a0e35e83750f421f6c06d8077286e0b94143830907c2430c2178d75308a35da24ad0c31ae911fe126930c879b14dc6c384c714610dae093913085d735fc148c4371b01062606d8031003e00cc0528d891b1e14c46c38689098e4e8206dc0db1b0e14dc0c441c9895e36120c4c035052235ec1b58375310e0a446bd836b06ea07246b9825701b6361c2d881891aea051c0a290f9025600d48eb87ab103a11fc892809b013a004c6be8d8909160fc433a947305d61b3c1e6872a88ff00d424a436b852235ec01a8d8306d611fc8708d7f06d21256341867505c911fe6c1847f01b6361c09581c91ae60dac8eb87ab103a1e941488d7b04ae16c40c48d75028a018c87c8035224a60e40098d7d09160dbc33a849505d636449428755133111fe06d8d87025607246b9836b23ae1eac40e87a5052235ec12b85b100c643e423f91253072624a23fc1891aea051c8708d7f06d25c6c33a868286d70a446bd847f1afe43841d381c91ae6095c06d8d870b6200d4173986f05c50a461488d7f01b6361c34d8d910cee1b2406d8d87039235cc095836706d635f46c183ab0f4e475a364c1c91ae61b24bcf86828d93036c6c3869b1b2219dc1488d7f039235cc2d890f930d6616234dc2911afe07246b9825701b6361c2d890f902560db44158495224a1a6c1d58d77085e360a24ac1891aea00dc01a809b013a35f424a8d888d370a446bf836d105607246b9825701b6361c2d890f90256205c89286f52ded0a460e48d7304ae036c6c385b121f204ac01090e105223324c048d770d92364434d8817034606b46c6942501211a6e01a809b013a35f46c4869b0f1b1b3476f46c9a1c207246b9825701b6361c2d890f90cee426c0ff469b831235d406d8d87039235cc09583e107e2360c1d591d7236248ea148d0e1039235cc12b80db1b0e16c40c48d7521f200dc01a82f103fe19dc6c88291013602746be8d8906e612562a286cd064a084c2844291839235cc87c82571b02036c6c385b10256205c89281ab07565cac6bb41ffa4a65b94245418981b6361c0e48d7300c643e404c824f031235fc0ff90e10cea16c429b8797103a5f9a0c4c2911b2206246bd81c91ae6093c04c80db1b0e43e40958029005e01dc1b6882b092a03f4c238123024e33246bb8d8b035614ac6c086f521fd12561488d91039235cc127809901b6361c03190f90a4e15142a087971b12362c40e849483ff0a446c881c91ae6093c04c80db1b0e018c87c8d7f21c21b243cb881d03fe15142a08d891b16125622385b1263e120a0ffcd7f039235cc0c48d7b092a0eac6c183a703fe07cc01b8021005200bc03b869b039235cc03b82911b2235fc0ff8495074e06246bd83ab1b0600bc01480fd21c2093c87c809900c61b248ad87b5025601dc9cc84270d9a0f84bf546c9839235cc0c48d7b092a0eac6c183a71afe07fc1488d9103e6036c6c38037004200a401780770a4e14c407e8d8927321b3434dc4272b464f0224ac0db1b0e14dc6bf90e1039235cc127809901b6361c87c849483ff43841488d91031235ec0e48d7301b6361c1bc83731b0635f41d5853703fd0a460c48d7b039235cc127809901b6361c87c86770a720a443c68d7f21c2425c34d8cc907561b246c1478d8522036c6c381891af607246b9836706d635f46c1828d07564e52148c0db1b0e06246bd8677039235cc14890e10d065e7c6bf429181b6361c29c81891af619dc0e48d73049e026403190f90f2a1e5c86c881d0d361e346bf909b212e0a446648019000e122c0be90f68f1b07246b981891af65e7c34d46f587565be234dc0db1b0e14e40e48d73049e43e404c80630f2e20743ca90d9031235ec33b812b21fe440416d909b00320a246bf84851af212a403c906d19911a0e06d8d87039235cc0958029005e01dc07f82d101fa362c29e92431b11062601a81890d0643849108d7e8d07062434180350d360dbc1ba8d7d1b060afc0ff469b831260ea341c0db0a6e361a0c4c03503120dd42fed7fd05c506260e481f32cda00d46c7818905a243846c58d7f227e38541cf83d513ee33220c4c1c91ae6360c6c7868b1b221a140c480db1b0e14e412790f90132125609585b1224907fe0e48d730132093c87c80630f2a200c8e2418981b6361c6c88539039235cc127809900c643e40958037006a0e9c23f8d7f21c20b8cb76915b01f635f43da83e903fe180c36985092fd5036e0c481c91ae61a6c6bd83ab1b06360406d82493015036e0e48d7303121a6c6bd8d810756360cc0681c91ae606246c083ab1b0617f466480db092a19d487c812b006e438417886830a8e10ac6bb81ab2d16421c0c185a5093e12a47d5878c8d0743e406d84950cea17f466482f1039235cc0c483ab1b061b246c88d8f0dea125434686831b2206241d38037004200a4017803500ee1c346c597bf293e109a37ad0e10dea0e2c00893f30fd51b261b583711afe35f487082f12819))) (q (ReplayFast.packedGroup 6 0x14e4022825922ed1146c1a8d868753010c1798329284201fa0c4cd8f070e0dbc6be83771b220bac0c48d870d224634906929508a2362436c86bd075250c442994331b010ea66be837d01ae33246bc834705e61afa0c4c0d7199236142578683070e0dbc6be82eb06fa0624a188a6f1af1062606b8cc91b0a12bc0228683070e0ddc6c8853906de35f404d83751b060d4417581891aee1be41798d791b020ea419546f9a1c2035c664982b22ed1a0e1c383771b2214e41b78d7d01360dd46c1835105d6438406b8cc90cea1a146c28045088212bc34192448d7f0ca453d46838cea14e487080d71992018406d80771b02361425788ad090a363488b8291223209546b9438780da0bac87080d71992018403b83871b1644246c4809d0d7e361c3418531088e0bcc07a8d791b02364498e915728820efc1ac86751b0635cc12a9119222e072424246bf870e362c03680770a7e03f40198d8f0d22131c9064683870e362c17580d71992036c03b8683095212d407a8d8d1b221afc3ad824d04ae35dc6b981cb03311afe1ac84470a62027487080d71992018406d80772232445c37c88a90d7e122a37cc35921c2027406b8cc900c21e5c41692510fce0e2e1ac838b0dba158428584e88d0714c404e83871b160bac87080d71992363c07a8d9106b21a0c3b191770cea010c98e8d788d07035c66480db00ee1d6c12c82571b0635cc34181990eea068c04143e7918636021c3cd8f05d6035c66486fb1b0e14ac1c386750d1636441ac870d07ce25541798d791b0221fc8ab86f90eaa360a4aac0d7199260b441243e781ae33243ba881330090e1e37d8d8705d60df406b8cc900ee4c746bc804305e620943be87ed070e0b941f3937a8df71a4437d48c3affe22ae12b8d7290e75bb4447834c90571bcc6bb48258966603a359d8571aed14d635e85490a6a011425c8e6b2746198435947e3834606623edd0c105c91afec14981e81af035c6c7469b811e4ad4bdd45af86ce622215fc8250429035e06b97f31b15035e06b8e151afd035e15f80f51b2216bc26a812122d2023c01291e1309a035a15fd70921c203d46c884d50b5e35ccc048d77024245a429d82491b0e41bc2d88023280e3614beb84411af6122c33a82bf312916bebf98d8b09aa04848b244158a5612ac8e442d19b0e03a46bd82d11af216bc6c890d11992363cc39916f01250b461aa806705a2149c07480db00ee41cc6c885451b120274223931f082a1e54430911921b21dd488b8d8f0906607c2d383a71b1a271c90c8cc8882b036c03b824d04ae35dc6b998090d363324b57881b103a43643bf8083138e068c20a45af86aa0df42a28d89263e0274168852701f601dc8cd8cc900865aac8bb85ad849a35da1f3c37d1b2215146c4931f088e0274143806705a2149c06d8077058a0a5414e8d791afa0d4c19487db0f2a446469c87e3222e4adc24184850d7e607c2d785ad0b62462c6b983e730c11f6e07d807723661d6e12b825930c51beebed90f28d930b441ba836f06ee360c6be8d9104aa026c97a41899b021d6c6bf836906ba026c37d986502120e9c03b83bf0d9235cc6c58189220a5e5c96580a1112254f20c4c12706d201dc2939727230606246c8475b86ba026c37d986502120e9c03080771b02363c1df98671ae61d6cc1687db00f91d6e3ba875b0ff620961f0923a8fb712a4518475b81b601dc3ba877b0ff61f148e289cf308235d2381c6fb30ca0e9c6bf90e100ee5ff46c187031b020efc6b9982f22b24c9a381c6fb074e43841f0923b0ffe1de4c1746fb835660a2379cd810d930e9c1df83bb1ae650046c1468f81ce4c746bc877d0fda036c3648d830de635cc1df88730d1e092c6bb46f38eea1b246c180e7263a35e43be87ed0f4203a412a868f074e0f041db81870b4a16acc00468f81fe039c34790430a5a35f496f941f1aed1b26073931d1af203fc1dd9043086b5cec6be4415874e0662195c5391b1a0d6487084b5065635f404d84151af6426ca2844159b1a12d48ab94311b060efc6b992e30b560954bda432b86b243841959329213635ea06bc0d71af50f363278670865712d4a288414852307440cd81990b6a16ec57f40f581ea048466482911afe363c2a0832b1af60bc41aa90e1086a19d43448d87079a07243ad443581ea150407387088657039c345870881eb15046c780770df6363c2a084351b1e36041488d7f0d921bcc664835500ca03d46bb90e10a8201dc2e681b70e06020c3be87ed1b0a011419587db1b0620ac07e88250142091c6ba482b80d607a446148258a8201dc07e975f031243da3edc1b72332100c911432b86f20dcc6c18d7d065646623d3c5410ad11bce83797a909aa00946c686f31b0a4eb46b98d870b9212b42d58aaa8d93150403b86c91af60bc460f8cc881eb150403b9809024a332407a82f10df735ec364c3770d164dea07ac7e11b1a0494870854101ea1e9c6be87750fb61bec6bd83770d911f8609285412af91e9ec048cc926261c0e25d8d848df7036c87690d5074e46f4c0a8d7281eb602466481250a8201dc05183732d02469403780f51ae6361c3818d8d25c616ac04191930df51c0e26893c28df75abc6c493e70deb19d4a1146c980ee01b434596b1263a1c146be8d790d764ada34dc0db00ee16942d3819b03963632347c0612086) (q (ReplayFast.packedGroup 6 0x48dc6ba9843139d07fe07a80d71992048c4154013874e00246b98d8304aa03d407f80d71992018400986a905e235fc0938d8b03131f5407a81271b1600246b980ff01ae33240078f330301004e1d380091ae6360c12a80f501fe035c66481ab1aee4b7c0918d7f05e2361402281f7097245dc3ba801121da0b4a004c0f50012048c6bb8127309100260c480091b0e16e46c69813031200246c385b91b1a03d40929694801335fc16c8d7b06aa035c66482f1031216940048775102643b400981ff05a20b5400c848683ff06242d280090eea204c0098d7f05b235ec1aa80d7199203d417890ed01b6362c094852b0906006416983a7237a3602009c0090eea35fc16c8d7b06aa06242d280d7199212cc6c582d10025002606b8cc91afe0b646bd82f101ea03fc06d8077001206640d197e1010500266bf82d91af606242d283a706aa035c66482f101ea14dc0ff824d1aee4b7c98f882514da002490887d683ff03d407f80d7199201840ff82d11b1612cc17542d981b601dc16c980703310bae8ec800310490b660c480f501ce064c16c8d870b7a16fc3c342d98312064c0d18d7f01ea03fc07380d719920b643ba970130050b660c48193034635fc2d280f501fe039c06b8cc910263604bef81d1288236346bc82f32e021bd434740138a6e204c07a80ff01ae33240308489091612cc00992df0b5a21820e4c6750911062607a81891b0e036c03b81a1033643740d180e901ce07246bd82d90cee5e7216cc0f501fe035cc478cc88393036c03b98070341062606d8077033660f406d80770342066c86e81a3074e03d407f80e901ae33240c48d8b25be049c6bb81f11afe0efc1de83c3077235ec6c195e105e20d54125867505b106260e481891afd072606b8cc901b601dc0cd81a101ea048cc1b418981ae152406d8077033603d41be983f025103d61f380f51b1613b40e48d8700de0bac0c48d7b06aa035c66482f121c201dc1bd8d7d0146361402284b903ee45dc3be809d0fda36242a180fd06e64acc6c8437b81ea362c27682eb031235ec1aa80d719920bc48708061013644643bc8d8503ef011425c980e81eb03d40e48d870a7e01bc06b8cc905d606246bd82f121c201dc1c5853525a235f46c2804503ee20a43bc87d100f60ea486a41f788a207246c3853f03ee19d4250843f06f636246c8807700de0e2c29a92d11afa1af427684e9092b142c8ee4309849235da0fbc37b1b1236440e48d870a7e01dc0378451071614d49688d7d0d7a06246bd828d09da0bac1aa80d719920bc406d90fd0f9e444c413830907c2159428584eb0c0607dc24a438b86f6362404e81c91b0e14fc276806f05d606246bd835501ae332417890e100ee0e2ca068683094d0e2e17581891af60d54870837b1b12027406b8cc900c213b43cb882d1b2249443f381c91b0e14fc17884510cea128421f838a8d0713b417581891af60d5406b8cc905e2438403080db00ee435c8808007074e0eac87b87e31ae514d612c8d8288a30724228437b8392361c29a818905d61a0c6c184ed1af60d5406b8cc905e2438433a837b09523eac12c888086f7062403b81c91b0e01bc88482eb06fa3644341837b1b061134052853f09da35ec1aa90e101b641fc84685a530d635cc2de9323007600f46c786831b0607246c3907f09da0bac87081891af60d542d2986b1ae61d5412c85bd089a14fc06b8cc905e2018484286bf11f643da35fc0db00ee068c0cc83b91b011a0e0e48d87089a14fc276806f01ae332417581891af60bc4870807725a235f46c784c72f7e4a5433a90fd2772361487680450eea3acc25d8d8d0b7222aa29ad835252913b6296853b0656362a1d4c3a701b601dc0d1817930a90e1e0e5819a85a319dc19541c981ae33240e482d11b160bac0c48d7b06aa035c66482f121c25144195c0f51b210b4623d82eb031235ec1aa80d719920bc4870807721a20b44259852b1b220cac6be80a306e603f40358d7304ae22dc0308861223245dc8ec87750fa2001c041817d05a50cae0c48d7b01ae332417582f121a2364423d82d10656360c1bc838704ae35cc90480a109d90e1e0c48d7b051a026c29580d7199212cc175835505e2438403080db00ee218488c91d90eea1f442d2808305a6068c0be8386865706246bd828d013614ac06b8cc909660bac1aa82f121c2018406d80770656218488c91d90eea1f442d2808305a6068c1d58387833635ca195c52b01ae332425982eb031235ec1aa82f121c2036c03b82551ae60cac16987d721da1dd475980830012068c0cd85a524210cae12a8d73074e5fa20c4c2eb21c2035c664838706a20ddc1b783751b2235f46c181891b1614bc38685351b0e12cc1d48d7910fe0cac33a986c8657363c19586b68a6b0cac0c48d8b070e0dbc6be83771b22035c6648d8f0d22361494a85351b110cae0c48d8b1b1e5f946c38d8501ae33241758d811b1e43841c3835106ee36441b78d7d09520ea46bc81891b1614bc030847b088213641959431077e35cc36491170b62120a195c0d71992018406d80770cea1a144418291222e1b246b94189870e0dbc6be83771b220d4417590e101ae33240c484a9075235e43418d8f1b02131c2688d871b1a3614456832a8d0712a41b78d7d01360dd46c183771b220d4487080d71992363c2638d871b0a) (ReplayFast.packedGroup 6 0x168411b8a1509024ffc2438da71e463c5c7418f1d1e36041c1b2817a890f06ac31b8eaa8903333c69f8d3d1a92350c025851306ca4fd21d5c3d100da1144b34848107560e6c1cf90c3043603dc07280f904b610f487983910ad21ae463785ff090e00949d591390ce1121e052961b2ac61402240c3d1053e0eaa228c7210e520f5221ad6190da50f9e99492ab0436086401a80f705c90eae1d586b6877b0d643f443ab8e8a0f5413083bd043a0eaca5b43bd8e8a0f541e9868526e6592a1d5d2ab0e8a0f5409f82612c960f4c34293750d160b8416f806b0142082c42986b900760eac21e8281046a024c07e83bd28ee42921dec60129da1b44278853d07790f966ad84b91ac10ef66ee8ff71fb2309a1d5d2ab0e8a0eac074838f024e5594ab185010da10eae2d79412875318fc331438ba7a65f3a1bdc6dd0e1d0cae27f86d086133e3c175c3ab1da90b66270969285ab5d4c1a486db11f10b4618986d6859713dc36b42bf8192039c08d90a3063d07fe28e8523023603220c4c0c30a4503d6393871f07a5036e1bc92fe81af04e4b5e408380a6482a03bc607233d004e0098f9b06623d5a009c337065a3d42008d29709b61802007c7010e12151436b4007813e001a004d4ed1ca1001e061965c800b13c491c4003800e0e9c0088d7b001235cc00180f5000a223c6bc985b30f5001600383a7002235ec0048d7301ae33240078d770356000c06e80f501fe35fc1a980051afa361c8218675311d001e06b800f000603d40038d7f02520d641954007802235ec00180091ae603d403b8d83000e35f4c2d8d79052a17f2003c0771b0600446bd8007001235cc06b8cc9001e35dc0d580f501fe036c14e80131aea465c01e80431af20cfc15d407781ea049c6c580111af6001c0048d7301ae33240078d770356000c06e80d901fe0d949888d9100f61dd4b2b93f080274c146b392ae8023360400183611b060d54c0640078006001c6bd835506c20b2a003c00f1aee000c06e80f501c2035c6648077000e360c1ab987d1afe362c37981fe800f000c06e8006801f000c07a81231afe0d5c6c183531afa0d646c8835530a235ea002c00306ae360c1a98d7d06b236441aa8d7b2ffa4152001c0f500060014007852d25bd00160088d7f01ae332417880051af5003e00180d7002203d409485331b1235dc29b8d87001235cc66480831af6003c3ba87a121da60d483f92950b4a19d4b488886801f003c0094083801e03d40739803001235cc06b8cc9035600446bf80f501fe10d400780030a6e361cc429042800b00446bf800301ae332400297e28023000c29b8d8701ea03a407380772e4e36446c7868920d5003e00183a7001e35ec29680091ae603d406b8cc91b164b7c0938d77110a35fa007c0f501ae33240028d790a5a362c96f81271aee35fc1798702800b0a5407a80e705ca363c9ce868b2d72361a001c00f000635ec0028007affa00246b980f501fe039c06b8cc905d2432c6bc82f31afe363c09381230d22362c6bb8d87310648b2002c00f001235cc06b8cc9000e00246b98005061203d400280091ae6093c6ba800f000635ec00881891afe03fc06b8cc901b6020c6be973b20cd020e1409304800b003c0018d7b002200246b980f501fe035c664806121ee001402190ff1af20e9c15f401181ea036c04d80991afa35d414e9305255e10cc6b34003801e035c66480091ae6000c003cd810356602a001c011001e00246b980f501fe035c66482d11afe000c3bd877d2fda1f143f68d77070a092420189ce8007004407a80ff01ae332403d80830006001a041c0f5001235cc1248d7725be03fc06b83e4800f0b446bf8011001235cc07a80ff01d2035c664806110c2446487b94090eea1f4400385a501060b5425484810cea12946c342d1b042003a0c4c0091ae603d40918d77049203fc06b8cc900c260b487b4011801e035c55c400f801235cc07a80ff01ae33240308d8304aa00446bf81270246362c6bb81ab001e35ec1d58188801f00446bf800f1b0607fe06b8cc901ea00246b981231aee06ac0938d8b04aa03fc03096ed1afa60e43bc93248023003c06b8cc900220bcc17881ff1af20a546bd401181ea03fc06b8cc900c200246b98d8304aa00444308775001e004e0098d84857f0a5407a81f781ce0b8a009c0d7199201140fb4011801e360c0048d7301ea039c04d8003002235f40098d79052e36140ff81f70eea43b415f94411af50afe1d582d283ff03d407380d719920bc41718d7a83ef03d407f80d71992036c03b81f700f64b7c3594013801e00246b98d8301ae332417980131af60eac4744013b116003e6c180131af636140ff800f00060e9c0048d7304aa03d407f80d719920afc6bf81270246362c6bb84b903564c9c03e42bf83fe02646ba809d1b12026c6be800f074e00246b9825501ea035c66480db00ee0b4496f8d77035606048a287a9043e200c15f42d185a2204c6c7829d01ea039c99490f305b10b4606b8cc9097203d407488371b1e4ca46c0868b0d0a1d141db8d910e564654305850b2c7107fe1d380091ae6095407a80ff01ce035c664806110c244643ba87bf222e1e9416881ff1afe36140fb82f31b1e35e49ce931d05b3361c33a841485a300246b9825501ea03fc06b8cc900c2036c03b8d8b25be049c6bb8d7f22da)))) (q (q (ReplayFast.packedGroup 6 0x4e1c94e860d17821d4c279874b113a21942018add28b608446c496870552271c5d786650c7a1cac6c6c3f329fe568a4e3c64d2a72271a3eacbbf13ca1b943ea49e5977e2f044f28b7b0aa640c43eac61b176e1f545d249e58e5e1d2c451889b0eda4134201861b0eae2b745d284070b06183427989e4938f271cbc449e5843e2efc4a289490e1e516c2a49789018a149245dc0f50ce1210e26593ac906317945e048238a1648a4a8192ed16aa160cb1289910aa62f044118bb70e6220c4a948bc3167e102c3728ca490632f042e690311785208e5e087430b82172c2e685f30bde06645c58bc32176227445195470eda2ebc37d86ad0db650523eac7430b0636342e085cd0aa62f0c3ea85f313ca2f04137872f11751f563a1821f28b62f0c2c18d8d0b96170433a860316d21f542318461175e2e2c32685f127ee5574b2347d596d217342a985a510464c6c43a87d5106208b4137884313ca165c2f88b8a90472da42e68bc10e5e208a6c6c50b0b06362ea81860c9b134e1cb43834f069202fca214d8782ea172a17dc2cd05f5361640e84149b0705942cf4d8187361caa6bfc26d222135f616f82a69af717745e04d798e320eba6bbc395215d35d6a5b83f69ae74b9c3a64d618dca413a65fc4ab197d331e2bd85c0998b17848bd4cc38c7e57a265fc63f0cf10f961f29024995f2b741ff840316aa009c5244a67995e07d45334cbd997a32fc3768cc2997b1b7c3728cbc9983330466386dd1989355e7918eb10356352268ac39b028a5afa683c2ed066e04146834d0d9f920662685c60d09fa589a684c141074933be36f947f241d333636b8cc98da20dcc3844ca5a6ca1c3a1d4c6e507511f7604d87dc991b49346044c738c9a554a629d79124251f6e18d82a687af0f541eb83750fb5309e77f8e9103563482611c41907364a0260fc297214d2f861ca889690e3223443895e895ff15540828516958b14ac2ad4ab9809611ccb7a80ac8e2b18f438a93610da52aae2eb95fc94f7458c15e4a6f9c563bec6da8e8f1ec63d9428796a894db43041d24a31984630bc2318c52915f059cacb456f8ade1ccc4574a118a5648b2506c1b117c128262d6865f215a4e3a4fbc57d24f5271e15c80c50a4a08441a69187069d0afe32782cb079a26a414b805906860afa4ccc68b2db52556be38979032a4bba47dce571c8e381c6778e21282e38ca47ccd590a1e355a474d213093d230e5b28b5d08d22d7a45bca47171205444f148ad8dbe57ca455c8150eee120c06a807c915341a426c888f8a7a1402442c53325b9220e11f80570479220602d805904810c0e181956e90ff19ac8fe865129d520ae09c8216904b04e412d82168fd3045c3f1c05701951f5e90984a28fab153c94595b8864700e418e832306e64c5a3c3c7870faa34341778efc8fab0bcc1768d0a8f0f3bdc68482f11de91df6025810304464b540fd476383b65e923adc05501211c0e189834c8df7154c38746f99f263da41778d708deb54649558419027e4ca41ed46f3831e0e6ca5246c98e9a451c17c43338c9a0cca350c65709361a8235ed61b309d1aa62a8933e8d07125c9e245fd80f2351a2d7d0a52ead16b601b802502d114d65c68151149513b65c28151148505ee2f4817a890f029403683772a350eae2ee8a0c8027004c6e88db50652370a100c06300ce380a0bdc5d90bbe31ca008c3d10a6a05ec00884eb0402121c1b4811f21d6008c172874507aa0e6c1d5821b04b61a0a243c20107a210f412d83ab0b5e430a100c39f07aa1d140bd8535002213ac1e896690d5208042434011802205ec2fd84510b410f9e7558e4f034e350a008c17b250a16b41cd839f0756086c12d8683002105ee29a80a508a20f4409c85fd07ce08cc11b838b02f61d1c942928721820e6c834844d2a5a059c35e860082f70f9c11985350bfa0e2c21e823702f617ec0b384ec8d7f187c64646b399423274652942d194d0f9e09c83e707a114d629a813907a21acc1f3c21b07360f543a283e68d6714d40bd83d1046608dc21e83690d66008c012805b05ca1d141ea83ab01ca03e41c885010a120d3429293bb0ad2125c50a46bd898a1492359c535046610f411b817b09db0f441b484512cd21acc1c880e509d91ace052806d2f6e1d1416f8f532a0a113433586a10582530c1a645fd80a61aa4119909d087914d62fe85350d530f44347843d023e0f9c87587450042086c1cd83d48d1f096cba245358bfa0f44b3485350d07470c12145fdacd20f442fe84ed002305ec228966901f2096c341801104360e6c9428662802302941e8806d08a2090c2d086010bf60044942848f20d2030cb0d4683873e587c331c5a10bf517f62d68a148b7f129c50885cf143116be955836f87aa0dbc14e874505c916b622897c68a6b096c276c4870e8a0f541d5c39b2cbd05ee1e8966902f60f543a283ab04b6121a275d67f09d638040da8cf689d706bc0d48ce6894f17745044487a6524aac8618035006e0b94b0c80fb0da614221d5d66907a210f41b4932905ca4aac01a8039218603e400792c30a1105ee1d580a507a201b4228839d07360e7c861821b01ee039407c824504b610f417290f307221a2c3568c6f02f6586c28092a924ea442c2fd8481871628520bdc02521d60b040bd85670a364c5cb3e417bae860c9c25484d90bf6) (q (ReplayFast.packedGroup 6 0x4a6473e435b8d6244a474c803708ae0fd486185051cf2142c2cd8eb51c0a3a5c1ad809b1d46074c6014ea38c663b5c8c88ec69d3301a420b8e7d9cfa3a5e75186331d49105e82a859e84a3094420b83e90ffa1ed40fe435b9d2e3a6c1ad8e989cfb42447554a67a31a3a2c767808924321a6c26a943b052a5864b1a82e501ee4ca4a18922107ba4534955843d21a20f540e9859b2f4e3ad48978e790c1e300c19386331dae3a9473e870d0eaa299c75b4ecf852a3a2ca18922100aa44ccb7d4ebf83a64662745c0552365381670286352fa138167028ece95571ccc5554e819d463a0431c8ea49cf751cc1a54e058c6e3a2a601ced31d9e39ec75f8e971c0a1d542c883e918054716395858b8b164712848ceb106b63ab275bc1130e1a424275aceb51d3e3adc1ad8ebaa38b162401d4ecb9ffe1c347da4e7f852a60c26cbcec11da2365c73f8e091ad63b2a8d9c29521dd463602a90eb01ce4c7414a918d0d2b1a2c34a96f2a31b463434d91b2a31b5bac02a90eb01ce4c7414a918ca37b1e1488b84851d8e3a1e31c8e86a31b463416051b380aa43ac073931d052a1a5cb79519180ce458a7d8c09d1b8514a602385289c8749047214ee79d3a3ebc77391911f6146c614a941505810d6e386835aa34b14e4c4d519f84aa5e5a8cdc327225d46660ec843ca32f07341df96ea9973193c86a8ccc9813302433846c38e9a227443b8d7306521b0a651c73125d13256168854524cd321602c82c098e30df4bd545cf880229321adcc711946173c6424307992a187c65c428d851a0d6c18351958cba0c443694e179c2e34f28c9c3130695362e3928d8b297928ce57b84011465463635694148d37133cc26869100721a6c07382e4a3173d448c3d2472439461683b8ebc9873186c30b8c388d8314343605183a52a1b5218acc331b662c045838315162145ee12682571d1945b68b68f3d0c66570a8b9cebd0e8643020fbc1f7011d45be03480532e9945b631a95c2a2d70abc571516982b608ea8b3c5830b89459680096c51efd14d629a89e6a2c714bca4c51598bbe32228a9c4fd0c21451e07b80e5072133062d596ae80f7010408481b100f528062d295a70bb2280265eccbd1981451666e91852d5d44fe1899128986f569c50c85e7186d44e606394eaa08318fc820513189ee48e288ac8e90d55444e2c081689f3b3e742cd51018622197415350fd8bce559a87cc5530e2543de2bd85f10b3543ce2ee90b0a1e304743c950e7ac3600ec32e9374a1c33d6c7da82ed1ef9336e2a28500835b06b466d50ddaa7e2e4286bc02f02d105260ca81488b8f1d1c2e350d58dfe48e22e3c5c721a311441ba8b68a19703b4b0d874721e25f2a85cc101268113b627689dea16f42dc4ea45298a1e14a285bc151169514a62949110a15f0484c0850a793d229340a88b8ea13b1b9437d509b9c46346474650978e4e0f5a84ac36106ba3daa849d227253941ce39187292d6541be2008b4ca0cf2d342008a4097d31cd43978be8a0ab05740b2803a976f09645db46f5873e1bd2506c2471419129e2f484a6a08714dcc4e501584925f02809c4f32f1d3fae1799740939f09244e74fab8a5e46526d3c0351b4d07e612881f899bb14c466e4d5b898a356a7cdc50d30e9360e2fa8d829ec7049c3d34f518a56609a7a7c3412ae91a863a186a09e670d0c85b4f17823e54da041c1db01050e1e12e83868383070484a4efd8cb25c4277bc1012df93bd601f972c9d6717c4b9c4e938a7a4a5a741c5452d4d39ae0d496b69c67169cb5a4e2b84425ab270ac3dd2d951fa611c87e88ec7134c3b148258466209210ec2610439381e03496889c0714dcb184e01873e588a6e1c10f246d36d61b191149b4f0084b154d91835258f239cc72f0e71363e32895889b130e74ab64d7b8c1653f26afc0b92905356e29f9180986b30d461ec61f1879355636886d70a8e511a224c117089132be2a1929520fe16ccc2790852b7d2f0e02d90b89783093cb8b4bbf868a55825dbc36522cd2ebe1f880e501ce59147a781391acd2e9613192d097170dcc366926296f713148ee4b698e42509a1f2c3e51ab612d425884ad1ab10f961f28b69097612dc6af4b69a02612f46aa43e587ca40525aad3e91fd529260b3815f1731279626a8d02938f35148868ff692930dd4174494588d21774ba54831a9361d42411c37d0a921c4a232c46529011d4e31f864b0e3511963a98b8b08ca20c48f68b688ea735ec232c823195e2f043a98a4908ca2f0c85d889d0c362e942c19625245213cc3079387138e21944a28949018e5a1c8b58973069e519ca3982a905725d545d7863d0cc9271e5e18753138e2922411c7531492208c5e189c7a5da53c2411cb5510462a4249ac40b2975208e411893517822efc5db84650ea629245e187010dca52ec800962f2b8e1adc56e894389a2340a49ac74717822efc5db84650ea629244a28949087210dc5e186e52b8e186c56e8ba5018e4aa44b992290b0626441a7932309e65434b89482397822edc59f877117851f5639f893488cb2dec5e08bbf0aa61d4c5248943128e1d4444e88a3114a20bc3b6885f0c7609345e18caf0c36188c1938ba50df61c4c91488230dd6043c2708b6922b621d492d878308ca02aa3a9cbc3043e2efc4a2894913ca1b945db87430faa2dec30d8ba50b06) (ReplayFast.packedGroup 6 0x25c09696a921fe14bc1e0418b830e036402a8089011e1d6c14a81f7074e048487893851bda409479a81db1cca466c920418781b201540449385052a07dc3ad808f01ce4c748d883a7024243c40c585bf030e079479d8df31cde0aec1939240830f0154044808f270a04840c58ddb00aa022404780e7263a1d6c14a81f7236243c407f8121074e01dc06c818b0b7e068c04b81871c3e3cfc09685390b8d061e04b80890eb643c40d1829500aa07dc1d3808f024203fc9c287a90a72466c0c347a9849243fc0968e4e8b7f01c40ec81db138d062e06c80550112023c073931d0eb60a540fb867503460e9c6e4818b01124e143ad8de703ca37520c5c295011201540fb875b21e2023c07f80e7263a19d403b80d90a56068c1d380970302062c0ed81e50b7e386c09685c784ae43fa2dfc52b049243fc0968e4c831714ac0d183a71e5a092487f812d1cc207647f24181882a037440a86610f06468c193921c81bb144c02584ab08821054bae847481b302243ad80d903ca41b4878843d00d20154044808f01ce4c74070829503ee46c434287451b89036606c805501120a540fb90f10eb660640ec8eac81b30154044829503ee41b487896fa80ef0154044875b052a07dc1d3906d21e24e1403b912f064e036406e8181259a073c80583571f95037606e83591be240b479c924103b639a206ecfcb1e1e372c0ed8e4281b30224836807700aa023c073931d00d20a540fb91b10d0a44bc3a28121270a173406c818b01ba16fc1b283591f7516fe319902883033b241ac8ea081bb0a5402a808903ee023c073931d0e8a43c43ad92cd22ae0f142e381ea81b303841cd872b14ce381203bd12f01b20154044808f01ce4c743ad829503ee19d40d183a7024243c49c283271b3201dc06e81870b7e3d0c0ed8e25025a3cc43d481808b7f02249c2875b21e201540478121052a07dc1d38327030e039c98e86750b7e07640ed8ffe8b7f0e9c2df9241112a37ac3d4cd850f5516fe0018e63230e10520c3d03b1e7e37dc0ed92411ce1037606e80d903460e9c2d581870f56207424493b10962407a03bcd9900aa022404780e7263a1d6c14a81f701b219d40d183a7024241b41ac80770b561ea425884ad1f8901de1ac8d9900d20154044808f01ce4c743ad80e1052a07dc8d88bb7064e1a143a283a7024241b487893851b7e0f148e28a671ba616fc2e3818b0a3e0fc403b4dd380aa022404780e1052a01a4073931d0eb607dc8d886850e8a5d1c1e291c522ae0d646cc81750cea068c1d3812101d2039483690f1270a076c1218525209658e40c583e11ba604b47734dd39c8a39046e4c4ab0d6536fe1ac83651b923c347df924103b638fa6ccc0890eb641b46cc836506b236fc6e992cd039e3efa6e9c0550112023c073931d00d2038414a81f723621a143a2906d1d4a3a7c6e2c3c52e8e299c82285f69b7f36641ac80550112023c090906d21e21734740835906ca022402a808f024241b487892cd1f7a18e47864d99811241b46cc8ea7232e3ee26ccc0890eb60c9c06e83571b8a366496691971fb936666df80550112023c073931d0eb6038414a81f723621a143a28675024243c49c28ed31b323aec2589157078a07ac8b785c7087e3b348de92331d8537160e781e51d6136fe76b92cd20212ede19380550112023c073931d0eb60a540fb83a720da43c49c29753176e36fc7018e7b232e073c7ff4dbf9b8a0d7c1ac8f051b7e3e6492081db1c7137166e983531f52371478481db248238ea6e9cfd51ba63c540ed92411c9139ee044906d1c0639ea5dbc0550112023c073931d0d0a0a540fb87450cea1d6c0d1812101d203848368069176e380c72a8e7b9d360d4c7534e5580aa022404780e7263a1a1414a81f70e8a03843ad80690792064c3958e05a08a30a2701c08920da0d941af83591d2a4b347ca4bb781ba03641d385ab030e1eac40e848b091210fc22384b12c364714284903506be3e9a55bcab71f9a0d7c7cb4ab786a60d647d247a9a34a061a359c2570b625d8482145c7814a1cac229916e878340642898df083171b4473d40898112015414a90ef031504c60509059238a20aa088c52f00c60264127813122c643fc0888f0e8317062c8c682952c6a488475f4089831646340ec808902ea0a5473f94312c6a0f0217bceef1fce3c846ef824f05ed01de7e58fc71f9e3f44774850d00ed0bde02582230f81062e14a818b2c324ca4a18805505ca039c87582c12252068c1d39635244202240ba82a9058a01c41ee914d25560aec21e83c126f2135434d834b0b8e28bc285851d09c251bc17b86b30c663fea359c63304ae16a40c387a30f521f244018bb71caa401450e900885ef380c65e87390e96228c3ec82f70e1a409480687550b621aca17bcfcb1f7e0bdc3aa85b1156d380e81d8fd5202239d47d48113025a14b48cf4be98e662fa2294cdf9207e403c7399037020e0d942944c03a08a1682533c8532cdd16fe6e78f112482391a0bdc17b0b7d0d6e04c8e0283170a5402a90ef1cfd022614a918d01120d6cc18829500aa01a4a1882e503160b0407692732de50d6e044918d06b650c414a963507ba0f06b3496f286b739fc044c2951d160b9407d80f72862299c3a383c10e3e1c8c3908ecf06a203b4b0c9635265248848c6808924321a6c26a84a906b6))) (q (ReplayFast.packedGroup 6 0x1a42fd84d880bf23042a484a900de01a402f8571269a453c38e814d02a6111426d82fb135e1ab44dc89a50ab219143af42fb888a192c3a985550ebd01d62d288c10a5a01bc035805f133e18c42c187f90b96037c3a1807502260bec4d740f380de01ac30d80f30816260c4c083b18b060b3c2e540f38c3603cc07883a7084e1a542f4802b00de01b403487730db60ec44c18981253a23bc90f94f5130e0b3446d8e111a450ec634a85e90ee61b6c30d904711361fbc07980f1074e109c39a802b04fe01a41ca83b10fe23f6470b85fb243e23bc94e84088fe300ac1d393468d2b00ac21c86948d3f0b343f84695805601b4035869512f610cc1e84695931226ec07980f100da01ac03483a70816109c7b98d3d05e210ec48d402b80520074015869f126205bc1ef93d111ae232c34a88d88087010cb85440980de01b43b8840b13361d0c82842c9872a0b2420483ae8f5301bc03585cb25da1d0c466877111a91a56037806b0c36234c9e48583119a1dc49fe88d480571a7c00e802902de090c49895dd059e03c4037806b00561a541a192ab2186160c943469580da01ac34a843708620f4234ac06f00da01ac34a8787885a1e1a015c01d005205bc015478787b61ca4943402b81e6038c1c8806d00d601a400e802b118e0aec3d48cf50f0d0bbe7168ce505de38a23d4c94d070223fa360c4af1e691af63588f4a8d671cc436e8d728d4f031c1a7469f80de01aca1d893081a3034403e469ba1be2f0234bc06f00da01ac5b492868d2b01b40348c8e8c931c9493d45dba74649522e3c6490ea516fe1798d2a8a970a0462b45398e52162c297c31b07f514a6a988ad888a3489c09f92b104c2562a1e5c72b07e65c3a17bc2f71ad2245c81343c58e621cd454d43c18e4e1c8c39486a72bb2392a1b8c6d10dae0dccb87431586e241ca17bc8bd2f42358a14fc6e10a961c3a0fbc6c10e1d062e32982950cd906162ee8ad28303143c43e417180a6023a098c131044a088c70f4131800608846d640d99be608ac79d4089814251e2009c08903461a5c34f869d00ee1a6c9c2801305be0b840b8811f0722023c193801f0042014c09881cf03c2036407c853f0a86060420c8243042a0bdc6cb418187aa0e6c368967c81b307840e78327074e068c034849f2d0e1694210906303ee062c06c8181243a18dc6d841818f0a1e940c286371d1904c6193808900d204c424f9687032609ec0f541318d361a7c34e853f0a8612748b681c7085e09fc1ea84511a2a167c73c8d971852018c098417180260b841d3938501121a7434d806902e20f2c0c0811d03a6078412f808f003e03f4293853f20023edc6ef8e531ffa3abc14f8359012e04b412b85a92249060600982df0d2e1a7c0c0801302e24e14044869b00ee0c5409083478a7e15a218ac3cb03d61a741e283a70d2e0c547db8ddf1ca63abc790833724810c566578a6e853f0a7c6ed81131b8d0a7e08281071f6505c600982e101121a5c34f869d00ee1a6c0b842559bbe08ac790418180a645bc070808e82e34e140348e15229a10f40e3811d03a607842d183d5011e418c1cd8d15003e03f42a1849d1aaa365c73c8c2920e6018c6d981318a5240e2009d38501121a7c34e80770d363c5cb7683470262127c009825502e210f40e985a320c606020b8c69f01123c5c098849f0d3a095403b93852dda0d1c34b869b06ea0b8c0118035053e023cb3d80e5023a45cc2de842703d61b4c013817084ab07842d9974f087906067f38ff920023edc72992c71ff904c607d80e9277d022634b869d00ee1a6c0ec81df03ca4e1404480230042021487a81810e520f7478b96ed05c603dc07d849f2506160c96786d307ea430c11d8569026107de00180971cb239dc7048e230a760d940819104831737a479792411d81061e2a193cb20fd0606044802303ca073434f984f076e0b8c07d85c5093d0226034808f01c203a424f8089006a161c35e81f6811307940ec808f01d2048434d811f01ca03849c281df00ee01a401d829f309e0a741a3829f093e4a0c34b869d0b064b3c369808920960fec098c3470a3e0c5409895c3002628cc2ed86df185904c6ae1903d0c723d12044c23b004e430a03bc055052a022404780e7263a01dc34d98308223408481584ab207101de02a82950112023c073931d0d2a01da06ccdf51da2490479e4077852a015404481f7011e039c98e86750eb6068c09090f1270a46c406c8e5500ee044409881810c723a120c0c1810c72364a098c4b1074e1aca088c67503460e9c31a8e891e5612b4359407780aa022404780d9024243c403b86351e6901de04480d9270a43c403b86391b5501de02a8089011e039c98e829503ee46c406c8e5521e23a1c04b80d90b9a0154044829503ee1d6c836808f01ce4c743a2806923621a1403b81a3074e03fc878806302ea061c79c8f0f1e5214bc38684b70a26012c2ad9179022220e412a8ee10f063c940569157078a5d1c10f813103d5061e31c80d981121d6c0c380d903b2076c7f640d9830e02249c2875b01b237bc0f28dd681b3062c0c380d900ee0154044808f0eb60a540fb81a3074e03fc87880970782387479c812d0a5e171a1e0c18b030e0364031805501124e1414a81f70eb6023c03b81a3074e03fc12483c11cd2397429785130096466c88843c18492) (q (ReplayFast.packedGroup 6 0x166c2bf8a330b4502e6290860d0172162a46ac39b11a931061a48c850695286e2eb85e9143530fe270926c985714fc4744c1387fe304a610c39b083252e4a8c4bd98bd2175c50b4bd59aea0f6a46ac8d507ed2f461cd83f72c960f6a598d27502be00ea57dce011f3d28c621080fc934b125c75948d18b0a266a207c40f07d62dac4688963804e2e92468cb6f17b2228c3b6889d105e103c5b283eb11a22e944b18c3f12cd258e397896316ba1bec2a986db0dca56145b383392ea2496a4b1c61b288a2bea468d45d12c623444b3c61b16c5258e5ae878716bd14e67658ff6881f2dac5b78b6517b2228c29c8b6516de2f64451876d07d6258c2078b6706264ae44b689150db61bf437f91f10e22247427a837d07ea26941fc440f87d60c4c2078b6f17b2228c3b6896712da245416a86db0e22413c1be840723260fd41fc951500b20e841d180e50ae6085a4b3c3eb16de2d945ec8b6712c7228c3b6889d10ca1b949518c710e21103e2078b6a91870fe42a5891c8f5317343d481630b451ea68f595a6881f0fac5b78b6517b2228c20789670a73348c232440f8a720fac5b78b6517b2228c3b689630d5e1ea4189840f018e5e144b99437087610dc218823f2c8e5b3a207cbd911461db44b187a90ac2103a3d4cc410e024004a228b31216a0f7a207cbd90626582c207827f02c642d49e48b30881f024c1ef8d471f423fe404d840f0aa63082207c10d113641344518869113a2194372863f25464f8ca3d852d2bd2013c207840d22ed14e65b78bd9113a2d941f58539185e1774617887710ca4a3c5189693018e13843d48c4312ce311c9a792590552550a3d4d52f24ba0aa43818c468a7351741f58b6f16ca2f6444e88a30eda219429c896716be230c3d484649187230c9474b478c020f7c7fe4967922a2f4229cc86517aa0df44b38c410e1e15246818539168d2f5639787112b0a1b942a48b4692cf0c4c4598973055254bc4b34b479a06259e61587871841258e1f08bd512c6259c5a38711209e1c3c1ab811324692f4e48e897a97a30c4c4b6960b0dfa1bfc48e961501f92d1e36d86e50dbe2f444b68bd29663186c61a45c38b92170c24d92948ee7031c11f43eb96da344c5988d2b168e2dbc5b583eb0b9a168c0b185e913ad0fae2058395126a1dcca4290bb16ce1b6c232889d2ea61fd417f83eb03e6186c9fb8b629a572db45a38b6f16be2d945b58b310e5e102ca2e88c7126a1dcca42861b16ba2d9c36d846522622d8a691c6df0fe12346851927b11a21c942a093ea917b052c45e4bd98e9a44ec39a8bd89a2b1bf437f80fc9a171bf49cd8543247133d61a5829b19093396909908499ab15ec4cd4caf8a925a0a630c20312e1315e62b8c610a1e14346ea4c619fc2144c6ec406d80da3594286851319a9315e6ed8ff30a223f8a0bcc179048130de2d08c370b4530fe27b9348986f15ec2ff48239046340a618cddf007e04048ce4c0386221b5a5eec7250e5244525e1c2632b052ede01f892a974b28ec2018ace8a73230c9f1401d803a14e25ccc01d1805022600e8088953700748e2458b803a162a533c01d14cd105e00e841694df00748734a49803a2f0a519c01d20a9271e00e90ca9377007452449b9803a342a4d7c01d1749269600e8d8c915f0074457499f803a2e624cdc01d20b5255600e8954800f00740034995803a44221b5c01d06d5036e00e80da93170074bc54989803a5e224c3c01d1ea5260e00e927293030074a79497f803a5a024bdc01d2b8125c600e968692d70074883495d803a58b24a6c01d2cb924fe00e8c6092630074b28491d803a2f722cec01d0b39246e00e961a922f0074a6948ff803a568a47cc01d2b5523be00e910291c7007492748db803a492a07ec01d01f900ee00e803a91b3007482247a9a69e0aa43d448d782a2275a46ad64b07a9234e9d2870e91a313dcace90a2919b13dc30848cba4361842463d54724ed23062f1878684fb02f413e48bd818e5a4c12084e12af522e632a9678912b03dc07283911c2921b65a383ff159d20e6063834c8fe31db443687108f53340cb4986a7024e53da3c4c0352bc51e1eaa394aa8ebf0c4caac82d08ea74e0c2d040cf819e01641e64695a4f6513c39286948d2f1d0c2ff469589ee0b2cb8686108c9730c4a248c3e8ae700742c5969900751556215872a888b0e8c0b4442b803a46da204c5f125250ec65008c36860b4b9437d42fba0c21bea167c20722d1086600e944d24f20c3c2c54179acc6090a0a9c01d013e53ccbdc40f387e20862078c04906620a2c05587890609038e778874a80eb04dc0cd406fac42066a036c8f919a101ae2578f8680571104239401d91c6247400e82cf27ae24c200ec01d126100a668786371a850076015806f00d650ec970806d005200740b580e301e20a141ef937d1c321344729406d80de01b403587470f0e1a5a034c42d07b5017e1ef843c805725744988573005609fc254869500be2364468861f0c3601a449f88d30b061ea202fc05f0056265403480f312d5017e015806f00d6017c03a861b00d225c41d888b880eb25fc034c06f00da01ac49886970e8e4a1c2158ef880bf1a542f4802b04fe09a439a9047113a228c44d88a510821f643f7885f0c76152429680f313160e54164806902a6017c03a415382f2096499c406980de) (ReplayFast.packedGroup 6 0x12e480444b3a00a352c25990029b3f195470e4d019b3e332c2578d9d000634041118e0e9c3b5274468803a9c374a549cf927c9abb4f8472f84af1cc933b625c84b31f8533a66748cec9a03386c2578e1c99c71954b3d4ce199c20bb467144bd9a0212f425d84b71ad112f66ae84bd20393d2628e929505ed34666248d569a03408481c84b91ad930966258553184927fe68c8d008613403c184963293f327fc2a989f89a9f35342558d4e9d8b592c1e84cfda0fe4bec93e4cfb89f203f267ccf491a41175667c8ec519fa33ea1d8c5d5076131362cd967511b131266268c48940f153c2ab8a069d57350c1f545d5ab4e17520d7cf7d035e3a421d6c3ad1d553d567fc8fe70a26377a7a4cf7709663dea700c00f0da534d683f868924f934c609196769a3b0dcc18e498f8da61b54052842a8b7f16fc4c78d1d05e23d522dfcf6f0b7e3d22198cf471b6e0cc47b54cd79f5e3eb42578d3080d701ac66b4d2981ce03dc14247eb82160d541c287eb0ef21f449de4759867e1d62693c53f2f793496909908111d1037633b80dc99af335c6944c3986f2380261acc391869218e431934e99af34942558d2680d701ac25c84b31f0901ae0358f8899a7010401f800299a3334466b84ab19a534ce69984ab1a693136a0c8c4c9d8b12e42578ec49de712cc81e48578d8a215c76d4d439ff2351c25c8fe696ab1b7c6524a1996aa3bcc9fd8d428bab179c2ea8a189f2f15841f24f959a8e3fe42598fee9d573aac7f24c4da9463132635c54f18d53bce9ee8ef29f0f03ec8914f53814a147a758c22f0a313aae6a284af1fd93126a438c489d3b3ac4755870d1d3921c643886fa985f17742f28c2e9e7f260c48d93749e77059c9464f3990aa1d3279ac8bf2cea594ca7580591732533c798c0c901d2046c284851c9e5f21dca2f959e9e57404c48d4f29a57e267c4c34f258e621cbc63f4f178e661cbcb014f158d4e20e41b3c3672d653c46104803a8ad71794adc856b20913c3eb73851c9e1b2cd43c38b329e1317d433887250b3d3c162ee863a9df3154c37d979b0e2614ec1ac824d21c93bc645f94cf05722e6245ec8bd21613ba69c28d209dcf53e4b494e958c823a549a746838d5a1a0a376c6470dda57a2770c5dd16e13b7e01f87c08fbf497cacf925906be1f7a764c16329aa3b245194c43acea533c6214edb8dbe4da2769d6e709b13b3e48b851c9d9b08b4bcd4ecb8ab2456a764c3a1061e3b1e1fd97af10553b0e20594849d8317744ed4ebf8aae541a75dc64d2cf53ade2a98b789c831ab47204eb581264ea49b895ec9d5b1ac47fe4ea7917e19c4752c16702be260a751c0792c1d208e41186a69d431b7ca569485295e1c3a74fc6dd0df53a6ebd28e99895e351a74bd3d32511235e46b8a3a9d2b0aa47434cbf8dba32fc1bd4e8b82023a2a106c02f0419311e3918c4684334d9c10c47878bba1e1a508c1091421138e35684e281e7098c0794da7806e369a18ac3ed062922be2cc88ae9a0f0d546834e8d86b2458a4c5c09f13153a2e02592049373160c4dc4e8986c261aa1aed7ad1b510a4e1ae8292931356a44c4497bab5225ea743c8392b7a5a4a742d2f308c93a067f38fef09563fe252cc5dd0bae29625eec72117b939fe0128c709cfb126cb2d4e7b9dbe1a9273cd13b1a46228a02ec0c300b939de9998583133539c656983ff169539a647783f49cc7009c7024e61804e385272ec61f14c1384632b84910b125cba341c68324d2138a62ec0a70a3128e662e872a9457384451c8a2a9c9f149428e80c5017e13bc7274e458b06391272ac5dd150d393e48e89889c9b15b4725c5f32a4128e61ff8a389c9309bc31d4e45892e1d0c8d795210b9617ccb234e438dbe32da720c4972cca193499b86829c7f016c2d14e3b91b224440b48b989c170844308420d806e00844bd88f90616083407e4da3898a115a6cdce0b1b36368c76d4be58e622f9235fc61b0d7d31fe2ee8c7e9c7317745c44bdf8bba2f7a716ca251c53100c5354a0b8bd2282a712d64116b5388e59783ff1595331e3a184970bde331a70fcd930b062644ab84e178bba2f8a70acb5107fe2b62708c40308022b32341c7430d052f96399873517c936b66d683489c0b2b7c701c3ff16ad32a630b8ca8979b2bb41ff8bcc9c031c1c2134df795be100c525420f8b16083c3094df5aaaa090a210d329084101de03b93c49be731b40b54521817e14826f8c05900b6090a6f7c93f0485214e01d898310a537b61cd92ac9bd72b6c1ff840316a6009c5234a0f8bba17a45074de996fa11942728ba69bcf4a6c560875688431084172436986d2514a6edc0e701f6159a6ecd2bb0f4d29ce55083ff14e5374e09c83f69b97057c2d04dc98c9e53ba21ad3290869371e4c1866a9b8b09a41214dbf832a0f6a6d9c2e501e910861b48348831f0f74210818f07a12ff62eb8bfc9b5b54541a549ab9b8226ac3358653146513768568c6c80ef01dc26e4a0b8bba282a6d5d3230691305659083ff182936662bd85ca9b2f4e341e84d938b0658926c6c1eb03de05840474d858b0631ba6baca8107fe29aa2d7c39b0832009ca8c92ab296e16ba6b2c57d0e55358e8e185249aab23644c34d3d84220fda695c3d3039a0f6a642c36506b23efa212c057069d108e211842501f931c606294ea988f1ca41e485ca9887)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2944529c67113eb194c4c180c12cf927ce6c9948f195626e44b8830d069109c639a83cd08ca1d34451876d04e22df45c088550dbe2de464089a716b909c639a83cd13e61d34451876d08ca09c442a901f134e27d2138c73504e21d32528c20b161e19c24f9c3cd04d61cd4013846513e61d344518e631c4a1db4ae44a2795a20ffc5a449f395a22df4bc98b808b3f228c3b6889d105e3f0a152d465168a1d2c97295c884d709ac5a082a504d62e3413583cd08ca2a4c2ee904704e3228c43494e1066640ca135c26b054a2cd4138826b079a11948158b330bba1d44451876d113a21dc53f85530b3e40644ba8333167909c613583cd14aa294451385dd0aa61d44815942911460df43b6901706f60ccc529426b8e6a1d34451876d079a11941358a3d2b92293a135c3cd08ca1cd43a689f304d62154451876d04e20ccc540cb7913eb57245de459f914a217c44e88410bba3b34a4842718e9a0f34201826b2806167a135c465114a217c451876d11c223945128a850806177437d90f92f361b84371827104d6434a2cfcb6716f2167c56d49f3854a0f342328735150e2dc4a9d885517120ccc2cf8b5e93e3275420089be93df28944f6c4011501167e2a8901c882f2e942f0953a878b2b5c2018a42854b538419983cd0b3e173494c83c50bd20a9433887250c7a1944329841713de27c44fa89ed17e627ca152c59f29c2173494c85e91ff60f343388f090e4e194432982a5120628ca53bcb4116662cf42328a7716710f161e294e10b3e0ccc1e684650bd2409c33887250ca2194c20b89e310aa279a1e2d4e106660f341e28d830e99167ea708333079a19c433987250e3e5aec747859f06fa40d45a08b3d0d66119281ac75111461db443484652066215487c8b78a0672ee43768bc69d1f53841e683330ea2360e451876d2059105e6c18e8f082d40b65428a9308ca3a7c547502baa6a2b2a20bc5f5082d167e81485bf21c2167c0ec83dea05317d426b83df191d409e2328df710aa37aa812c11f069d40665a090192851407eada901dab0a40661be9017869e0d249c296ed280a3d2a801d003174940465b78551170140365c690b1174d402e2328ca3116e2e248588ba2a0133fec2f1953aa00f3f9451e50058bca2daa801c5eb1ff7272c20189be9fe717945ae4fed8bca2e927f2c40315a13f8e2f295b2919713dc1688ccd01f2232a7f0c4f727d633347ecc5410a393f0e43a86fb09c23f0a7eac68920d249f24c9c1d113253f0e36d927c9f2331dc3f180e706493d0e3b88b1e9e6b2154577466fa65219ba797d59908520fd2573c77115cd3b5e48b85249da70a844c180ed05c93a6e8e190af0a3d378e6f1872a9d1f028c63b4de3854e2362064c05901910a3688d828c9a6b13c407e4a7194e21bec53e433d87020cf2551c8812b952a863a08aa1154622342ee889f26ed31462a98c5094ef191c5f94a7594ea185c53b49c18bd2270264dc735072a4cea5f9c6dd09ca154ca544be7adda5d4a553c6ad1a6921569aa88552bd51d065538aa515463a7c54f473f8e7e2f9c39e8bf28e7f1cfc3a08c9a9b9f4a3479a4dbb9f1e3d9cb2c82ed23a23f4a68fcefb1d1e06ac68f4d37870235ca699c0f904290bee17d979a99db34dc6768d3298ab3fbc7f38e9b1d01192e62a864a9b5f3b4c01d4d9d9b3a5c940014d958c0253b467f4a07aefe015c38149f9940e27e266ccdaf1b9e33646dd8d95282e378a6b7cf431f2235bc76b8fd5282e4042762cec507ed3b4e2c58fc2864710ac191803a8657263c051842b065600ea763c37b218a50b275cc63f0cf539ee38785491e5d3446769851c97fb17745fe482b89a2428a152cec7054a557c422882a8d8334449e684b90d81211607b831f2f5d1aa635488449c1351cc73d4d518caa1b4c82f86a299e306ac75c49ff9c1227fc67843b18b9a47ac1d84d4d89aa1492365c65d0d95352e6a58d4d1aa1352e8018d4b096a401a6a6c4bb095a35327e8c5251f9f53dc29146cb88561b2c051898e9f9b12646664fcba6ce162c3074fbb9f9605e2687cd0f1f763c627e5c0cd01ca430a656c20b0b1213fc3094c8397b61afc36e947b195931f6950866498f7320c63e8c7a9f8f1c8438f84569f8b196c191c3231f513eb607380e90e111b2e380842b0d9603b47d64c87aaaa07841214c83990e523464144b186323ea2088c1111f8a407425890169f8b12dc25690269f8713fc22b448d889a12346664c77aefa0d22632c457091a12446664c5598aa319463b4fbfa0be1a927dec6d71a3a1b42632c46108ce319262ac46308ce3152612c55718493eee2578f1a9c1f383c22b4d519aa212bc8054fb98d161b4a592cb250806298a594cb29080629927d9c0f919993ebe18e8e008db3150c36c4d979b2e10f27d6c65b131e42043844fa989ea1b5a721c2390a4533ee36e8e42944745645114cab89fa48a2653cd9319f648a264ec43b047d32466a38f2103563aba35fc6bf1956185c64e4aad99222ab430b8ca69f1b2fd43a64db5a07a3e348198db5204d3e9e2158e009f4b029404f8c5713193dbe35c8f6e9f3313d48f24d9f922a367a7c4d33508553e16ad097bc9de740bc7798d709edf1804a768ffc9d571c0462490009ccb1ae47554e5f8e86267c3554e0fa9ba00dc2834e09a13606c40d58e08896712cc6a7cd4f095e) (q (ReplayFast.packedGroup 6 0x2b6c5658cc30dca2b7a19dc9e115b22ddcae28bb08223045c08881e9976a45aca978bbc8223044408b833b145642d40b1954904fe1d2411e9555256207a42fa86b507d630ec39496670fae158c507433b822227d419d8a57a16a058c13f93c908a90cee89d88a310d22274432833b15b62b2c66186e51bed27d608b8529216a058c13f93c919150ceea1c953285d72524bd8411197ea045c08892f107260ba617481851ca90ba69518e38830b0abc0c2411197ea1d2c451876d02222a5c5498a8f213a2a12150ca7d14f21b945384111822e27d408894370d62568498c82a107be3dbc7f38ffd1eba5ec47fc85fb2aaa13342d28ddf1fde0cec8c542a1822e1ac4a1b82eb14ee10dcbd84111822e2fd43a588a30eda27d43588a9d02220f7c6d496ed05ce5b6c15086d28223045c35889f5043e068c13f811114ae17cc174955503b6090a174cf4b05d20b9c07d8ddb0072485252bcfd31ece40847a097d5066a013c1268d6d0f8255546fc4111822e27d45fa874b11461db454e86b1081e15840888a570bee283c2d985b72d763d2c0f28da894af15847e98f6720720cd42ab8a7e8223158413f86b1022217dc5078583252a1832088c5610d62295c08896ed2db6460a175cffd1ece3e3cb2c84292e420734175900e94af3ff4b2c8dbb1be927d64fa85dd2a7527d65fa874b113a21944fa85292a7611a47f292c52546295a52cd7c508064b12529d7912721294611792c4941f0bdc0f28e8093eb1d2c44e852910ca4f8c33392c508062b6a3b7c5e10edd273650c8fa4930f4d2c2be898693831a44623496f832a0f5a45fc0571f2122ee94c928d146617fa276c597229e13b23f9c1c503ba59a2135c06f07a9045ea708333022e09ac58c811729c209ac8f6958f2642045c1e68a9e8e7315f4946921f0c1d0eae3928ea50b4109ae39c8431079a22ec135873908320eaa39cc73904d610dc5614739822e22ec1a4935b069e03041e6932905fe1fcc8e1826b12de1ce42fd817b0e9616fc45f496f92de19c43a387271b7e27d24b7c30f2c86253245dc3cd022e009c3f989cd153d1fce45d843104d622ec20c87f3079a0eaa45fc89d152221dc547956f152522ee13583dd022e2b0c8a647f384d6045c1e680270fe6294455247f387ba1d1c0c988bb0ce1045e08b84310fe522ee39290968fe709ac08b8419079a2fac1d5cbf30691045e1d594e1066609ac08b8ac3075610dc08bd4e1022e0ccc13588bb0fe635f245dc117079a28ac1a783490ce21c9438f96b301ce1f8c45f47f386660e6ca8c866f0fe617bc52947f3a53252dcb0283da8757538408b85f51f3909c6955951926522b1a08bd4e10666045c3f983ab13820f341358a0f04e235f4200945b154244ac5ad4271879a09ac13884371e4a1d3444e8877141e0eac1a482ff2ade11923f9c26b022e22ec5fe896f07ba4b4c3f99220917709ac1ee8117190e296445d8bf7069122ee2018b08822f538419988bb079a09ac3a888a30eda119408b837d086e30246bec39b25564ca4363d43f0e8e3b1208bc26b079a22ec6be834f06924ca436383d1087a045c634c25d05091b1e13583cd117635f41a4932905fe1d44232889d10ee210463485fb0e8e19c4392863d0e4e1b1c270860d17aa402ca374d7d8ea2227443b8a2b255637dca8b82ff2ade37aa634c75111461db41e68c69069e0d2451793290b7e40b2634c3cd04d628ac1cd95190cde19c438f86530dea211410b8d8b2b1522eea70833304d60f3445d837d17fa321c39c874b11461db4a2d8c09a8de43e438894ad18d122ee13583dd079a10f41418c09145636b4a3988ba990f0f740c996690ce130261358bfd87ba4aac5fbd32911752fce33886532c752fae20c8a2a97bf0f740b1827f2a9255540f84bcf8042059c0bc4b3f98da302259cc39b08324aac8528ec4959327fc7fd4ac7a96e0f42561c6710ce65b8c07a4abd843a08f255dc39d1af92aa670e803b0e52126c2e5445188a25d5a54fca9f0ea12a9639c874b153f228c3b68a9d804e2ce47314a7783b6321a52ac4192c75294eb2583db0e3e19c2528cbfd07fe2c224e6c3ab0e62283c4e68d751c4a1b9469b496f94b210045fe496985ba38023a0c2792d910a963a2839b08325464a1f872b0d16182c368427187ba4022135c26b04e22c643a0427184e20f344b482a5179e0ccc53b42a584e20f3459f82a5168125a61e689690e8209ac6d3936714a50a961528b3292d309c41358a5114aa25a45e78e17066644ec5ef88a30dca58424b4c271079a09ac3a08a5114aa0f843a8889d114621dc3b68465168a52c4a4286df06fa0d5c12c926b0e1e0d2420881130a5a0bfc40086c501be25a4272896e94ab2fdc30d8bea8e830f34138826b004e388a138c271079a295454987350e9a228c3b68a9d06661d0252aca9f04d609c45f983cd14aa1cd43a6889b209a19c4a7083330e4e194c32894d5154a0df41a7834901820bfc4a684071552379c6518ac295532b1c30d8aba954b1d34451876d0e2635cc55294b10dba2b0a552c553155d2a7e1388a551592186c55e4a5594aa2fca54eca9d08ca2a5cb2a8ec2953b2a945548a9f1db62a723a0ca8f0e825b5454b4bf384d60f3401382711ae92ce62328a271d3e37aa58cd3451d4d2c3e4c1867094ff2c6430d8b2a94ab09ac9a283cd1b4e) (ReplayFast.packedGroup 6 0x1e54430880b0f0208a42329609269e2dbc8d591ed0a2e30fc23e42298d765b841a4834f0cea470c35e417f843e256c4af81a3216a3c5c5cf874d0bae228c452876d10be3be45e341358022045c5da8b81152e0444527813513d617a41378751114a217cbcd8bc6826b1e1c5c8832708022d6c19a8465178e04d495583dd0736106417f928119462e7c5de86170e8a2eac1ea9299038a4a3209ac5530c821e1c5c8840112b651945a2874d2a964174ac2889d11461174231846d05560e0c41788770eda2dbc37d96a30dc22eac272925924b61f7c69c8231045215e41cc817f02690cd6bb288b328ca0df45e385532b090b562008b5a83ef102c6c38c9a80230cd4088832722762274451886510ee1db40088465241e4d3c02782d50b1e07dc5be86df0c363204469959e83ef44ec44e8865241e21dc32088a30eda07da16ad13b113a21949a7889b209a228c3b688770e5e29fc542892316fa0aac31188ad0dbe4a6ca5882590e1e0f8cb4b401182220cd416a8011124e187c5b989f314ed0046088833505aa44ec451876d022e28b49a2891106fa10c458c8afd00221b6c388861f0c362e6c4f98ba6802310c458c843b086e0e348ca801106821b4cba98db28023552411f82430272059c215832b0da208740084afda276228c3b68821113a20bc43290f915f92c66189875f07f25a6c2a28c6092234d1489d88a30eda208444e882f10ca22cc1a4834f0622029c060891116322a7c053913b11461db444e882f24b6154c270957f24722a3c99486b10d7a36a41ee91c296330cec55246bda6521af2488c8d92276228c410889d105e2194b768afd2aee1b6c372833b24b60fac270891124720f7c3588da9151d2bf65498b5716820cec30f877116d62e6c6638bb8953f1b6c37d4a2da2762274451876d153a427441795770db628b41be90f8945b0d3c0538a9d0f0e496cba88b8885ab44ec451876d113a21dc4328327145a0b54232934f153e2194232920f0c8221dc0fbd60903ee2a965b591ed14ad0b565168aa52276228c3b6872f147a2df42008b4911660c4c1be82d4954b44ec451876d113a20bc552946f0aa61bec87c957f0db60df41a780a724b6138491c8ac796a62b0e2008a46954b44ec451876d1166281c1be928d21f22a8630d8ba6945b44ec451876d113a21dc4328327145a11949a78a7f153f2df45428923147a22b4a5884010556188c31283831a7129feae48a9c945b29fc89d88a30eda1cbc459831306fa28b4459837d2276228c3b690f9153b1e1c5c64a7f8dd629f63c3946a83ef1b7c0fb4a2d96fa0b5616a8d73128b1b945bc46eb947a10045a443358222045c89d889d114620bc3b68b77066a2ec487c85530df60df4abf86db069e2eb491c80a709c2496a25fc4611d450cd623295c9176104460888a2d066a27d454b8ae322d654bc5de8e2508060e6c527976b004e2eac67195ac866b0cd42c781112276228c3ec889d10ca1cbc51683a7022e251425f8a85055e4daca1c905d0c8619145be83812b8e1bac8a582fd2b0a0b6c25c804527aa1f3a25fca7d097e35d4bb58a718c362a2a25fca7d22762274432872f055e50e4948905d0c7a29c425f91ed26420ffca878b5717365dac3148ba694fb44ec44e88650e5e38b420182af26a250e4515905d08ca291c1cd863d0e8a35946718a799486185c5204a7196ce2dac35c87450702571c89b914a928b44ec451876d10422274417886515a20cec5678adf0df61b9430f8adb198e2b5225fc5f517bd0cee82084be866b04445168117066a1cbc19d8a71150a25145434a71a27622741ff886526d629c42348a272ed629de30d8b7494e32d2cbb5861b170929465bc846917110cd689d889d10ca0cd47164a2d822e2ed408b8ad9151a44ec451876d145a2dda2b1c6e526d104462b181110cea045c5388a51152e44ec716889d114621944178821150a12fc6ba8a83198e2a24a228617151529465288ae3082e228c5c0876d0fae2f1a528c1170222158c5288a7714163fcc5be95b52a0d282e6638a0a94ef29c489d889d10ca228c3b692910fae2dac6638a578c3e2e6a528cad1022e04442b18a71227622744518821105e219433a8a51097e29e41f544bf8bca153c23196090c36187c28a931b097d294608b81110ac629c45288a5707be29dc663944508a929de35c856115fa3fe2528d13b114a217c44e882f10ca29dc7fd85e914a22e9453cccc70c3e2b5253bca7914ee3fb253cd13b114a217c44e882f10ca29445d28a77ad46186c56b4a518a9e56e4231866714a21462538ca8d176a2ddc89d88a30eda2b64516c7d71761158e08b8563151a2a143c38a868ac7045c2b18bb513eb2e443c38b808ac7045c088872f0ac60cec157905d0c7a27d45be83812b8e452c36d82c52eaa282e30f8b7293eb1cbc89d88a30eda25145c687d7870243e219dc72f15a6251456843358e5e0ceca9d8335128a3f922b1c56314162b645bb950f1761158e2b1821f2276229442f88a30eda068c5bb8393127624f477c8bb08ac70cec56c4417a8ca1d3219dd13b113a2194294936b080654ec2348a3c866b4b145168666854344ec44e84172a7626b45d24111822e044454b913b151a228c3b682a1151e2a14a97833521f22a4a088c11703d2044489d88a310d2045c1ef833b0ac60abc3588f5c8ac7))) (q (ReplayFast.packedGroup 6 0x5342e682270686168c2cd81630af64c821a1c011055251943a6905d0c821194451876d029a198416a8227081a15e413f8ee10cc21bec36d91951be20b020fbc0392925053600882a90ea22274432934f0cc20b54113846510f218f40a681f702c65524ac785a3251a0d0c2b0840f0d72283c83486d683ef0aa4a978661286a0f7c0fb8b8116fa2de450585610d7256d47fc41f7844e0aa43a8889d10ca4d3c23288a510be228c3b6866110b2103c8f6948908da11f20a6c011055221e438c87170cc21d4444e88650cce54bca32889b0fde2104113821f13ea3c342bc8a510c360ecc0a681a304fe0e8c5b88b751366187c2ca840f16e6052c3a18583092e4f240fb8b48829b004415485790cc20b543a8889d10ca4d3c23288790e2e186ca97866714a23c343228643114a217c451876d10820c9ca1a8227043e0f7c1cb8f6f08da24944ec8b710c3e1654237814d16e61d843a18583092e07dc3b2446daf361bec13486db1be24654195440d8bd23b021fbc72f0c461b9481894bb04b235cc2ac840d21a50e8e452885f11461db444e882f24c23be2150c2a112990e5e4ef8b8511822dd20ccd64703320e8c1fb42d5857a0042150c31b12f5083e32a846d09ee404c86a923905960c4401d820f1a2a245c29042278e2a15d416a82270c820a8452794650e9a417445188a5055210043b6885f16b62f1c3f886dd177a0e5c5d595ad23da43dc53f8b6f13d6117e2ab8e48872f2f1c4b0928d2532124c2e68b6f0aae18ec389826f06fa49b44f5834909e60c3c51942d58e2a0a84113956905aa19045c88a4f28ca2d144ad895f12c241743a6954b26da0aa4027889d1146229422f8b6f10821db442f8bc70fe21b8437186dd177a124c5d5857121e6225c0a7822d072e1d74782861d1d95124e7088e4f0a92157c2ae8713123a0df44c480c5069d0b5615082d50542293a113c465044e15d415087150cc2293ca32874d114a100442f8b5b0d2a2eac2498a7f0bae47b45cf4493978e185c5cf91ed081e155c31d826f21ee27aa113c57508ca0a8438a8661149e51945c889610ba21d3418986950bba227495c8bab135a2104427949521e6103c4f582270c2e49545cf84e10be60b443af94bd092624722e8c2d5149d15d6ab482a18542174438a8baf0d8615d489d88a31a462a8489d88a31a4659d4452885f251a4a642e687df21ee295a3efc9e70b5a09bc9378e4e8aeb1c5489d88a30ba20a8444e8865269e1b0c1f08baf0e5e552c0278d23064e229442f886910ee21043308b4112a22e34550936d0bba117c207857515261bb45dc8e111c9e152431d822d0c3e16547268b9a8aeb2e342ee894b0a6a16542b685750fbe18325d7c2a1227617444518d2314951b0e2e8913b11460a84691946e85430a8423245d1a276226c82688a30eda227443b88650e5e28ac1f085d10d8619049a78df70dbe52c494d97370e1e044c12c828b0a5a23f469c46c38542545a2e8c2a122762274432872f08ca19049a795450ba22a4a324d13b113a21942328641269e38142e8c72f0dbe1b0a236c0c513510a8638a82a108da2ebc200861b2276226c8268ba712722d3c32487270caa49942e88ba2975f0a84521c61b14851926189898b154a499c47f86db018a544cac0446d8542186c1e242a18e2a0a8434a846d0c9249ec9f585830db64d4c5a6c61f16991a5627b86950ebd0a8638a936709ee28ac70582a10c920b2c93d93eb1fc20c6c39087291a2a357c54d42a18e2a13dc93682a0954b0c4c9328c952572247238ac6610e292a7e2f4863a94fb00dc10b48d1806e234238aca7d16661cd451e801105521d3444e889b10ca100c826934f15a2119454f865520ba1bac18982d112da2df45c086db0c361c54ac08b75080e0df427f919300b2262254fca7d00220aa459987350e9a227443292a316f129f653e8beb00220aa42008403153d2166231866710b2228c8244a9fa8ca2f1c5718b5b20ba1d3431e8641114611943b68a9e94fb00441548a7d0e5e3a1253ec72f17d60044154913b080254bc82e889d114618f4432876d0cce11a42318a7d154a103c5f98baf057a1bec36d896d0c3e41ba5f9cb532ad62a7ebb486fa94fb44ec451876d14fa54ec9338a9f17192fae527872f00220aa47428011055244ec44e88650cce118c234952f148e28fc51d8baf17bf187c5204baf99c64f6414c924895fb0e843ed4abb804a04d23efc4e10fbd22fe45f967c953b17349414a7f8bca2dba53bca2f09b128de56a8403148128b66bb8b56940f00cc65347db8cba1f6a107c021041d27ce01694c88cb3196455d44b18cb612c24c5c65b1f51249e2bf859a915f057c45748d18066234203bc6ad00ed248e9ac8dee8173038405c415380ae054a488ce631bed083e075820e91a70e8c6e94573a6ce15ca405c0fb197103ce5d780f28efb091c3be46bd8232262a175c9490d620bac8638da885d71ac41754579953a2df2236cb2f08bb100451b4399923a0cd610883f8845322cc381948f013e030458c891d192a1c9c215820724fd05fe189977f140e0084012928d026a1c9ca80927e826b0b4464a850082231cd45f140118022044408b8bb5152e257c5c0895b026a087c3c38b9102fe27ac2f48751113a228c4528865105e1db442f8bc70aa643e4bcd86fb06fa0dfc1c1826d0a76) (q (ReplayFast.packedGroup 6 0xbac4dd8263072e0a9e22a8e2484c7089c02482eb18722fa418193210e96227443b82c3009e0124113932f029a057c0b389bb08ca57f415482e90e421c8c61d859b04c6109c9538375054e51c401d8e1109223f1c352842d09c23c2c92c9029065229d2131cbe906064c843a5889d08ca089c024814d265e013cafe82a905d21c8461d859b1872226c826887705865b642038263047e10b4218837709c2146c92c8f0b06522b7c74e929b162d0dde28e84d128390ba64dd816702be30e416196d905d20dd42138263047e4fdc1bb859907be470c240437794da1caa174c6a30d560ba49db88d885d330ec265859a809f0124113932f029a1d24027802708360ba4afd823d226a081c7d342e982be059c2158e0106360fb40f4c8d90aa9013e3a48303080e0124113932f0cc23e1c027842d23aa105c1bb81e9226a5c1c11e85991d5a286c6b08bd883d31b4c392872724ea372c2aa404f829a101c1818be926421d2c1bb80490b1e142c3308f0717d24c843a5889d10ca082444d904d08ca0ba4027929b03d10c0e0248227265e05340b1958f2a92058411e8bc3017a0dec1818027040e3e24237437b844e05340248163047a44d40b0958f0606009c103841b1f123802181c2270092058c175c23d17860c0a027c04f0c7e2f94451876d10d2227423282e90dba1acc6518cbf06f60bac33c8353022600ac1c287ed101d0ba644d87ef113a2b7c1748b41145a2e6a1bbc89b0fde278c59e8b971aee2d4a181d6670b410bae43b83292be61192174c87708ca27544f3830313c50126113814d05d2012433082eb082e227421d86a70552219410442eb84fe4d8c13c83df1ede0bac1c68971122e13c49d342eb818e25cc1868ed685d305340248227018e08fc1f782eb0e3e1c94113814d00924aa4063823f027202843308521087a0df41c6837707ee3c54101820b05d2156430ec9171a050fde0fb8a4886ef1984113814d00924aa40638521087a08fc0508b1906ed0bae113814d0092031c11f82eb07df44d4b0642eb844e053402480c7047e028433083f70406082c17482eb07de10f41be838d1dae1562175cb1923250ba606392a905d20bac2bcd4d929d50fde113814d0092031c954823f02720284193850b043e19841bb83f703460baca4583ef087a0e3443985792eaa1ac47908ddf1fb6092c08191a1016115e6383836b29664e9a2accc2f186652c461643ef8a424aa2175c1a32552031c193821f05d61ae44f284a912860fbc290c43712e61a9c14b924887ef59840b780232cf90dde113814d0092031c11f80a10cc20ba42e6948b081a0ddc21e838f071a26e410e81ef1b1a50ec8318d0286ef0ddc95442e9818e4aa4193821f05d2068c17586b913ca12a41bb894307df35144508ddc86ef10dc4b986a706224922175c1a305d63ff47908fdb1bbe076c12587c1007e351a175c1a303b207747a0900f1bf235b41258ede85d34aa4063823f02720c9c10f966102de591cb7483df1ede20e4a4796931a0600f4b76830d132a091417484d11d2e3c7a174cf2119221f046ef41858dbe0baa024c04905d211940a68377030a227420b4185844e009c432934f030a177453943778c821d4443c82eb0dbe57da175c89d11461db473d42e99cc6089a167c121217908269a784648093089c0a686610412012413f9363033210cc321419984fe0f7c1408279057a513c698849308de5b6c3588da9152e10cc54c81992d9d01261048661057a053411380490e4a1954321861d085a106c175852080935e54113814d04120ddc167804928ba0ba423780e7017a3b5a174cbf525e20ba2167c41d04060fdcaf393c68093089c0a6837702c20824a278661057a087c2ac846f017a42a412182cf029615d436d857906fa012421e840701e60fbc827898b152e00ec8b587db13323d72024c37d0346070c0ee81d90252157c35c8ed51e823d9c6fc825700920cdc3e04575a62e1b0c3694559829a089c104837702c21c4c2ba8227029a08241bb81610ab21c4e07380bd1f5a380416793170d870c6c01d45598cc21ac4113814d06ee0824a2784932db61564ad0906a8ab3198415e85211e9607947b38f8f05da3f4a290ca71152d0dde104814d044e19841ef840d1ede0fdc1bb86b108de02f48548d5f0486081c0b7446f9a2a124a1bbc3771ff90fde8a3841d08790dde79086371ff2157c48b84d30926106cb2783770332313a104c661057a05341138903041209fc23783df081a1484392871f0caa10ecb5d86b11b520fda104c903041215620b0c1612bf515663618903029a089c2ac93eb0dfa0e5c05e89a88d8705347f085588c87197432d872707ea001c36785228c3b13dcb0345798ea2227445188410eda1c448064575892634542ba843d123a5dd47ec4575a0d60dacbbc44938da61b44b608d3487ef124c5718adb15be240447e83f71595148639296df046a26a2237c227050209e40a6846f0ab1124e1ff852088df13dc9f582cb1f7a34544bf8023199a18449c98976872f13dc9f584931a2a3332104c655044e0534237872509ee5b7c63a8209072e030c21545598a420ffcaab452188da2d6a249c4f7040a1842237c46f15c62b7c5658acd2daa2b6a237c3ff1c4a11b630d8b4e87673a4c36b8fbd0da20c5c2a08d150e110e5e121823f02720d0e4d490c2829b) (ReplayFast.packedGroup 6 0x318699e83f68643009c1904c4f88ae126c61d4c4babca463a604cc0919163262433c46326d2219c3334c3fa3ca202c97c446988d233ba3f8c6dd0fe130e632789a7199a017c93e4c2faf7a0d3a616c9e90bbe2e3a4b4c68925f510d6994896908692b162558ac4984b201c9ef4c118f42204c2d885372f6611622f9d6470be64ac23c4c789053530266458ca8835b33fc6fe81ad1b2206cc67941ad9bfa06b466f4bfd8b0234925fbcf2d1e6e12bc68b4845908a085caaf4bf3a38657b40494beb9bae333c2578dd497b301840338d4080bb059c02e4bcf8a821c22439c72110e52f0e2cc84d8976f14dc7bb4baf8a6a437437288b6938f271c3354b41861e196259ec6fd22510b0e35696e7058661fc93e4b398b0a172a58ec3ab0cd504c60988ee3026236847094b19879a59f258bd3292c6a0fd257dc10b27c9271e8fc81e692df599401d82b90ce524be3a3891b12de00ea172c195125e271c1724acd8572538214ec2b705392b2e392947d11b12a669c2851e94ff3acc2478a32925f1d1c49740039c1a000a0a4c39f0291113eb7384a3089e183253dc1392a3129ce013956894e31d2c451876d1d8d0dc62c1837094db193c70043718c9e0dc2528c57d2a9e5502516c64f27d5284e14a8434941f195482f8fb894171ad404797b08d471d1435149f58d623d5a4f2c76b1a2126b682c966693171064138c2710e8a308216cc2d9295125de56f82af15251b667e785608d57195468a80fd0db21aaa4b0d5ef13952576a9287471671192ea7686010c961c4c2b0901a925f0e7cb3849039aba33a2460c5ad2ca5141e9c885069143195424d84f508ad225e27094a890e71c943948afa90b3592c9fb480fa51a059c0af842b1b5d1fb627a96928b3b249c2ce81670b45173e2e78b588fbf2b841ff8b588fb709fc0b047198ac217dc38c47a78dba52a23b2d07f0a450dc627b83708ebf51845c747198c9630a480d8713984a31ac62546c3a64631da359c423041909ae1cd8419255654640138203040e3f24994874519c6195413546a3aa5604dc7cf464993523ccc165457387363ca22accd150da51486a50846481b7263c36b854501b51246bae802a83d70c4419441498b0e05220b8c1932dae05c40f5448da70a1e4c0908524890f125ca6844819372281c4ae446f81822f3a14ec659073a0a7488044278afa404c6c48a330b4110762ee892e882f1ca4533440f883250fa1f7c59b2226168a1d9c0c70d4e558c53d439794f61a9a1bdd56305420dde27a851c86eb13d401d41e383c60774954434382c205342ba4329932215ca191c0a1193a4d6a181c4f50cb65732174c5dd14250b3e2af90bc83331aac26586a282b730441ff8b1c829b081c0ad823c80bf13c47ec404fa9ce430a024c22700920a0413c814d009e105c44e88772d26340cb3a84e10a7a26544b8897305fe0c340cc4049844e01240a6804f018e4aa40af8263265e105c451876d113a5a4c681853d00be26a427a803b062246544b986db06fa41ac7b18711198e2f6a02fcd032d2614f427080c7047e4cbc43b805f040625c44b982ff03334964232405f9a065a4c29e805f23da5ef42b489730d4e039c874405f9a064aa4b4994fb0ec61664bc280c7047e591c0af932f043e30ec2548943098a017c3a48199086e25cc35382971c1106667908d4719223abc6ef8249176d017e78a829b14920e949c8404f844e013c024814d0cc2017c01384332b520664392865b24ea0a820ccc4332b52066202fc903029a089c027828104fe09e40248661059e4fb42d0928d0e4a16040bc80c31732017c1d9851d09e203f418b898f090e0af49db42cf829a089c0278281009208e4167852313521494278856923da0a9a167c04f044e08e40a6827f0092017c8f685250a4614f4a5a41858a7e52d202fd32108ca38943248acd00be3b0c565405f95be19245e3404f844e05340248263265e198402791ed00be103c16791ed216a4fb40c2815f085615d41748ce311fe0bae27a8e7c85d30ba47d687a6859f0534024822700be013c8f68661081e15ec85a8263265e4fb42cd815f08560c8c0c282cf217a149428e8e25046e13c417487431dfa4c8c07e898f0db6413c20382670b720f7c50c42e98d5e3d22167d73f059e08dc1a142cf847e42a41d94185859e023202fc227004e0612027c227029a0124131932f009e017c0138643054215fc27a8c6518750b0e248848c84c7059cafd405f80be012494682a680bf05340c28fc50092089c997816702be00ec02f8efd0856058cb6e841711461db402782630e4215f41618267046e14942a4973f05d222e42638d5085874cbcb33823f2152236c1d9977884c705340c28fc50092089c997816702be00ec02f8efd0856058cb6e841711461db40278c3b0b3627dc1318267046e14942a484d1098a0b0c174c6db0e1e2f6a161cfbf0da5098e86189172ef2236a02fc14d030a0124113932f02ce057c2158163009e198413185991c4a4c8402f80f701f21c24358961c80bf05340248227030a057c0b3932f0856098c0b1804f2cce08fc85483b30a3a13c407e964f00bd098e3a4837109ee0a9a0c2c41708ca38940a68649030a2b7a027c049044e4cbc0a68407009e098c01389f7083a195423790a901e61b4c36d904f2b5d098e0278049044e4cbc0a68f87219a)))) (q (q (ReplayFast.packedGroup 6 0xaa4a8c82112ed61d1c95583190736535420c93e709fa03f407f82911d8a068c141843d06fa049c70c80dd1fba3c8c6a48de104b208ac49540dd8a760ab41528eff1e363c6406e8f1c854b093411582a4855b36dc6eb8ccf17ae3752152c27512561f0c6a08d2105fa5fd2148c74708320f7421b8439078605ec2fd8d6f175e23ea138c07b0c9e19c415292ab063602d4135807b0c9e02e43a3839b162e0c64bb295190832457c15d805b00aa0a4429191fd0a4a09c4a5b86b709a225ac1ee81ad14290a96955831b016a09ac03d864f01721d1c1cd8b172eca5464008924d0522085c6618fb2852310641cd8369087209fc76240b987362c5ca6a951908321bd420783db19e61cac21c826110a64dcc152904a80f709ac955831b073602d458b97652a3210641f083a70d620af4008807b1eba3d7c1ee8437087227d477d810f2476200c3e380b90dea0f6c337826105225a74a5b42919ebe3bec125821f0c8609d414885e91ecd02e6390872d0e8e49ec3a6889d10ca1afc9518c0880f709acbb282bd002202d435892ab06360e6c58b831929aa546420c807b07a20f6c78083dd086e10e438f87470172008409c82ad1e9627fc4b089c8855b1ac48758b991f5a129c2fd8308817349ec15e86b10172085c96280e501f21c241568f4b2386442c04985a10a4a134c2538309ac3a0802156c40314e902e635880b924ea030c25385fb18ea0c2205cc03b0aea2f3c1bb407b84d65d9415e801125560c6c1cd94d52a32106409f807b0e421d1c1e1927b2c9609c405c87db06e901eea8c826b2eca0af400880b50d62142c955831b07362c5c20c83e1074e103c1ee843708720ab47c18f711e0648ec3ff87fd0ef21e0c7ef8dbd23863d2c696880500f631ac11b8e34855b0e9c1568fc11e4e0bb41aa8d0721da37943ba91c31aa6201403d8c6b046e3962156c3a706c20ab412c8410855b0af41d387ff0ffa1f443c1940b06aa3d2c1568f132386374408180af080602b2135d76504d6124ca0d43699be20aea135d51908324aac18d839b016a2c5c3a383db0b9252dc0cb86f504d614e4a6a843708720da4367872b26ea299c14885bd1be2192c12195fb1d261b1a325d6e9079a1ac47a58a9486d34aac18d839b016a2c5c1358539087210dca8c84190e8e0f6c2e494b7032e1bd418c94d506d21cac9ba8a6705221b442de8df103122f3c3638c750c951b1e8e1864b89b20f343254369aa321064955831b073602d458b874707b652dc37a85a529aa5d941d3864f0c8610ac85586b1057a0da48f691eb02ce2fcc38985610b723d2c6da45c9a5560e6c9b985830d9e183229cc41907361b1a135c39b08321bc41358493aed62ab2135d765283502e620c92ab06360e6c05a8b1707ba03d48f99765199a1834ad0914d04e102d6955831907365354bb2951908321d1432a80b9016a0f7437886f3081e30841ea8207229a09fc7a783912b42611c093872b2a92090c2c681c522aa114c9098523079a13640088718816b5d943a28655016a09ac05c92ab06360e6ca6a951908321cac0a38493057a004491c853917a2592c46a868b0872172410b80e50a461dacab989ff1429172691c81470406062468a803b11b202f4a6c82428a731d1415e801107365354a8c84192cf6387429c8189184114e615e80110e8a10e40c494b702da0f6c34e868b0a3a1724bd48ac889271d1432a92ab06360e6ca6a9519083249f48fe868b2eae103c5e894b708723874152cdf119fe004205ac0b904d619543a292ab06360e6ca6a97652a321cac05a8825054a08dc291836b2cc20f341b4436b82ce2362152c16d26ea2ab205ad765283654641cd865504d648e405c92ab063653541018d150502090c05a8a67155909ae27080b90caa1d14a8c81f307365d94395856d04d6506c152889d109e18241e242a5a2761d4450d967b05d109aea8c839b0caa1d14395814725560c6ca6a939100760c64bb282a507223a0c05c8203092626541b5937504d610e46f8801115590dae8348e830b1a0dac15e915f2cc201542718439143253b4300853916d50dae008940306d330b454a836916fe2e3c5d4886b17650da6b918ae0854b4aac74180b90caa1d1418d839b29aa5d94a8c841901ca03a439593912c72412c00382a11abe0a04121826329da18046f8907929c21494a028ebd06d258746fc8f671fa657dcaa84201abee2ed205cc6550e8a0e6ca8c9527040210641ee839b0caa5354955831b2a320844bb5976524720a9468a91fd05060af421e836b0172345a100c7452a32084c1088d230b06562c1cd976b0caa3594bb2841907c20e9c0b6806f11aa10dc21c92390bf605ec36d869d0402429c86e85352f8a571c71642019cda388472b8e470402399c29b8fb09a471d141cd86550e55345e008941a9a13193c67e82c323f91ea63d4945c99ff0f34ad24aa58c9e51f41898f9911fe2a92500cb61140217fc81f4cf387ba19ba674c2a90021337e20587d48cdf0e6c3378bd0929b10cc4a64cd385722622661d0c9249a556c2804cbf85720adc01d4a2399a601f2174c2e9144532e613d94cc87fb23fc1fe4ca985323422653c1ab2eb1322e033809d0a6244621aac35505da502a1c2c10f066e0e12643c2891a0e0bb4bb14c75848608fc09c96e898d709bc9624c658b7206722b9d1f50ae5) (q (ReplayFast.packedGroup 6 0x4ee0578e2f01ca039c07488e31b6e0474690850f0af21de477b81a7036a3a447be86bf03023dda057c0e501ce03a44718db7023a348401f850f0e461ca42bc80151ef6038409d86c7015e0a64524843f05820aec33083271eea144c90e96f508e902be07280e701d2238c6db811d1a4200fc0918f6d002a3dec2bc80ff191e3d1c77a83370eee1e0c2e480ae8d8f048c7b680e501ce03a44718db7023a34842bc80151ef6016c6478f471eea3bd419b915124391afe0a085b9070d1a9e022892a8d27283477243cb8a1e1c9c391872901ce0c9c19683cb1ed518862198f728ab716947a8450f802a3dec07486331efa06047bb8f7f0996143c4b484a517ba420a287c4cb0b6e16cc672418181ca039c07480151ef618dc77f88e31b6e17240c08f7901ca039c07480151ef618dc77f88e31b6e025c08e8d2100c2048c7b6852d0af2143c1938337065a3d1c7b58b8b24c63e0435d83590e1a3a3488786250dee20f2287c0e501ce03a400a8f7b0c6e3bfc4718db7023a348401f806102463db4296857901fe21f43c2878b222e1de441f8ef50ab60dfc88886210d25060600a8f7b0c6e3bfc0918f6d01ca039c07488e31b6e0474690852d0af2111c28786a703021e143c09117100e5abc30b84e68d4f00547bd850f0af203fc0738327066e0cb47a38f6b24c61aec2748829100e1de441b8ef50702156a349cf511ee919bea848ef48c9714347ba45c98a263dd22bccf75002a3dec25c8d21023a14d631b8efe870b3dec7bb84ab1ee903760e78e90802b03fc08d81211b6e348401f8385002a01f447980dd1f02049c7b681211a42046c6db8385002a42e4a84803f01fe01f425486890d6d005606e8f810242046c6db80e901ce1dd44038015095223cc7ba8f7f0d124eb494a8705087e3de435d85110a6613a219cd3311fbe0c9c1968f4717163daa00ac015024a0ace7be80758c6a3bfa00ac0150a6a3de200ac1271eda046c6db81251dfe048469080dd1f020e1412683391c5e01d426285c91d221ddc3cc87750f4200fc07480e1089a41fc94a93ad211a16942d986932bea060c09d801514923d1c19b82b28a6b049477f824d01fe049c7b6811b1b6e04846908385067238bc3bd87c50eea0184072847f06ae0d4c7b98f6b04ea087c1118ee502724c0a19cc7770f060ce491e40759eee0e140728bb70eea204c2bc85a518223a440e28074870b0484690811b1b6e00fc04b81251dfe049c7b680e5034606dc61381b11efa38bc03a81370b4a16e42da85bb1eee2edc1268535070a1dd44098579a3d23dd229ac1211a42049477f81b71efa309c07281a3036238bc03a85b911e50e160308121024e03fc070807f2a12323c2688a4916d610fc1bf876881bb14d47be81271eda0d6436d81211a42018408d8db7012e049477f80ff01ca14ec12687bb10c2445c3bc87bf1efe134406e88f30af20e14717822b04e90e160928eff049a046c6db80970242348429d80ff024e3db41ac85351efa3dd403087bb0ef23dfc26880e50db6445c06e88f30af20e14070805b0b923a4433785a50b6616dc45a829b025600ec226864a8cdf5efc83f864b9ef248c419390c88b9303a407285b9038a479a2bcc121024a03a407281a3184e16e48f340dd9a423bfc77b81a3184e06c471780750b4a16e406e8f768a6b3dd40938f6d06b204846908061023636dc01f8097024a3bfc07f84bb0fa61dd429d824d10c114261f88f6a870b025c690806110c21f9c7b68c8f070a3d1a229ceff1a42309c0d891a71c5d062e0c5926885b3190406385250a920b621ecc4390479092e140808883d713dc61f41e3818e26a20e1d44f004d06861a78349018207aa079c535214e22dc65191408163246c1ec404f818e172432585090af20ae415b96931a0614f4058827f050209e44b880fd12e60c2c027824101e600dc22993ab128652d2079c5c90c9615e415c82b70076264489c404f809e5e1c78840b18af2142468196930a7a0adc15c864b0b92031c9548773027235ec65f978701624b6c9d589f312865c0c86140b1818e15e432592a90ee604e465f978705720adc2e485092d2635ec681910d0a7a19a405889a712860b3c079897104c210dc0f740f3889a4aa43b98973135e10f48a681c328761d2439583f32f2102c6bc29693089a1dcc6bd92a90272340c29e80c7043e142c19386b70cde25cc74185692e7e03fca5f80f307e615cc21e8e1d03425bb40f18c292e8633646b78097016232143c08c350a76352c5fb824b10c119be1c785688af3192c2e486a71d4e10ec9548773027215e43ed8b0e8af34aa43b980c70af2533c1058b188a13192c28486728c970294b4945099b8225bc28492a902721dca284c509087625ca284cdc112de0ae4b3285c90c9603ecb4989910a11192e4a694c08b931724954877302720f34bc087ed197d172621d828104f225cc1869693132a340a253c2f119cd124eb278dac8913499418987271c01103e35890008787245468a430991ae2d7a156c4430a2222147c580ac854b3eec10d429180465c62138c09b23ed09ae03d80268013180400440dda3d212247f486771ee902e614080fc80f709ac955831b073602d458b976500f6198432780b90e421cb43a3874d1a12228c3ec82712ed649ec06780110576016c02a954f007a47f435b84a90c1a) (ReplayFast.packedGroup 6 0x348403080af1ef63dd403f8eff048a096c12f825d1dca3dcc7488099034e38bc21d87e91eda142c28d810b06ae3de422185330f1e2212057c0af0346470c0d28f7700fe3bfc00a81a303660a1412e8e910b62096c772809904be3dcc122908f1a5214ac03380af0a92348467c810d034e38bc3f4843b0a163db474683571f0244643849117039106ce0d28f770a56019c057854900fe3bfc0d1821f047208d47178ee5025e06cc6908cf9021a069c0da8e911efa09741298f75088210cc7b981b7090616940cf88730cc506de04c8815222e1ed488c92f503f60d447c0860711c615147bc41b3a1f602ba0d2c0af0346470c057854900fe3bfc0d18015034a38bc11c8057036e06cc226929520fe150c3a1828504b64c3c32a9714836f02bc03f8eff034a38bc11c81a3002a31a469081b1035d06ce28e87e8834b34847ba807f1dfe068c0d381b51d223df412e85b9034a06c62658f7e834b592c772819f10e612e483f8b611ef218543038c3c815f02bc7ba416b820e450c05640af8346005405784a90972024c69040af815e01fc0a1c43b1dfd02be0578d211b6e3db40d8880d015e34847b68db703621de477a82f3191e19bc88b80610a26012c04b8549034a007c01780a51ef2147c0a18443131a05ac2398f770bbe132c7be41b18a261e14414883b10fa3f7c7d58327065a3d1c7c08f6b052e2e2c1b9831f1ef21aecc3a41a59eda348403085130096025c03f8eff0346445c3bc8ef50cde323c17981431c5e016c0d2816b1eee06c49c685bd0b724eaa0d8c0611d2206bc26582571d1a3e044218969087e16142db84750cc20fda0b5ce2f00fe3bfc0d184410a5612140158f5108ea1cf42c785a50c7e05ac9c6929f04663a444378ee5049e3a3475c41a59c5e018401b812b026e04e474881af1dca093c7468f8110863ddc220852b090a3d4423a873d0b8e31f475c414380fe3bfc0da81a71efa3a440d28f7709961afc2dc8387006e050c84184a2834b11047a884750b4a1984a1a8386815f36dc0578f7e8303087c112868f1dc905be1c38e90815f068c00a809309ae133c7be917d1eed01fe0d1801500fe34840578e91034a4624717413b8a262ae2057c07f1a42068c0578e2f036602c67be80b109a6048a075d1c31b6d02c600a8092815f01fc6908015011501fe13481a300e206c40db8c271c5e3df409b80af00fe16e4632819b0d4603e425284c5024501fe057807104d206dc7be81b11c5e309c09b810903463ddc0c08ee500fe02c40b6858f27ee3dd44798045088205a42d680571b6e088c1568ab90a263de4285888f1ef502c6132821f01ee03ac1268137021202c40ce91f32c4a11f2058c07111e63dd47b98ee5176e3ddc09b80610b4a16d42dd80b11b6e015c0b78555264661c203fc18100e209a40db8f7d176e3ddc05781b11c5e309c09b810903460054229819b0e8e16942da9613027636dc04f80571336260caed85ef1eea23cc02291e9103a1dfc03f83f7141504ee7728bb71eee09340848223007e04dc0cd85a50132018400a82511eea47a41568815222e04ec7bc418180e209a40db8f7d176e02bc12681b11c5e309c09b81090346005413096472c9634340fe8db704de06020fec0a102e608dc06b8423270e1f8a0c0d64b0b4a3ddc01f81811ef209447ba96af0a224f6a0c0c0972c9616941308061002a09447ba91e9102a445c09dc7832232478c1a889951ef502be0388269036e3df412681b11c5e309c09b810900c2068c00a87290e461c9c0578db7012e00fc0fe83a7078e0e6c1ce8f731eea09441518f77176e060409d8ee50142087491382612c9648a410f8a07132a169418e8a491ef60cc48c5413b807e09340848223055a04ec7bc418181ee0d4403791190b4a445c8f4413b9ee600fc0308181063a3dac84a813a863b025c18e878d064e3e0405583650f990a8e09b85b90336592c0758ee504460ab47bc844d2dce41fc52481991e8e1e340788f6a84a33dd401f8071095223cc25c85b920fe3dec8f0964b1ef216b4772821f055907f60578db700e209a40db8f7d049a06c47178c27026e04240d184532352591cb6e8c6501ee3b942d28f77176e088c47981819eea02c67b9803f012e018400a91e9102a445c3c1911901560d5c19383911ed902be393872300e209a40db8f7d049a06c47178c27026e042403081a300ae02bc13282611dca02c4b6e8c65030242646f984450ce217bc47983ea83032edc7bb85a501323dcc07c80f700ae027c3938729043e05bc151803b087e23cc241911722320d5c1b28f6d1f024c241a0831f0d9a0c0c3008c4f0e1105be7bb8f6b0ece60e400b911711e6120a058c2611dca02641328f7301ee015c04f824d026e0e9c1cd839d1236065c0b4843f043e3f2c0588f6b212a0fa409d8c050c0e3de42268f77176e23cc3b4413b87d2026431383e9013207f412887b90c5d02c6134831d068210f2057c057013e1c9c3918c27026e068c229806f078e0e6c1ce80b10b4a16e47b9817302d205bc21f8f77176e3b94457809911e6120c88b983922323dac1b2878d1f0100560578eff002a048e31b8f7a815f143c07480e501ce238c0918db71eda02bc717813b0f6e0604193832d07963dac772825305460c74112812f2399060609d878501ca039c07488e31b6e00547bd921d1ee9))) (q (ReplayFast.packedGroup 6 0x6bc285851b1b6e012c0fc8d210992022c7bb8e9101aa02b4608878081ab020c099800d095200fc10f81af0a1602bc28d8db71eea012c0fc8d2109923ddc3b18f7d002a022c74885ab01aa040c9d88eff103208cc84380f083f33bdc0809202835f04cc0db80ae81af522c3af403f815e04cc00a803f0a361f8a01fc133010606bc0418db7026602bc29e80d7010612a40068133015e14f401f80150ace142c99883271919035e2548db7001a3bdc3bb8783002a3d1c2b3850b26623f7c19383311eda451c47740af8266020c0fe8f7f002a035c0458d211ef204cc04184a9001a131c7bb81f91b6e169c05741f983f208e403a41f980ae00fc8b880d79ef23dd409980830952003400a8e911efe134426384d51efa3ddc69085ab008a07e405796af1b6e206440e87e3210e1dfc2858bc10fa645147728eff0c06096c06b40819a4200340408ef72bea5ec488e8db683f33dd402280830952003410f8e8b1b6e08e411b8eff1dca1a6c3e9418390261e842418017030504ce09981d384463df2099c08303f204cc0e28e9103ae3bfc7bd81db1a4216c450841339ef614d47bd8f750266074c6904133807e05b4006821f0472481c6db40839eea091401f860103b6348402290711dfe04240e28e910bee16942e6814b001a020c03e87750eee1e843e49015110e005c09982470cc24f9423b850b0b2a15844238f7b114a411c3894083848a3dd400a808311e609461a38f7a848f1ae47bf42459efa00fca2e407f820609d201fc07f1efa00fc111c6331ef506fe7a8804b0a26124203fc03f1ef6163c00a8f75037e17d403f850b0446462469042238106003402297590eee1f2401581f983623dda0dfc03f1ef600340fc850b037e17c44fc41f9807e3dec7ba80830b1e00340fc85f103b6348402297590eee1f2401584731eee110c83f8f7883f300fc7bd8f750106163c00680152d0a348402297590eea1ddc3d087c9005611cc7bb801708863de483f8a030b4a16e431281831d21020e00a84ab09723ddc0418d2080ff01fc01f8f7b001a17d42f78a050aa6285a03fcf75007e3dec2c7800d0b4a06fc25481b11eee11040fc82231a42011403f9758844717d400a918883f33dd42fa84a9002a144c6db87e900ae1f8c77f821f046e3b940fc90eb1a4107e6123800d0d4d06fe7ba803f1ef6163c0068015037e3ddc041907f1a423de425c804503935d64286844300fd06fe7ba803f1ef6163c00a84ab088217fc0b181c503ae076c3f18e911dfe34846db8045194e144c03fd3d50eed00fe01f85611eea06fc7bc8443007e163c0068015095207247be807f02c61f8c6db804b0a2211cc404881110261dfc77b8d21099207047bb8cc11d2101fe03f81c9837e17d42f7926d036906fe01f81b7802a06920dac00d1429069629e8566827b12d405740f197823b92057d7671ded00fe285803f01e2075c0578efe81e300fc0b1850b0b1e3df44938f7521ee166c94c80f1095206d4264813d1a4201147be800d1d222da40f788251dca16a45e087a30f561f2442581a508f106d67be89271eea00fc87b80f10952166c0b1850b0b1e00347bb8441027a3a445b485ab182220244248471034b089c2f6413d837e01d2078d1e11eee12b42d38b60807f142c01f8eff015e3dd42cd87210e5215ec09e8873033a3a4407881a5035f06cc69041a589523df4285858f008a1f4c3ba87770f421f2423980170b52221a078cf7d001a5e946158f77075a27f2057c58f002a1d8c6908f75021202bc078834711e503c608480af008a003403e87750eee1e843e4802b08e63ddc21f80170a7e127c2d285b9110e3a42057c045001a12a4262807d1eee1ddc3e4802a807f00fc0e4807fa3da003494c8a14807f52d429e8e43211d00360d1807f1dfe02bc7bd81a51a4206dc7be81af036a38bc9c690e30e8e0034a76857b2d8652d2006c015034601fc77f80af1ef600346db81a51a4206dc0d7825d1efa06d471780f11eda4e3409b8285043e08cc772803f1ee607e47b5897f23da3e0496d8f47191e0ef201fc07f1dfe069469081b71efa06d47178015034606bc12e828504663b9410f90e3001a36dc01f8101015e3dec20f89951ef20ab47ba40f180fe3bfc0d28d21036e06bc7be81b51c5e4e348718747026e09740068db7020202bc7bd81a3002a0a14217821f04663dcc8f98ee52d8623bc7b591ed01e24b6c7a341b7815e3dec0e4807f1dfe00540d180af1ef606dcb9f8284836f02bc7bd800d1b6e0694690803f0202005410f81b70ad2158407d85270a7e14f42a0850b1eee3de405684470f02201c2748f7f0d7623d4190804f0d7106de05781c91ef506960578f7b0346485c03f8eff034a074c71741a982da05a409e859a834b02bc7bd81a3029601fc77f8f7d03523a4483a85a3001a090409f96472c9614e40bc94ed0b0613244bc400d815e3dec03f8eff0346069411c8e2f036e142c061851b1ef23dd4221800d1a424ea483d84a909923df47bb8531143a202440985d9090500360578f7b036e146c7bc850b00fe3bfc0d282351dca08e4717812f043e094c219843b1ee63db4299860706ae042c00641b7815e3dec2b080af1ef601fc77f81a5047238bc0db8d21036a07f67be81c989a23dfa0dbc0af1ef6068c9d481b389aa3dfa0d2c07f1dfe068c00a828521f6) (q (ReplayFast.packedGroup 6 0x20469080eb025604cc7bb88f302ad04ce1a880150a7e16e48f084a5006648247bf8f730d120d947c0412b9a423dd4134803f1c5e00347be81f10b2212ec2d189fa81d700fc7178f75009a018c7bc8533001a12a403e8775102647a47bb84c5078d020604084d3078d02060658e9101d63db41a88f7500c600fc7178133025604bc77280a104c20204448821d1eee48a45b0819b095a073c7be413381963a440758f6d02663dac1af8f631f0104ce0658e9101d63db41a88f75007e38bc00680a31ec63e041b28f7304ca22447bb816f02663df40e7814282df00fc717821f04565dec6db40eb802a0d5c1a983591ee63dac7c080a32381032e7ba803f1c5e5a3c0658d2104be36dc9c2803f1c5e04b40318f790a66003425484c9027e3dda065d0870ef6034c01f8e2f1eea0134006801500e201f447984a9068d0206050801506a203f42a08f8106ca0d7c2848f7280eb040c0848ee91b6d018e04080cb1b6e018c77f803f1c5e08ac09d8f75009a01d400681b70a16091469088f303f102060318eff019636dc01f8e2f0456020409d40cb8196146c7bd80630a69032e0318eff036e048a031c01500c636dc0e980751ef603ac0658f77036241fa065c00d1eea060469097590efe20fc3ba88130ef2043403080eb00c636dc03a841502de3a441c380cb04ba0084772809904a614ac7ba80a5002a44641a880fd0a8a3e0413886e906b23dac5628f6d0a164c1a0b7c07501d605bc0068f7503023484bac87750f4211620b7c03f1c5e04ac096816e8303018c6db807503c2470a075cf7500ea00340c087752eb234840f080ea830316947ba807510261e847a8831d1eed03ae075806380ea00fc717806303c206bc0c0813a80c7018c2d280a7012e01d401f8e2f001a00546908101034a089477281fb0a8611342dc80891d220d440968257102e14ec7c088431efd07ee69085a51eea00fc0068f7711e6288c3ba8813176e47a20d2cd21020200fc7178f75009a003400a813b0a7a069447981f90a16159a0d2c13b00c600fc7178f75009a01d46ad850b015a48fc18e406380ea00fc71780631dca089409d81af034a12a483f88f2834b00fc03a8e2f00c63b94112813b035e34847ba804d001a07e428581a4835f078490b4063812e01d401f8e2f001a032c748812d04ae018c4b5835101023ddc5db85b1102e04040828d211eda07840a1cfa31efd02060d7807480c701d40658e9104ae00fc717812d00c6025c7ba804d001a00547bd813b020e087c0a1852d1eee150c83f8089095213342658351219e02020a1c4ab0a5604fe22c85b10f5620748f440cb827e0e1a03acf750196087c19c844d0a86050c03a8ee504a600fc717812f046236dc7be800d23a61e6c3d087b31cd607ec74886030a02146c7bd8639063d032e1188db7028601447be80150196146c1114339846236dc0a180511efa00fc71780151eee169c19c80cb0a16146c7bd8f751ea25d7450e43399efa3ddc01f8e2f00ea3b94097800d043e04cc7ba4143846236dc270801502863dec0e9c53d03a50c7e8df8efe8567133c7bf41d38a36159a03ac07503a50ab621d8f6c82873484086831e80eb08c46db84e10a3601d410f8a2f1a420c7c085810902863db203ac2ad007e4a4c00a82311b6e146c7be8e2f00ea54547ba80110b22296a03ac2311b6e01d47be42ad846236dc7be92a500eb08d403a42318566138419c8231055a13241de42ad84623dd42a18f7d007e38bc7bd813b0a26087c1128ee520ea3a44083852d0b520ab20a3c44d0a8641fc846814722ce085a0a3c44d0a86423483f81470b8908c67ba8f771efa08c41f48e91007e0f2c71743e99efa00fc717800d002a09740e3808d0042066c7ba92832f4508c60d98230879739ac8448e32846300fc717823102750f1e31a8f7c877b00542a1856886733484080831e8663131c7bf41af898a41fc18e87a30f06150c262801516f606bca5a8efe863f3df47bc831f04450c8601f8e2f04ba09843498efe863f3df469080150a7a159c29e803f1c5e010400680150a16146c6db8f75097601f40fc87750eee087c11582250ff61e843c18eff1dca39ac0448e9106a210ec21992271eda3dcc1f0833904b2104c3aa8f8082af5d9c03e413b9ef600fc7178047001a3dd490391e31a421e1488b879f02ae12dc09d41579ef63dd48f187850f3e445c00692071a4200fc7178047002e04ee7be8157007e38bc096812f1d223b940e792d92c96156c7bb4017a3c61e143cf81070b22474c00b813a82d714ac28984ab02d50c7601f8e2f001a16942dc97711d210ab604b803f1c5e003400a812d04ae205cb1f83510f4602243c194111dfd069601f8e2f1dca0894690800d002a3dd490381a51ef50a8e00a91dd2d49097e01f8e2f025a08ac023800d2d1e1e8c3ce8156848b142c01f8e2f0a3606bc7ba8db70f0a1e0c04b81030f4a097c772824525b260cc74885a52d1d097e01f8e2f001a04bc3be861717823a440e79216848f5a3c74842459eee019c01f8e2f001a00545db824d01e2456cb1f83511d2209844ca41af807e38bc285851b282236da099ce3328b2474a078c5a50b620354b258e9081bb04b422c40d58b4e16c406e8f7c815f13340f08092811754540084083899a073c8f3403f801a005404184a902663dd4057803f043e) (ReplayFast.packedGroup 6 0x2b7c7018a570c364bb45d34029a276229442f88a310421f6406880d51762045c1548b7d1296253c48883271526187c5cd91ed216a40145b585611d6a279c311854f2b7201e41398625098209a401484c305f20bf423d842d1a9e0d841c440eb934e2daa06ad48901a22df485a89e70bd21d4444e88a310ca20bc41091ed16d60cec5e340d181d6034406a8bc681d72f1c30d89f7174d034e79894ea81a325446fb946f178e0344552807b01a5034689d889d10ee11940758bb92a3a186c27080d081d751bc2328a4b113a100c56f887712a203ac5d8804908324aac1cd82ff061e49642708523018a2e6446c88d31e5103ae525840315be25446e794cf134e1934a0193f900b62b2c62680eb0d2e1d0c3468a331736115c30b84f3174d03ae02d8c6d02d217c452b40d5a276227443b886508ca03545d8934f1d2a25da06ac04f1221034e0248bb081a349b45d340cb8dbe4c02059c057027208dc0b440b1859a0032057c4652a8a2712056c3ff13a9022e2b888bc81031cc479c867a80fb4bac33b89651035005600a8ac080eb03041a54071887a365c9c6836e80c7354c6788f2680a3591cae9860e80832a241578ad4807f3f5c6b882f31ed1005637286df157d00367ba803f1c5e01c47be8591001a01d469080631ef2014400a8041095207241988f7a80e300540d88050802b01d46908051002a3dd403884b904a101c603e8f7500ea3484028800d002a01c418e90870ef65d6412840719eea01440318f79002a01c4285850d23ba3dea038c07d001a00fc9418e2f1eea3df42c889fb00ea07b40c697c900c63de429984431a4201040388eff08e6202440888070efe139c4428ef70c063b940ea8db680fb01f47bd8081002a15a203ec0631ef23dd403a8d21001a01f2040cf7500ea348402880631ef2003429f8f7b00fb12e4bac8b610eea185c612407580a20acc01f8e2f1eea018c7bc80751ef6143403e8f7d0b2212dc0408a991839020603e803f0b4501f602880711dfe0054057407580c60144264853f00e23bfc00a91dd23b6148a028c0711dfe3ddc028807d00ea02040d983e88103071c90b40759a4223cc01f8e2f00ea018c7bc8f7700e23bfc00696af103a1dfc68d810b055901f61c2807d00e23bfc10f813b1b6e3dec028808b021a0202045c0631ef201d47bb96af103a1dfc03e80711dfe087c09d8db700a200fc717800d1a3602068df8d2080fb01d40388eff00a209740318f791eee111c01f8e2f001a005483a82851a42072c0208f7d027a12d46db96af115620643e48f750fee28742c8850b011617b203acf77019601d40388eff00a2097400a81cb050901d62d280711dfe014412e827f033e592c439860f036901467bb8e910b6201d4028803f1c5e3a4409680631ef23ddc223853100ce01c477f809d01025abc03e87a3104e1e0c66e84e90c061aec3038ee50162087c11a8db7008e02b408280b30eba3db41938287060256647b540b180e23bfc12d84a9007e38bc10b802125823df41e58f7481070fc4b1d407d9d2200fc71780711dfe003403e4081807e38bc0388eff001a2064843807daeb6188203ace911eee018c7bc803f1c5e0034690804100ea020403e96ae810301d401f8e2f1a4201040288e91025a018c7bc8f77088e14c403380711dfe02740068cf9096a3df47bf87e11f02095c22c801b0f461eac1438827103a13a424586bb11ea1bbc40b810b02023db46db83412b3101d6b528e9080a300fc7178e91025a018c7bc8f770a62003428580751ef63dd42888db700a223cc09f407d90322074843877f01a258fa028c03f1c5e04b40318f790a6201c477f800d00a228bc224907b043e3b947be824f095a16ac8e981830f3501d6031864b1ef101c6091824d00c63de401f8e2f001a3dd40268071078e01d425484d3098a34847bb810900fa1de46454075878e01c47ba80631ef200fc71780d5010201d46db81030a2250443c287810f06185c3d2847f01d65a3c0308f771d22348429f831d04c2020a03ac0d5078e01c412680631ef200fc71780f11eee01d464580b10f4a034c47940b180e200fc7178f75009a09340318f79001a01d464591170ef202c2040c08100e2018c7bc8f75088600fc717804d0a66093400680f11eee01d464580eb222e1de441384e708c202c603e96af01623482078c015068d03ae03880631ef214cc126809d00ce01d48ad40d581020f1c0318f791eea110c01f8e2f001a3b943038e2b0f6e1ef43d2882d110a142c28884611b6e2834690922b1d220a8c5e04081807e38bc7ba804d00c63de400680d51dca04bc11086070102056206ac3c700e2018c7bc8f75088600fc717804d0a66093404e80150ac215a4285853f1eee019c03a911922b61e94406878308e650444798db701a748ac0788246810346b47154071802a02042d280711a42034c05897291eed02c62d380d50161034e26484d31eee032e2d38f7c80e3020403883311eee169c0fe407180e202042d28063019623cc7bf853f094a1a243468f81247223a41b2835f1ee60c547b540cb80e204ac04085a506a200fc7ba8269002a034c7bb853f23c200cc07e80cb03ce594c2fc40d3801a034c1a880631ef214cc9178675179e3e043748b6a8197018c7bc82612d8e0c82040c0d3007e38bc7ba804d00c63de400680cb1d22))))) (q (q (q (ReplayFast.packedGroup 6 0x1f61b1807c830b193c3698a6d1f5a124a022c691286100ae500832127da00ac9b88d7080570c84500857b0b3616942c79023005640f42858045205e16e476c801903563d1421c9000808b11040df8f511bf620549d487c91ae20114239402ba0462804190858f003215849f697a51ae20614015902e830b0c849f697a51ae215ec2cd85b91db206ac0c28f448057011428585a500562024409853723d10c8630094ed207d0c7e6e78f9d00b60fba18ec04f057d0c56205946c82a32a1c0a88a24860b0c3c95541fbaf0207ea0dfc4ab037d04fea6a813e831726640c543018af6228216cc07b12b90ace04f8322855f1934769419b80f654920a0c14103350ab6b3a8ef0854759d44d5428f87ba308a142cbe50e7d09c605a8bc4800b1bf400242658e862aa2130c9930c01097e2548c5484af068c6ca425389523d22128c5e7097d093e2e9856e848f0ca4b144245876253b211ec6550d9508d617887ea846301ec2d7407780ee0cca0b5c04b02d508beab1857481172104427808a844b29249f6422389ee44c465793a6843b03ec28041fd85e200320fdc0f1079907e632782cb22be26a20f6cdc112dd079e2118e6883ab09fc4d6823c83a74c8c1a641c98dca56020dac5512082118c4d08518836717d400c41a599d24d3a056c557045a3c1200cc9e7016227a405689e1003206940da41b18afa183c946954f29c9069605689e10162279c0d981a4816302c40e489e0816302c420689e8816327ac4f4872f003227644f388c50e9602c44e58403074502c64f589e90e5e279c3a588a30eda00644ec81b113ae02c40d7d5c908c902c6451876d13d2279c0d789f106264aac4d380b0836327ac397801913b2279c2a881b101c6032c7fd86db08ca44fc4f84019ade227a405689e113ce142c00c95b713ae27ac2ab80cb0c361194b4e89de816302c44f141c993d202b64f380ad139627ac0e48e7908c902b619380ad13d507264f389eb118a02b489d889d114621944178821036e27544f884010c36277c0f189d90f0e0cec1d189db13ae47b499040af935215f494680b32dbd02b64f4872f139602bc4f489cb009201ec05641b780f60122058c9d30cea27a402489e1022e50c405889c4834b27647fd89f1036e069423241b7aeca44fc4e986db060a4d520d2c1b70df6223444f90490ea206944eb41b78dbe27aa0dac1b5043e277439989d9118a4c841d1874a836b277408b89bf0c2e277caa7928d080205a4a8589d4836706c48f689d6835f06c44eb89d9043e232446288a510be06bc77c41b193b212a410f88c50f520e8c3a8401993b2269c4f18731035e1d2c451876d138a29c423283cd0032013c4e595792a0e1b6c2a4964d225100664ec81af134e278c3988a7108ca0f34154864f138a12a433082bf13be00648f6861713b900664ef87310e9626fc20189cb114621a43ec889d109e210444d88c9118a276c2768571216201340a785c700321c6c22084430cf2495436d81f524ce42da00cc019051e1b2457d82f4835f4c840d2d1ed0819067e018801f1db906761dc83de83370ee40ce418d80b65c7a0c1c39b17a9060683683e482f703b4077870a82df43248ae942e82af43242804143a44a592a09fc91d07e904f687b88c082770d3c1a480c5061e00ea099c17b1ca104ae36f82d8824744d41a5410dadba574c2d040eb8cd659d41d540d18206041478940b187be02c205ad5b100530344085846500522e345be80b50bba2a4c3a8889d1146226c420887710d241340868b5701d62e6c0548b6b134e2ee40958bc681d72f1c0868b5700522e342ee810b0ea2226c82688a310d2227443b8a9308ca04ac5dc92ed016a00a45c685dd01a21d44452885f113a20bc5be8a4b024603aa095d2ad0dda5652091c4610a9e3ac4adc410d80522e342ee810b016a034408b89110ea2227443b8951056e0ae42c5846507c251bc6d38cbf178e187c5cd922909c2540ca8e8bb9134e23446589790821702d4068811712a2042c15b82b901e20ca4a37410ba9122b7c2c18e0324f237da078c64f05a20adc15c978309fe00ea068c0b512a2034406a8a4b178e100c56f861f173603c4108929c81e303c494e41018616106c1fc40f1842603c4185838d0692404c65f40f1842604040789013131232fc218913506910406a8c92ab0832084c108830b01e2404c4c440f1804a0314a3e896f1dae193435b40d5809e070a068d46f016a013c70240b5a91202d45dc80d1176200a45c6878716fa0124a8f889b209a227443b88650c7e11949a782a912223a1ca37839b255a2f1a068cbb100522e343c380d516f902d60148b8d0bba2ec44a880490f0e1d445be889d10ee02d4068846716d6125c06a84650c822444743946f25562f1c1858aa11c22361448b8e4e81ab2f1c30d969d174d03460148b8d0bba20c45d840b5976200a45c685dd0ea2227443282a9269e11945e38655176200a45c6878716fa17743a8889d10ca0aa49a784650c922a82014c95101a200a400882a901aa2ec438a952f177251bc05a92ab03ee50d4232829700761904555805b10f22a745cd40d581aa2dac8f6948881ab03445be85e5005203543a8889d105e15ac2a78a4b28de08bc28b84e124da37a418991e481ab37dc014c0d101aa2ec408b8bc7005203c415b82b90c360ca45d340f1978e) (q (ReplayFast.packedGroup 6 0x44d421e4195a3da1adc0b98d4283071c0468c801882f7049c36c4123824610f20b9d0b5007e0f7a007d0b5007e0f7c9f6815f0142059c2158237216a00fcb2391ed0af605cc1a586d7069a263c1c6800f0b861a5c14d826482e74fb40af80a102ce10ac11991ed007e44d4188843d077a0cfc2b083cd071105c667a834882d325ec53e83f8829332f438083df081d050e8b0834e827b00e4070c65d06220e1a041c03b11fe5d2203cc109021e34ea021d0f70056010c0dc937514124fb201fc747007e15ec14d802b079d00fe87b91ed0af600fc2d040698e8e06540a4808307b500fe015804303721d1c2bd803f00d2008c0128057069a59f4aae865f00f2613c52a83da80f300fc3a38d9880d300fc9a2802b008606e43a3857b06de4dd40348079218200ec32f813905c21a140709285276a10dc1a440e1877600642198c9080f300fc3a3804307b64dd421696a080d3010c9ba803f0072195c03c96a10e8e010c034407980864dd432b8039084100fe01f819503721d1c2bd80e100f2424c73f816880f301e445f40e1807e03840ca813d02d2050c008856106c1050e02b834f032e4d1402181b91cfe4e1cbc681e6827b010c9ba8195005606e43a3857b077e44b40c193b307ea4a640a193230b72544474186a4807f03840ca93450056010c0dc857b0b36059c2dc813d02e23ca4b49803f04be0d0201fc36f0ac20bdc3808c49086e00fa0b8c04303721d1c0b880c70a0d05c60ca802b03721d1c2bd834d069e0d9caae8573061e544209ec167032e0654015804303721d1c2bd8d65043239dc30693f72a2205cc0e940e18d7200ae021937523da038401594e080d3108403440e1832617c483b402b80864dd4070813d00564fb209ed35d075500ae07091ed0eb6010c9ba86690af631cc0dc8747240210dc21683db0e024c7499480e701f615a46d68253189200aa070d1ed0e8e010c2bd8c7307ae06549ba86530ca206e435b8acd125e0abc6c7934b133a05ec8b2407980461b0a021c0430e4e47b433586b70cea51f40708091070a04f41cf81b90b4a05c499782451e7e126c1a384e106ca0ec41dc87130ac20e6c232801916da09c454a8b5916fe01e450c88571ab20ed41f18d4e8773119401483b7ab6a032a1d8c56117921d44451876d16de28643608465003200a41dc83b7076a09cc14f85d500d63a2425943658a0a151411c417180861c9ca3e80e1073e15eca7440e1a3da1c9c021866b28fa04f475985f10d6e126c48d80e107ba05c2021d1ed070a0e7c3a3857b0b42318400883b1070a0f1c2bd85a1073e1d1c63090b51d6a087c09e81b906ca0ee42b086b90e260bdc79e8f651ad2010c76843b1870a0f1c09e932f073a0e7c2bd85a102ce00ec3a38c610372126c35a80110ac21c4c65e870120790e161cf839d073606e41d88384878f15ec1e3839d079f553416043c7873606e41ce857b117e16821d8d675076243dc9f6803b02d21134b4943859d6604f41cf839d07361c9c0dc857b2cea0ec49f6803b02d2596c3b984f307090d962b086b91f2a0d941a0435f83ee59f209ec1b907360e7409e835f076315ec06285a100b659f21b2cc4728550d7e1b2813c86831abc7554239873a0e7c01d849b0d42270472f413d827a246c21d935a827b04f42bd85a1087210ec1ce803323da10cc1cd872703721d1c2bd8239243e0d2cb59947301f60f44a5a8d03068215ec94e8505115e17021a0c57b236906e63a3857b06be1c9c1ce839f27da052c1d883bd078e029401d844d09f63acc9d591ed0b9a0d04134908b2302172c0ba83b9143200640dc87b1114e1d445b6434186820ec41af839d073e0f1c9f680a50076113475981690af613fc1c28727047e0d141e783d3119d0f3e3a383cf0b950f4e1dc843c868315ec1d8835f073e4fb41ce83c7014a00ec2268eb302d247b427f838509f61c9c1de8747079a0f4c369830d06820ee42e5434186820d3c05d874101f90d061a08c9c87a71b342b08349071300441c443c787620d7c1ce839f0e4e1b5c051803b2cb6126424d8cc8877b0dd436b80a3007643dcb4985ac86eb02941ba43b1a7da016c02b83b123da148c29284f1185d0ec61af836587364fb402d816706c90e2638984370d723fe21c3c6d319b61b5a1c2c39f073631bc861436fa752409404643658022173a1b0c7131ff10d7e9f693750cb6193c32e8ce30e8e15ec1b0835f086e10c4630842107a50d7e2bd935b146615540b3835e86c3338c2bd9375032a193c32e874706c20f6cb9e842086c310b41eb435fa6b616b4524842502d100fe01f8ef315050d1e328965a80ef1d1c24b80768677015426c4339962a012458943318bce117a191c0652dfd0c864198b5285e7102c34f42ef8b0e28e2137c26f21f9075632a868920d21b4206bc5030c1901c606b85d700e1034e4938dcf02ca4a64069407180e217945b081d508ca269c5cb8b371512215405a41d580e201245ca4071a64217341ee807105e60bbc0ea90b285e74aac20c82f3004e55241a0914c85e74a4c1ee898a80e34c841ee816305de4aac20c807103360bfca8b87451bd6328c48842ef8bae419a038d32105de00441ee92ab07360cfc03842efa642058c2e6892718860bbc1cd92991d910bbea37945b28c639e42eb8a5e837f0f8420841ab85de338417982f11c4d) (ReplayFast.packedGroup 6 0x45249aa40138026048408e8ff9002e006c009811d1e42047c7db80e901ce4e146ef80910eb64dc47b08023004a3d7472985a5094233ac33a8785190e1e94006968f05c63abc1e485bd309d006e009811d1e42047c7db81211ff203fc9c28ddf1fde019c295801b01221d6c9b8803d1eba394c7f38f551d020cdc12a816b00322a0c1bf8d7e8037004c0908ff9023a005e79080170c723ff200bc013010a0474790811f270a073c757824902e63edc6ef8327066e4dbc8ae8f5c80274e146ef8093011e068c0298fe71ca6004c7f780dd0f86005c7fe81cf03c245ec790825500fd005e1e586351d5e071c7904013811e014c0108093270a005c00d821f0025006e7f38e531ffa16440d18ddf0036071c7578e6b0f46209c3ce940f1dde096c10b81470c063fd428884430a66139a00dc12f1ff9005e04780531ca63f9c012802301264e146ef81cf03c23abc7908255002e127c83f906501f63fd47fc8d6b1ddd005e2d2968f0f4618dc3c18ff9092a5042009c095011e014c7298fe70f263d7401e8025003e024c0d193851bbe005c250849f0026169400680650512041c7fe81cf03c23abc8bd8f21025a5a3c00d87a30f061e74a08845b02b1041e7ae8ddf0cea00346438fb70b9a041c097c6351e41041e49f81c706da461200bc08f00a6394c7f3809303464e1410f80171dde08ec09781e1038e3ff42d18eaf23a61e6c3d08bc10b4a30a200bc21f011e014c7298fe70046024c9c28ddf01f63fbc00b8ff90a7a3fd428880dd0f0a504413f8f2081bb068c88b87a51c663ff40e780dd1d5d005e04a8fe70882019c04780531ca61e4c7ae803d0126068c9c28ddf0a26478c25587851506005c4068ffd08ea073c75782ab025a1d8207dc0950a4e03ec7f38ddf0a86151c29f8ff520023fe47aa8443020e478c3c087fb100e13a435d941d064a0fc41f08fdb04b245d419183a72dda0032099c5fb026505ce0d1938503b6377c97b89971ca5052626c86b6827b19c43584125a192035a06aca6514c61b7c53440d18c8e1e9a04ec655059501e603c80d11b61026602c956304c6049426886d8812f47940c4915c80bf13c402f86d0812b255c04a874d12ae1cbc4af409584e2025c4ab8049127a035444e809d11364134417809501321b6c232891312be0c5448c802d02922a94492813d134e247a0a4c70101370c4c55281848133035444e809d0fea026404d84651226257c89f92571231035644e80d5013b21dc04d809d0d8a257a06ac46512ae01240a489090c9e19c406a89070c36243a06ac89d105e0354930890481ab193c51682cb06e64be406a82be8293255c024889d127a239432787e502e60aa43384097913a21dc0a4925f012e05ec1ff891882f701ec2324097920205ec44e88770292497c2328183013a0264427892d24aa24dc417809724b6078c4924183801e257c30f893282f722740a4887724be237403d8946829324f40a4846500f624640bd83ff120105ee4af889d02921194417809d012e496c30d8925063a24da0a4c14912bd05ce04b809b067905264ab809d013651d489d413d813a025c55841158e4a16042be857f027a04d4237803a820306846f88328805304040148011064e198415e402980520454201817313ee44ec44e8865064e19840a441738052100c521402980920c9c135802907fe11b2014c11513ee00a41978464822b04542018327009204041ff8bdf04d62d32080c04908060c9c080826b149d04560248403064e198408a8a4f22762274515886500f605269628208822b0454024832704d639c43c38a26822b0124193826b022a0ffc138832f08ca5a74236411580920c9c1358101864e3892076c01f21ad028e20f8a308143028c05280ed01de38c2046c13d0581003e00793ec810725c40a1400f8af6166c046815f0af6003c93a91ed0142020c3b995bb1dcd028611e82d10626325405288c2810702340af857b001e49d48f6803f022a1c4c08088f90106101c4da89bd12fa02844db4101a3da04543898561011a42d4007857b24ea057c01f810102921c0435b8cbd207905260198743133e126c70741018a9604045034115a3da02341f085cd216a087c1938751114622943b6885f0032119405a84052b6a50a438786e10c76032c1ac826d04e6256c4af886081c3126c35b40a18e762d52046c00f0a9647b485a857b24ea02340af803f1dce158405080e12cf604541d28437299e3992070c99f0c9a4d7a050d1ed001e152c7738561216a15ec93a808d02be00fc47886b70142260c1f583df1a85028601f88f123da05cc1f591ed001e152c7738561014242d42bd9275011a057c01f81730d6e0bdc2db8c53149200440a440a1801e152c8f690b50af649d4046815f007e08f41598ee70ac205cc1f580a1022a1adc17b85b90b6e314c8f780e1007502868f6800f0a963b9c85a857b24ea023421b80a082e7057c2bd927523da00fca67866b00760e94b0086b6822b00fc2bd87432cf60e9414c8daa8143003c8f685611432350c35b929d03a90236845808d022a08fa007d3ed046e057c0b380a1007e15ec0078743133e59ec0b983a50532074a0b9c0a102ce1d0c85a964711fe126c59c400fa7da42d48f6937102f605cc00793ed046642d401f964723da06540c1417b82e64fb4119823723da00fc2b0817b12e6))) (q (ReplayFast.packedGroup 6 0x2a2c56b8ebf174d0cf6864821d8c9e0e1c97c821d187d0c8e071804f174e0c8c19bcba9175644ec451876d08ca57245ba4323974e2ea45d5832322750cbe0558625064b1e0c0a3432391461db4071804f17562dd42a9859f2afe2e8c4d3801d08c211f40078b84863b1524681416f8c9e47941c384fb004a05bc1e643098aba5de217bc27929950ba648e82a085c70a5c926884485c32b5c0148ba085a75e046e4864f0af61d4c53742afa32a0dd2113c67f0cfa1d546bc40e3878a531c5a78bab17522e9c39782271742038c23282af0dbe187c5c982d3174644ac54542d39c8200743a692e51901038e04d80e30bca0ace4d3801c81c7193c3358bab0e5e2e9c49c913f01362a9436d86ad16ea038c00e42278cc2531c5a782b3044d0b2e4d38c8100390ace03b889d10ee2e840db92ab1756119417f88ad04e10abe03b889b209a227443b839b23ea4ab4157940317450abe1e282b705722e8c3268e1d00dd0aae32e803506360e8412b82cb2a0109ce08982730c750a36b47923f28210a062a391de84db0c34b27834a8447031cbc34187822e0294834907f0a8611340c3868d0d121a44639829b2252088c01d81452539088e08b801d0042015415c83a525f24b4c1e880e70b7215944e1949681370284016809a82d3436416940f98142026a00ec01d16da2dbc0b4826d01f22d94327804f28fa004415b861b06522d8a07ccb6f16d605a45b68049010201dc3d488a30eda2db407c801d16de1cbc0b4826d16be2d9c4638b5d0c36088c5b140f9803a05a400780f916c100760b4886d04da2db40db8b652f020a04a27820b195a045c4408257003a091a140c96716dd05a65b78b6d0e5e09b45d28d1312420c4c0db8b650c9e44fc1e68b6b154a51f436d80f1209e35cc203837d02d203946d6426d88ca2db45b782811a2609b402492ab05fe01dc44e8877115a2daa140cb6d04da012403b889d10ee21942328641269e0aa414682811d0e009a140cb6d04da012403b889d10ee119439788a30eda0a02146c26d16da012403b889d10ca119439788a30eda21dc4368e9505032d74b688b6a84db11945b78b6d04da0a045b58d13227652c4451837d0eda4d6cac885490126186c0f38b6285032db41368b65009e2dac5b7913b11461db4049959084db258c436426382c6248a12fc6b701d50976327825b8d6e19aa12bc3a10a5d095665688ff1535094e3ef8027283509166408d12847b45a49648c6284771adc0f64233a2ba0e1a117c281215202f49bf421983ca0f7a0a1c0131f2902ee14080e526ce25c405d8143020107f651e8a3b147e2904230876e824b15f492681251a664fda0f8c91d1a7907be03b8f8c83c32ee43a888a30eda229442f8bbd1282533c0f0831d009e119452380cb080215245a981e7a2fe393a0f0cbb916f21bec87c979b0a420df413481fb02022b1a0e9cdeb15b655ac1ff8b5304d62fd40e980190bd2193c5dc8adb12822a3c1e68d372a0e571492686db0a9208bc5bc41d3aad62b6c1ff8b5304d62fd46f5864f04fe2ee44a08a8f1a6e0e0436d958506863ada0e3c28d271506e60ca864d073647d4037947d14cd05ce089852d02390206372863f074e01dc04081c92a5e413c451835510d21db43e887372afe14ac0898172835f4d2c45d41ad8afe46ea042c08507c906863a2807b2a321064955976b214a11420cbcacb032b0adc5a0418587ba437207fc5f71f2d02c630f8e2480df269c037409195c62b4476d8ace80df193403786710e8a0244326806f28fa02c42b08fe308fa4a642be89870c1a03fc2d0907f09fe0f740ed83b914322dba058c64d00de59d4058947d299e35540a8d01308f902c6037864d0ce21d14048ca5108f901be4d385f718524fe405a809100de5bbc0a88ff680df01dc452885f030a269c614819504d202442fb864d0e8a01bc05881ee832b02d431d8151aee6155c07cc61f16dd02c63a2864d030a269c61485f7012201bc6a281f102962cfc027826b01623fdc7c28fb52df607f46ba40b1816a5dcc2ab824f16bd01be05880f900de5cfc12e8ff70c6e3c7a07cc4eb07162cfc63695db05023f42048c64d030a269c1ee8141016217dc3a2809101f210e40d68c6d25b653820a0c75b0ce103e61ee89a70c9a1d148ff83bf028201bcb2592bd01f254645ee87071f8a23342c6409187ba02c405a85f7185251f40278df3012210e412b806f2e7e51a418495d102a106265398e24830b01dc44e8841030a02d4451876d0c3e2dcc0d78b8316e6167c23089a716c106165cf8b91170202a44d38b6e80ef1d3489d8733173e06540c4803f0ea244ec2f285e900ee06144d289d10052287a03bc195031200fc3a885cd0c9a01dcaae886c832b062401f857b0ea217343a687310e5a44ec4d88b21005217942f48cb7188a28847ce93d9053629fa0c4c1890ea21d34398913b1866121c63f41898ea244ec174418596ca00a45804095812a3a820c1c0951df105ee04a85c682ef02540bb4173812a4c2a0b5c0951b85056604a879681bf025406f4147812a456a097c09510c1047e04a9118823b02543ca41078e8a066a07fc5ff007e180207dceed1dd612bc68240dd9fce3a647f74093ab6a15da042c1dd143101fe565859a80a713d461c401f8cc24d7a00bc2cd002d006e32792951c363f3497d40178702) (q (ReplayFast.packedGroup 6 0x3a4ac6815d02ca17d42cd87252f2a1c8439481e9052e263c14a855d0abe47b48fd80ec81df03a4ac6815d0bea166c392979502ca1c8439481e901de0c5c1888895122d03be0f48de30cb210d2074c5f52b1a0594ac780e901de53ec0ff40ef8bea563c074859b0e521c94390958d02ca5a8c07780fb05be312c0ff40fb924e057451981531ea503be07485f5124e5a8cac791ed13ca53aa076c3dd0146365a074c5f5124e5a8cac6859b0e523b24ac780e323da039e30b906681c3249c8f686b1238d037656a80291729035e8f684c51e1d026602e89bb1aa90246292852309a653ea03fc725082d006e0ea9069003649f2022c04702062d1c0488337008e01fc00e83df02061d6c30092fd075a349c022963681230cdc02383df02061d6c3008d4480ff007403f85eb003101fe00e8013008e09c43a888a30eda2a5c543807f08ca023e36f8c8080ff1d44451876d113a20bc64086db24fa1384042807f1509021623095de80ff28b40564047866e02143ad8047066e0214836805500260aec9ad805511b201fc0ed85a0808f0cdc04280550122004c018803500720a5c14c82b7270a023c07380e501d2048402380d70a4a026206bc21727820ff45154047866e0a5c0098653007202148948047091a0e1a023c085066e0154009808f024203a49c2801d0532194c01c857d1aca423406b81030286079402340d78d021ada04bc297070d021619b80dd21924d0c04b924d010a0f7c048801d0ac2035c80186b70126525c50c85ff0d2e31942bd8a4907ce3fea06ec08507be025c04883370026007456682b70ac2035c35b8a1901ba038439485a081c31a348418ebb17f9037615b80ed21322b2c84140d78ac2024c7fc4097810a024419b8013003a230404b8dcf063e42642cc83df0bfe31cc35b967301b9025e8fe864f0d6e025c56682ad03521a5cb8a4097800a47f4460924d044a0632042c0910026025c87b8085057e11f2042c0970122004c04280d39886034a042c013012e02446e7808521ee035c3b2853f2b35035e00980970122373c87b81c503ba0cdc0ae967501ae35040708cf681af007400980970122373c0ee808521ee5cfc6ec88f70a76075c68781c5066e0574151967503460424077847d20264fdc93684ef1466085474997bd0ad20a5c1f08ab701ce035a077d675095e3aa4070c5b1146e054465f40d7803a335c5f58d0f0d6e510433a800d01ae21ec1938123046a03ec6a0835b19ed035e5ec8287052e34bc196824d1a71021687b801d0a3a41fc04240978026025c06b80e10afe00cc01c8561003a168403f81dd143241fc306847c81c3025c864833681af025c2b0801d0be212f407083e4812f43dc2b0801301ae024419b801d17d21d34452885f02c6025c15b819f039a127c0778ef0839b0f9448185cd14f20c8c5ed419f82ba28cc840819f093e4d5c4e64163803a15f494c928d035e0a6c0ee82990e9228648418d4281af024419b80130572553c04bc0ad2ad1024619b8013012e024432780d702c6594c946838722be552206bc097002602442b0864f2f020cdc00e91fd186e17941ef816702be4dc450c9497068216e42d997d30b6e0a641d28255149209948348fcc819b04540078c3a8123025c00e8091001e01c42b080cd1d6a0f7c2ff9496819b004c048827f02c64cbc7784091812e0cdc048827f02c655240138df12ca62a8c066924d054a03a404cc57d01ad024604b801d1222119400c85eb0ea2228c3b68091076e4044a838a96812f004cb3a804f066e073412f81f92192123404b83df085a43dc3ed82a1054d025e0098337039a59d41d5805f01d6013c00e924d03f2025c864822514320eb4b9f8569296a3a4c073826301324e042ff88ff19a90896b3a8aa7211a15ec1124341954e33f20e6c013003a013c0c489110bca155c0e64111a27604443a64337a9c2004a191c22d29c508ae0c48a2b2a2e4ab46f5418d803a0f7c1d6818d0895077e31480e2825b012452e8403067102b630d80e2802701245da801d151a44ec49d86b91762004c0d1812d170e1784056821f0aae186c1d180cb2a0e038c5bb846503c62b62096c049151a1ae400981a317622ed400e913b127617942ab861b015a032c071821f08ca27dc1d18b76815b00740248a8d0d72004c5d88bb5148a04b40a580ad170e186c071861f08122e52056cbb52276229442f80ac825b01245d88bb5003a44ec44e8841025a2e1c85880e30b2e1654230856d16ee155c93d81cd81961192096c0490d722ec45da812d003a155c30d80cb2072038c23289f70ac104b60248a8d176a1ae400985f1213d004e00e83df0032004c2fe41038bca0072023c3df039a07640ef81a31ce63d0476a8df9008e08ac0818249025a436a0fdc69503f5062e0c58be686131b7c23242e18822200c0b940e397522eac184804901c602045d340e3974e2e8c0718ba90612198417040e386460c245d580e306821194095833686832ea418480490e8a2eac07186550682003c22a434197520c24024807711461db43308bab01c62e143c3861f16ea2e4c0639271104653bc2b68c6102f10c8e5d48309009201dc44e8877175601ec95582ff115a1192184c34117420c244d38ba286132a2c5d08ba9174e2eac37283230e5e34dc56b42e986120ba21a0cba1064600745d480e30f52) (ReplayFast.packedGroup 6 0xb5c16d837f00ae1c4204bc60d01c500e60188e3f130200e432e8096813f4bb407140998b06392a048c20b06260fe4b059153123902262d28013011202445f889a318ce1cd404c874b113a228c4528841109e1db442f86fb21f25e6c67d86e10dc609340878cc7028e037c63c87b50ff218c485891b920ad02662ee91ed18f10246ac98b7681132ed459d86df26a5020e5bb8e1500ee226c82688a30eda0e9c0418c0f130a1b7c397959129621d5c312835705c1020e01f839308022914041837d29622ed2041c3b30a92032c5da407d8d76325c6038c5900e23264065854907fe10045898d0314b901e630f807118b2154c0654063806200fc8fa839b253235942ff87f3084e594c32f405da3ea0e6c0cb92bc80af0d641b182f480a30f9426c801c806347b402880e300ae039c8f6805700a200c402782a68063014402b80310b42160402e8179018e01f2018c06300a247b403c803100ba563c08689a7075619c41428749059e0f7c8e582990e5616646888549155a1d34452885f00324f4c54f407980a201e4b3a859d0a4a134443f816702be148c1ba803b00ae01741af807c80f3015c0af809f06d601741d280c700ae027c02e80790e560eac03ec0990fbd01e602e91ed0e92269c031c05123da017455680491811015e028805700c60b3cb3a85a12ca61c942c08079173201f406382e9004d01f6b3a824329d60a8418d80da80f316843949653059e558c06195fb0aba53ac1208089063204fa031c0572cea01440af816700c616741b5803b00f2031c01384f506ee10ac6d1407980ae59d402880630b3a059c0af85250a4613441ba887f004e01e417b861c80f35b04160883880c7059c16796750072018c17494ea80c7031c11b8257004d015e8f6805700a22ab202bc05d23da2fa4024805100c601c43a5889b209a302402880570bea034a02bc9a70e02373cb3a91ed00ba043418f8291118206cca758057016623fc47c955f080e10b421980bf21d6320c6ab406380ba012402891ed055630244d383cd01f247f415d8e3f00b21344292405193ee018c4d38051010601748f6807900fa024420183390c3e2cb2048cb29164a28d406a95f9145101e603189a700a2020c02e91ed009204b403c8e5c80fb325c30f8cba80f304b4201861f1635014604180631c2227dc94c928d2d464d2c02e80511c9e0a442af855d098a134403e891d041a5ccc09d834d071a25c41e0821130e1014639c805d2d460f7c94689f7253201748f696a300a201e40d98525012213446484083815e020c68140af8386018c4d389f700ba094c04cc0491c29018e4fb929900c61344292928d2d4601e605993f680c715f494696a323da018c8e1807d09b65b9c03c407d8afa4a34b51851b00f302cc3094063ad46018c292812301d606c2031d29903660174b5183df23da014494684a91fce3abc2be874902121c0426e96bb1fde40048b28c61001a11045cb8f5d051205f403e405da3da03a48f6847d018a038490b80d701f60af48f6934b251a15f402e8d890206384404c405d818a03ec2af855d2696028c07080af251a017426884c50366485c06b82bd074e47b442c87012e860484013815f27ee487c05982051922018c68f891704020d4493684f3086e00ec03c917b0c461d5414382dd023a1be40b48f92824315f4946805d01ae537c53d8a2a80bb031426880e1242e035c07d82bd0046017409080af14560e6c16c92ab1e5e429409b4103820628aa09bc35d1c5903ee062812301f6553c02c8e3f09a221fa091cf9d09a219ca07dc0c52cea035c8f6924d1b8e1344074d29908f9035e07480d725320482074d675018a15742af80e1073601eca8c86b325560c2c187891703e2080c4608c711c75035e06285cd01ae15248f680e9018e020c2378aad17b650a41be83968107031cb3a855d251a088c79d93f702be0814041803a81d3031407080d723da03ec07482910b3211f44fb860d1d2659f2074d1ed01d103ee44c80e9a51a11f206bc0c52cea47b4a6782ad1596166c26881ed02724fdc23e40c581c247b40748d032cea14948e180c501f6344406b84db0d62533c1568e3b0166546435882ad1a065cc407380e281f703ec090d1ed08f903ee3a289a701d2149405f80c52cea1474851928d0afa45fc2778f2b1b1200ec09b86b3286a028c1ea83db086e51cc1a440e9a3da03a49a5928d0afa03ec7088d8902062cc451541038736068207dc10301d2428c2be928d01c20484b2180fa824303a435880e123da04246b184da82135b9c936410381d24a34851857d01c2432407dc5250a3a02cc27788b081d303a4077c0e301db186c0c440e9a3da01ec15340e18bea563cac6815d0b36059439087250e5203a4bca81e901c20c6c1888a2a81c303a407085252b1a05942fa89270b360574ac791ed131e03b43b58bc30502137a076c0e92b1a05740b280e10a3a13c429285f50b361c94bca87210e5207a4ac791ed017e03b468881d90382028c1ea40ed817e1c94bca855905be063a070d58d02ba17d42cd872501d25e540b287210e5207a4ac7855f01c255cc28d8c0281c356340ae85f50b361c94074979502ca1c8439481e901de0a540c7958d02ba03bc2fa89270b361c94074979501da32fc0b287210e5207a414b898f052a148c2af899507860de469580e081db)))) (q (q (ReplayFast.packedGroup 6 0xda4a5a9562816701bc03b88a510be228c3b681170aae320431d86db04d237c411c40098012052c0599367009e045c15b82b9197e162c05a843f00ee1c04452885f11461db40628b812f3643e4134837d0c1a359c21e84f90145031631185210e5e32048008fff1ae6187c00e84cb09ae0e0c1bf862517b23fc4890811e81832e345c88c7b0e1e1bec62880bfa2562de2004c70126ce01dc451876d0166013c08b82b9197e260c004827f017e2e3463d95d50e1d02fe03b88a30eda227443b8841292209c423281e1225625d45c04009a5b6002409995cd09c209c4232942d03c102ce0c489111bd644ac23240998c2e317c650409589c60072041c6dd1a6d01f633486b726864324498806e80f300c402340638002002c018804700961d1c528803e809700c4023857d0b3601bc2ff86b70545002e0188047299e00ac037844f035e13cc0d640018002012c00f852880030224232913b11364134451876d0e5e0c9c025801f002a018c1d382710c4652c4ac8929b2b92187c312838306fe000446f8a5d02e6020c40181be800344ec45187d9003e100420887ff10021f2c06f806500c2000400582b505f1018e0568271003e44ec451876d2b2201e42a4917f2f32393ca31404b8112012c031976b0159018e2328089009644ec451876d003e09c4ae4861f010601f2025c01f1cc20224056801f00960054009808900c6302c00f861f25da324a025c01f0026022400a808b01c602540258c0d25da0c1a04ad13b11461db4ac8831d00f1022e30d8089803e2ed2025c01f17de1dc430d8307196a012c0714079803e022403c4063803e2fb43b8861b0c3e32cc0718c930097125c3a180991c3d00fe0318010802b2a5c025808b01660c9c05f80ad03f644ec54988a30eda005437d803f01825644319809511d600c447640c1956600c4557403f8c3e02cc045804b015a07ec54980bf003a17942ab80cb15662ad401f8046802b02cc045804b015a07ec54980bf002a1b7c55989a700ba011a05fc04b017e045c2ee90bb11461db4059808b0c36239c54280e301e21194ae48a92817f177485d88a30eda02cc193808b11c2186c07186951526025423240b3811602cc30d80e3038638b2059c0ad0096045c714808b144a02be10580488117022c02589ef152e02bc027803101d6011ca7086b70e8a186c52880e2815f012c04588e713de2a4c54b913b11461db454285532b9255fc5488d75151e045404ec00f134e30ea045c01f151a27b44738e55152e289485d88a30eda022c08b8a851526154c6ba957f0c36187c15b82b9151e038c544858b0c9a38741239791134e025e24d8cb0811727b4512804f1ae9020609e866c80c700c4a70404b803e2a32024c8812141010637286fb200d00a62ee80cb0311007e020801f0afa15ec23e401f809200a400f8041002201dc44e886505524a8c01f8661079e36245cb861f17790106024801f002201dc44e886500820aa410440418082007c02581b70f0e2d22025c0410f0e00a402580a1003e19840318401147a09c40408b790c3e19545b9861b01c600440fb8931195603044408df104da092a031c01f1701012e2328077113a219400f81a48083010400f8b708083018c020821f00ee228c3b6889d105e00a41938b8d0aa61bec87c86db06b22e4449495c90c46119491c84e124b6145457f804b065d018e5c48b8d01022e42020d46b003e01dc44e886500220aa40db8208803f007c02480290082031c03189a9005201dc44e80e300ce2e4401f847c80cf17740454063815a007c01481e30083012400f8029014206dc03b88a30eda02d42e88081158e02b41079131003a1b6c640401f8092119401480b51cf201dc451846500521fc45de8745113a219410482a910ee1904743801f0cc2174420c92ab061e0c2c17f925909c201045c889b3003a018c7058ece80c701dc44e884101c6262c0c290f2808300fc03195ae803f007c014c04900ee226c826889d10ee21941d38029016a0104320934f2bee1cbc36f88ad2536567c12c829309c21c742b68605012d0106014804900822c9c03d8e248083119405a804900ee227443280410cca18f433082d511461db430d80e327d632bc85140418cc2012416a80b5005257dc232808100f62b6c020905f013a02b2020c4650052012405a95f701022b6c32a866105aa028403d8fc50e5e019c1ee89610a160af4535804111fa02bc35c80312eda178c059913d01c613dc41584371d3616fa059c3dd05aa052c52c861f0c3610e406e80e32bf624c2057c2b100ee228c3b696cd0db61c3c388904f06ae3fac08982590a5a470c8888dbc80cf012405a8029015e57dc232808115b6019c0068a6b008300a402480b52bee020456d86550cc20b5403b88a30eda0bb438886db2eaa44c40ef804080cf0124057846500f6417c33082d52bee02d4014807711461db4ba98a0f013a1b6c34e8fa101c61c3c3888fef051618b41a981130a5a019c3ee40af8cc2012415e802900ee227443286651eba18f43588745033602bc006905f0d161b4c56e40af8092198415e8f5d0d621d1435c80b500ee227443286650c8a18f433392a30052228c3b683a7058a071c0578f4d0f9e209c05986db1d061c3c7cd8f5881670b5401882bd2eaa06645848f5a815f01dc44e88652546228c3b687d9074e) (q (ReplayFast.packedGroup 6 0x138434087890ada18240f9823f11b63a4c0c88267085a2862001c001001200144d3801d0bca1d44452885f008a5e0432a800304d209ec141855901fa0c64a71946e8007000401a89a7003a011c00481f901c600cc64680050a16493400a85e50ea222744278045031600848af915d00aa002c344927d09c200fc0f98d9b1b3a332c17884b902625ef46d28221000500fe92a953a801700740008d010436085c18c80e5001500ce30d8a4e8043269c0238001006a323400481f9000a142c9268045031644a436d86ff0d12002c072821714560fe4203904f2ad1002e00e80150ad21e4c1c88a1900a2240c03586c119da17dc0e882f10b4a175414680c919a100260008035219249344d38047008a062cbc086550012002c89491e5167a1bfc3448687004200fc5158033123a0cd4355403fa49a00746f8836905320a6c73b860b01fe4e1411f4033a3ca158400e9781019e28acb9a87291c0e2864014c4370251008613d82830d55002e0048001134e0114bc0800b04fe09ec1418d1524fa13f407e83191455002e000803522ba015414b887b22be00244d38561249a00742f280452f02090c0058aa7093a160c63983a507e60fb418c802106fa04a465c80fc8043575c6fb400b8ac2007402380ff143201443a1858304c1002600080350552269c023801d0bca158486480150ea2228c3ec8045034619547ea8387052e457c8ae887b00aa03fc50c80511206169483e81d10d82175411682492c7e1e943e189cf04ea0bf40828cd080030024000800b0c9a19c4010806f00561d1452880ee80170084000800900160054019803104bd002e0108009000200a400592ab2a32084c01f934b2a9e0a5c01d8e3b0d6e3702005c0290042002400080150086002c0194043801200a4000804300c6045a021c00926960084000924d2192553c0928f3f009500a605685d100420024014804308f900a6010800107364aaca8c841913162144a5b83db0e3e0b8c338402180120054023803100ca000400489a7008d002600a8001001200842328271005217743a8889d11462294420876d10be01a44ad89a7003a01142ab8c812bae0a7c0d1863b0dc60e0c1268159025e21343df82750646093c879863080d31b7c1654029800200a413880090042119401a82b71722044436f88a30c3e1db45c18c810d06007201ac333066d00a623281892276228c3b68029003a023c48840298002269c010c009002a00a4010803503de226c0ad8c15209a01a46098b1e80d35e4c36f8af3062a2ba201ac021010600a4000804f158d008604180290012000400a8021009e51bc01a945a80432fd40f788a3113621a43f78069012600840388aed19be2caa049cb23164e2bacb6a8af480d301a41ff8c172b9e3062034c1ef114621a45fa8021179a0ffc03440838012019400a408195ce2c1a038caf90dda2b92034c6ed183501960f788a30eda0192014c1ef11461db40048015005201962328271006a2a02014c02903de228c3b68009002a11941388035177a56442a4861b01c65e640f34035a25621545a24029801200540138bf51bd6545c6fb8021810644ac79a4009800200541d38077114622943b687af001200841f092ab08320bfc0348701265200a401a816d01e631ec72d8e3700ca09c400c87110e1e17a4178854d02d606f2034c39b0c9a01bc0dc9373046100d601092ab05fe0e6ca6a800900020054994802902da03cc29c80350022020438f86510dea19cc35b8437027606ac3b58d4c806b0bfc079816d00ee226c826889d10ee0a5c11582b9006a01a44294035849e05b438080710bf639d42908b9e80534aac9948419000200541ee828f01ea0f4403880810eb210f40e590752c6d008600a800100ee228c3b6800904e211942e8912b0dbe2b1c4d382448013000400a800907ba008401a8e71031209c42329793005244ac2ab82b315b500d603b88a30eda013c00c803300de09c42328035012a2e04ac889a7012502563b688210df6094436d8094806b2e44ae48b70806701dc451876d04e2119401780bf170100be37d95c92be1008603b889d109e009cbb5839b25565464a6a804f0372038c18781f3040e045c15c8853013201dc44d904d11461db444e88770c522e5c6f68c9f213a316a004c001001217342f28071003a269c0658021005e4d9c2c18035009e045c65f840d091e59aa017c0010012179400e89a7019600bcad28117057200d2017c0010012179400e89a7019602cc03885cd005e00cc2c289548167194c33882b7006b1774738402f801201c400085e5003a269c010841d0075008601a8021006e0b92004c0091322002401b8021005e00d403b88a510be226c82688a30eda000407180c701de013c05a80d506fa186c5c086fb2f3609a421e9053080e24bc64140098002005400480e3018e032c05980ed0e02038c03b88a510be228c3b6889d1082013c08b80b5018243cc0a580d301aa0df49ad8741197e430c21f80c517025e6c13495dc81ab01dc451876d21f21c444a28b8081a70ae413f932d13062af44e340cb8002009c1cd92ab060a106458b8539009e453419f8116818f00044d380b3803a038c03b889d1082000430d8b91031233140278b808013000400a93670012193403789a726e6007406380b30169031e1ce8001009e4e1cb2494e100fa) (ReplayFast.packedGroup 6 0x241e6864f2192010412195fb00be0b3c8af8bd2808300143018001000e0f34016816f06360da201ac00303de2274427925503e600a60038001079a001401680488023000400383cd000a00b4bc091472b42193cb2780fd024e2efc29280af0006055c66640078012000c00980290d6200d4020932b2b4241ac15e8005000200540088afd00624c5c21b84310876001cbd882a102c231d2020c003000a004c01a86b1005200240008015057a0b540508da91e960f7c2168439010e0534150837b0c8615d42588bce806b5bb417389492b0d00a60008313000a087c00180150d62028404881ef11461f64114802912e601d4046402985520c4c19386bb06fa0e341a282f505fa12242148c311f41004e03d800080130004004807b00250026001825d0001001605a801f00122ed40018bad000a00a40008d61080e5a7ca31403381c65a745ca4009800a000401480032f0201ec13883cd0066372465f8009006a1bac03b88a30eda427456340358002001403d85d080670014000807b0ba20004002807b0c3e419a004d781060608ea002c01f000a2ed400285d1000200a400180f8800b000c0198011286200041548bf50052005401a804101c6011407c832116922d4c597800d2a3e00141ef88a31136068c3ec88690eda1fbc138862905f20e0c1bf856300110116001804500290106001801500820116561877108b901060148001006a07ec001803316922d4ca8f88a30eda42740854035800200cc00882a90052000c00a801f175a2ceca1a80050ee20df45a891930626545402c8fad131d00ce01480030002005400f8033006a2eb459d8bb50d2a1dc45a84035800200a4001864f119500ce07180330006000401480e301165e0403c850b17ea02b45a28bbd12b62e44a8f85710bba227442090f30b260974552814f02aa2d6c254817b17c100ae0018015166a2d2c3b88b88805337dc01495690006000400f85290c9e3f840564029aad2000c0f788a30eda0104ab5400b8062096a004c62b044e18b43c84005859a4524a8f4003800600240054003803e000c00280091c2900160028001289e002400f80030a510026001801f000200ac01a80090d2a3022004c001005625b437f8009002251040018015122a19540fb813501220c4c4b68c950086464c6208a2f00b20a644bd8029085a1a1cafa4043871e0e644b84035800200ac4b686db062619541688c950006007c3a18035279605c41be80b52b022ed201ac00100561a54002402b8006007c0048013095200040158031006a010c6078bf118f24d5444e884f1082177428586bb003e5a74071861900ce453c8798a61009a07d42ed40438002000c0048013006a00ac30d80e309ee391201ac003003e00040048013005624541078c088057000c015801f176a187c00f8b948057000400280110006002400986550e86160c39584971952172a004c02b0012000c3948001003e49ec9f7402b80120e7c1ce839b0e5201dc3a28003003e518c0088c61058201642d088a510be007c5c38b77176217746e2979a80530b44189973480130024001801f213e000c044400b80060b52004c0010caa4dcc002c003003e4fba001c00123fa0004bc0800300de269c00e87450caa005400281170ac2002415c805900aa002caa7858326e617941cd8c3f00521a248949707030e0f7430080192ba209c2014c65526e60e6c00e8745143201446c288b920fa00a468a400b800a045c0048055057200940118001000601bc4d387450caa3f541c3800b2aba347445c400b8ac2014400e8a1907ba1802004c005022e000400189a70caa002401a807d0465002608b978100de269c6e4802b056e32fc03f8096800b0004001806f1b921954002947d00121a2414e8dc92f0200ec1ba965a80130abc93e4005800a0004001806f0016269c3a286550012041c5078043217e4b4c0c987292e0e233c3449128808700742f281410c02525a004c0050002000c03789a700161d1432a80450282180403d837100120f3432a87450e56283c61f80510d1216f49678c1f2ead00263a2800b134e1804394819d0b89001600083cd0002000c03789a71b920014bde8569023600240fc973f008501161ee80028087000403d822f145500d686494e080170c041694009af0219541a782eb197d000e9fc80012f02000c004800b00370afc55280e30c361742005c009000200d400182b9056e0c9c00a89a7003a011c2f28751114a217c4518821008a068c0c586550ac2002c23d8aa70d1a1a2400d8d9f167e44a489f832b22be0cfca3781450aae130431d807304d2093409887c1004336e41788dcc8017269c2b08001006a011c004800305720adc00e865500161d0c6cf87290042014401fc261143100869c290f120da1e4c8c990cd074a10f410c82ee8017158400e80470bca011400085f701fe06049c290f10f26464c866946f03fa10f42ab81d901b239ba004c001000600d400580090e8611f2004c003009e000401a89a7008e1584004915f008a09fc01682b9056e195423e8d9f074a09dc11e400b85720adc1944009809e00b415c82b72f0244a48f28b3d2c161bfc344868714a6140424087930bee0142001c001006a269c00e80470bca1d4444e884f008a002400281f901c6000c13f87db22ba0aec246912923ca0a6477e86890d0e))) (q (ReplayFast.packedGroup 6 0x9c4005801b000a1194027802b0c36038c024858300220094025804d28ba269c01a8dff01a101360278009294e186c071858310825644449885f0c7608b42ca860d0e2e225a025c54903cd006e02780250035003e00780498c3e007a006c00d04e1011e07180458c36002a006c00b015a1a5400640438c3e007c30d809e807b154400596d326d22224826888b105e118c6778465075200d443382a90c7a198428580250086005418a80130e8a12a435c8d0b0079010e18988b3192a08a40218abb18ed00f6138801d0aa200f435c838f0ad210dc7fc403d98ba0d3a006c0470e064d1404888b30626011400b8119007a029c1be81fb00020c4c393865524ca00d420386bd036a13f400e86d50db615042a3871114ee222c44485cd2a8e4134a3d800c808f0284048804901420aa40fd80010626005c93382d10db613fc433801d008e36b41a580b71f5a046c51788ff2e6a1a1c34c84da80930aa40fd80010e4e19549328035080e447c005404781420c4c022cc9500850106279926c807b54540bf40398af617c4a62400180022eca01ac001177500ce00087de805b0004a0d402b8002173a014c0012edd00960008958804300044a9401f80022e7200bc00116fd00560008b58802700045a1401180022e3a006c0011911002e0008bc880130004526400780022a52002c00117920c2413840039322038a000c009001600340008b91000e00ac03b88a30eda000c5c48005009e2dc484e8b8c8003002c0048005009e045c15b80010c9e51f4bc0800f00222c744c084cb101e11f2008c001001200140059781009e0332006c0090016003403b889d000a013c08b82a90bba09c4452885f11461db43ec8841105e0adc000864f28fa0c9c00a801112b62e0437d90f92f361b6c29d80570706093493e8329025e1384071878124b648f487940118012002c002804f022e0adc000864f28fa186c19480e2801b02d4004800b000a00040018bf50c9e013c08b8a130552001c10f80150e9a004400686c907be01840d180130bba0e8c5998b81126a2d22008c00317ea00543a688a30eda00240058005009e0044009c0090016163c0018bbd1c72186c0f080e280230b345a2909d1665002e05a800303de228c3b6800b0112000400f861f0c3600ca005c01f176a000c00f800b213a2eb2005c01f16ed0026003801f1c2a00140008003001607bc44e884f079a001c0f580e3187e13840048bf5002a004492a81f31102457489486db002634dcaff4013800e3812008c00b000e002403c8e708017000c00083cd0012001c005804723da43243a48a510439002e0088001000607bc451876d079a0aa40048013161a2c440058b0a8027001c001801507fe2f2c600801717fd004600181ef11461db40048bf5000e005400883ff00261f5c69b8bf90dca2fea009c0071c0500460048007000600540088bcd16563d0c57b4011800a000400181ef114a217c44d87ef11461db444e882f000e0f3461f84e100122fd410f801500222c1c5908af915de2434893859f21f2496c1d186fb0faa0b24235827304b202ac373832480230014000800303de229442f889b0fde228c3b6800917ea001c10f801500162ba45798b0512160e54164840b0bba188c2cf90f907460ebc64d846b08b609cc16381768017001c372800b0df62bc2005c009002a1bec0404009800e007c70a8009000e001400180012f02193c1e68435187e002c7e281eb09e2493400892db02f2030c05e915f1236028c70080f721860f647e44011912a09f407e80a32c9e4532005c00700020f3419e80070002000c1e68c3f0c9e002cbc084ff12625b9c27e8005001245748948a6d1f5a0de4835914d1bb617ec8e580508017000c00083cd0c9e10d40048077114a1ebc0038005002a008c02d80591f5e593c121841f229a10341348439003200341e8817503760bc413881d303923892004c007000a000c0008009004a004432786711e76002c10e40098012004600f80071c29002600380012f02193c33890c9249a457479f91290db602c403b80010c9e000c00588a30eda005405a95790df62c0a003c0010012001c1e680052f02193c00980e30022173401c802100a6017c167891d05421f6c20640218026038c00885cd0002002400383cd000a00b4327800302de0c64864915d23fa0154454927d199a2f3c2a381488027000400383cd000a00b40574011800600140008007005a5e04a6b889d108200848588603002200241e682a90c9e284c00a8013009200a403c91ed0072563c58e816f05861d2426884d707be0fcc3958bc3001a129c71e4029800600545c4900d166a005c56940218002008403d80288043000c0028001000e00b4a6b889d1082004400483cd0c9e284c25486bb002a007c01a914f09c201348f2927d101633348af915d179e149c02a93a300da144428680208053052c00180050002001c0168009079a193c50984a90d76005400f804509c2479493e880b199a457c8ae8bcf0a8e149c01e80550676010401485f30872003462b804b274606cc75481a71a7d01060008009000e052c02284e118720102022c029008a00140008007005a5e041e680030c9e284c00a81f3219210cc21c826b054200345fa874f113a213c02592750ada1822025cb890c360b345f14045800a0004003802d2f02) (q (ReplayFast.packedGroup 4 0x2ea007c5530a16002c0038001007a007400780290c3e007c91484e110ea20d4449870e801f47b4024400d802e001c000800b006a1b9401e801d0aa60ea430f802923da007a004c017001a001c0008009007a00748f6801f0c3e002a006c00b000e000400b8011001a11942a9846880131b6c4b68004800f002c012801b002e003c13880070c9a003423280050012004c1cd803100ba0654008801501c6162c9b982b90666007c00e86a90151005627289a7003a4da4a1e808480131934335873b04e2005c01286ad003a15449b48ca51126101c42f85610c36187c02180e3003e0024198801928061d0c356801d0c9a0ae415b8cd30b1600dc24d8265298a00e40e7803e800f003c00d80170136119400380350c8e002c3728871005e004c44588890736512a007c01b002e002c00a8047005610041388021006a003c008804900461734a2b85832a46004c179800680470124003922909c2364c3728553004a0344179846505f6004c3278cab09fe09a4498897100460402010c021002215f404e402184e2005c010882f0092269c00e808509c248a2010c007134e222c42d881f0b1e008400e945d04a2060a018c64d0e8a360200dc271009e002400580250c36038c00d8031299e0ab4020801d029628cc00c833110ba1eb413780068037) (ReplayFast.packedGroup 3 0x28001000500160008032800700b402280070006029400740038002009c00280030016003a002d6c107f60fe4393977680070004013800504ae002444180030075002613c80b8800b0014004800c801f001c30880e2801b184c071400b89fa038a004c4ff01c5001e10580e2800b1624071400184e2011c0048017000a002c0038001004a0034232812b0056187ca85801f270e160c94e860d04221384279897110c60aa409d400d89ee1a54b49802a800b002c36d86e5000a44c401a400980160094285800d001200ac00786db000a5d4c1869239002226e4024401189fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41694 : (runProg 6 (evenMask 217) (s41694,get4 s41694 0) p41694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h47 h48 h52 h64 h84 h90 h96 h98 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s41694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R (R Z7768 u28 28) u52 52),(R u1 Z3 1)⟩,⟨Z626,(R Z4847 u124 124),Z626,Z626⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5548 u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7043 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z165,Z3822,Z165,Z165⟩,⟨(R u96 Z798 96),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1773,(R Z5783 u120 120),Z1773,Z1773⟩,⟨Z2640,Z7191,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4191 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1030,(R Z5257 u127 127),Z1030,Z1030⟩,⟨Z1919,(R Z6762 u52 52),Z1919,Z1919⟩,⟨(R (R Z2872 u120 120) u127 127),Z7416,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z514,Z4386,Z514,Z514⟩,⟨Z1195,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1195,Z1195⟩,⟨(R u121 Z2119 121),(R Z6891 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3656,(R (R Z7813 u52 52) u98 98),(R u65 Z21 65)⟩,⟨Z653,(R Z4897 u127 127),Z653,Z653⟩,⟨(R u96 Z1585 96),Z5658,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u48 (R u47 Z2408 47) 48),Z7078,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z853 65),(R Z5105 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5813 u127 127),Z1814,Z1814⟩,⟨Z2660,Z7241,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4268 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1073,(R Z5306 u127 127),Z1073,Z1073⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6808 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z545,Z4676,Z545,Z545⟩,⟨(R u121 Z1279 121),(R (R Z5391 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6927,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3422,(R (R Z7650 u28 28) u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4943 u26 26) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z5698,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z7120 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z290,(R Z3971 u127 127),Z290,Z290⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5184 u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1843 u52 52),(R (R Z5868 u124 124) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7270 u52 52) u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4296 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,(R (R (R Z5324 u26 26) u90 90) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6841 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R Z7484 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z574,Z4741,Z574,Z574⟩,⟨Z1376,(R (R (R Z5413 u26 26) u90 90) u124 124),Z1376,Z1376⟩,⟨(R Z2236 u111 111),Z6978,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3470,(R Z7703 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z742 71),(R Z5046 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5727,Z1723,Z1723⟩,⟨Z2560,(R Z7148 u98 98),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z961,(R (R (R Z5206 u26 26) u90 90) u124 124),Z961,Z961⟩,⟨Z1871,Z6734,Z1871,Z1871⟩,⟨Z2828,Z7300,Z2828,Z2828⟩⟩,⟨⟨Z477,(R (R (R Z4312 u26 26) u90 90) u127 127),Z477,Z477⟩,⟨(R u7 Z1146 7),(R (R Z5354 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6865,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3321,Z7547,Z3321,Z3321⟩⟩,⟨⟨Z590,(R (R Z4793 u26 26) u90 90),Z590,Z590⟩,⟨Z1447,(R Z5471 u124 124),Z1447,Z1447⟩,⟨Z2256,(R Z7000 u28 28),Z2256,Z2256⟩,⟨Z3522,(R (R Z7742 u28 28) u98 98),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7777,(R u1 Z7 1)⟩,⟨Z632,Z4859,Z632,Z632⟩,⟨Z1564,(R Z5558 u127 127),Z1564,Z1564⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7051 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z185,Z3826,Z185,Z185⟩,⟨(R u1 Z814 1),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5788 u124 124) u127 127),Z1790,Z1790⟩,⟨Z2645,Z7197,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z339 7),Z4231,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1049,Z5268,Z1049,Z1049⟩,⟨Z1923,Z6779,Z1923,Z1923⟩,⟨(R (R Z2876 u120 120) u127 127),Z7433,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z519,(R Z4414 u124 124),Z519,Z519⟩,⟨(R Z1206 u32 32),(R (R Z5377 u26 26) u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,Z7826,(R u65 Z25 65)⟩,⟨(R u30 Z660 30),(R (R Z4919 u84 84) u124 124),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u96 Z1637 96),Z5663,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u47 Z2413 47),Z7084,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨Z864,(R (R Z5114 u84 84) u127 127),Z864,Z864⟩,⟨Z1818,(R Z5827 u127 127),Z1818,Z1818⟩,⟨Z2664,(R (R Z7249 u28 28) u98 98),Z2664,Z2664⟩⟩,⟨⟨Z386,(R (R Z4273 u26 26) u90 90),Z386,Z386⟩,⟨Z1077,(R (R Z5310 u120 120) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6813,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7461 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z550,(R Z4700 u120 120),Z550,Z550⟩,⟨Z1355,(R (R (R Z5395 u26 26) u90 90) u124 124),Z1355,Z1355⟩,⟨(R u47 Z2196 47),(R Z6938 u98 98),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3428,Z7684,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z710 7),(R (R Z4948 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),(R Z5704 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),Z7127,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z294,(R (R Z3987 u26 26) u90 90),Z294,Z294⟩,⟨Z922,(R (R (R Z5191 u84 84) u120 120) u127 127),Z922,Z922⟩,⟨Z1851,Z6713,Z1851,Z1851⟩,⟨Z2757,Z7277,Z2757,Z2757⟩⟩,⟨⟨Z436,(R (R Z4300 u26 26) u90 90),Z436,Z436⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5329 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2030,(R Z6847 u28 28),Z2030,Z2030⟩,⟨(R (R Z3069 u124 124) u127 127),Z7497,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z578,(R Z4762 u84 84),Z578,Z578⟩,⟨Z1381,(R (R (R (R Z5417 u26 26) u90 90) u124 124) u127 127),Z1381,Z1381⟩,⟨(R Z2240 u111 111),Z6983,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3489,Z7713,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z758,(R (R Z5056 u124 124) u127 127),Z758,Z758⟩,⟨Z1729,(R Z5746 u127 127),Z1729,Z1729⟩,⟨Z2590,Z7157,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z322 71),(R Z4131 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z968 u84 84),Z5217,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z6740 u98 98),Z1894,Z1894⟩,⟨Z2832,Z7349,Z2832,Z2832⟩⟩,⟨⟨(R Z487 u90 90),Z4325,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u71 Z1161 71),(R (R Z5359 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6876 u52 52),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3326,(R Z7566 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z594,(R (R (R Z4797 u26 26) u90 90) u124 124),Z594,Z594⟩,⟨Z1461,(R Z5480 u127 127),Z1461,Z1461⟩,⟨(R u48 Z2261 48),(R (R Z7014 u52 52) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3546,(R (R Z7747 u28 28) u98 98),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7793,(R u1 Z13 1)⟩,⟨Z641,(R Z4866 u124 124),Z641,Z641⟩,⟨(R Z1574 u32 32),Z5577,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7061,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),Z3830,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u1 Z827 1),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1794,(R Z5794 u124 124),Z1794,Z1794⟩,⟨Z2649,(R Z7217 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4254 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1056,(R Z5276 u127 127),Z1056,Z1056⟩,⟨Z1931,(R Z6785 u98 98),Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7440,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z526,Z4554,Z526,Z526⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5381 u26 26) u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,⟨Z3385,Z7629,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,Z7833,(R u65 Z29 65)⟩,⟨(R u30 Z669 30),Z4931,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5670 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u47 Z2427 47),Z7098,(R u47 Z2427 47),(R u47 Z2427 47)⟩⟩,⟨⟨Z271,Z3881,Z271,Z271⟩,⟨Z880,(R Z5148 u84 84),Z880,Z880⟩,⟨Z1823,(R (R Z5837 u124 124) u127 127),Z1823,Z1823⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7256 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4278 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,(R (R Z5315 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6829 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7467 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,(R Z4708 u127 127),Z557,Z557⟩,⟨(R Z1364 u28 28),(R (R (R Z5405 u26 26) u90 90) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2207 47),(R Z6944 u52 52),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3439,(R Z7691 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z719 7),Z4955,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5713,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),(R Z7133 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4014,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z935,(R (R Z5197 u26 26) u90 90),Z935,Z935⟩,⟨Z1861,(R Z6723 u98 98),Z1861,Z1861⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7285 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R (R (R Z4304 u26 26) u90 90) u120 120),Z453,Z453⟩,⟨Z1129,(R (R Z5334 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2042,Z6852,Z2042,Z2042⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7510 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z582,(R Z4783 u127 127),Z582,Z582⟩,⟨Z1388,Z5449,Z1388,Z1388⟩,⟨Z2244,(R Z6990 u52 52),Z2244,Z2244⟩,⟨Z3501,Z7723,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,⟨(R u48 Z773 48),(R Z5062 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1733,(R Z5758 u120 120),Z1733,Z1733⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7166,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4168 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z976,Z5224,Z976,Z976⟩,⟨Z1900,(R Z6746 u52 52),Z1900,Z1900⟩,⟨Z2840,(R Z7370 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R Z491 u90 90),Z4338,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u71 Z1169 71),(R (R Z5363 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z6883 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R Z7586 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z598,Z4808,Z598,Z598⟩,⟨Z1487,(R Z5498 u127 127),Z1487,Z1487⟩,⟨Z2272,Z7021,Z2272,Z2272⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7802 u98 98),(R u1 Z17 1)⟩,⟨Z649,(R Z4874 u124 124),Z649,Z649⟩,⟨(R u96 Z1580 96),(R Z5583 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z7072 u28 28),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z845 65),(R Z5094 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z5806 u127 127),Z1802,Z1802⟩,⟨Z2656,Z7234,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4259 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1064,(R Z5289 u120 120),Z1064,Z1064⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6791 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R (R Z7445 u28 28) u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z540,(R Z4619 u127 127),Z540,Z540⟩,⟨(R u57 Z1251 57),(R (R Z5386 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2166,Z6916,Z2166,Z2166⟩,⟨Z3403,Z7639,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R Z7844 u52 52),(R u65 Z33 65)⟩,⟨Z689,(R (R Z4938 u26 26) u90 90),Z689,Z689⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5679 u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u48 Z2472 48),Z7107,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z286,(R (R Z3911 u26 26) u90 90),Z286,Z286⟩,⟨Z909,(R Z5167 u84 84),Z909,Z909⟩,⟨Z1831,(R (R Z5861 u120 120) u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7263 u52 52),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4284 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1090 30),(R (R Z5319 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1996 7),Z6835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z7473,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4726 u120 120) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1370,(R (R (R Z5409 u26 26) u90 90) u120 120),Z1370,Z1370⟩,⟨Z2224,Z6966,Z2224,Z2224⟩,⟨Z3446,(R Z7696 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u47 (R u7 Z725 7) 47),Z5012,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1714,Z5719,Z1714,Z1714⟩,⟨(R u121 Z2548 121),(R Z7143 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4046 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z942,(R (R Z5202 u26 26) u90 90),Z942,Z942⟩,⟨(R Z1866 u98 98),Z6727,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2771 u125 125),(R Z7292 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z462,(R (R (R Z4308 u26 26) u90 90) u124 124),Z462,Z462⟩,⟨(R u7 Z1139 7),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2050 48),(R Z6858 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3317,(R Z7525 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z586,(R (R Z4788 u26 26) u90 90),Z586,Z586⟩,⟨Z1392,(R Z5453 u127 127),Z1392,Z1392⟩,⟨(R u48 Z2249 48),(R Z6995 u28 28),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3512,(R Z7737 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z161,Z3805,Z161,Z161⟩,⟨(R u96 Z787 96),(R Z5068 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1738,(R Z5778 u127 127),Z1738,Z1738⟩,⟨(R Z2634 u52 52),Z7179,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4184 u84 84) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5234 u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1908,(R Z6756 u98 98),Z1908,Z1908⟩,⟨Z2850,Z7404,Z2850,Z2850⟩⟩,⟨⟨Z499,(R Z4360 u120 120),Z499,Z499⟩,⟨(R u71 Z1175 71),(R (R Z5368 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2102 57),Z6887,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z620,Z4838,Z620,Z620⟩,⟨(R (R Z1497 u94 94) u125 125),Z5537,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2290 u112 112),(R Z7032 u52 52),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3601,(R (R Z7761 u28 28) u52 52),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R Z7769 u98 98),(R u1 Z4 1)⟩,⟨Z628,(R Z4848 u127 127),Z628,Z628⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5550 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2295,Z7046,Z2295,Z2295⟩⟩,⟨⟨Z166,Z3823,Z166,Z166⟩,⟨(R u96 Z801 96),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1787,(R Z5785 u127 127),Z1787,Z1787⟩,⟨Z2642,(R Z7192 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4192 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1032,Z5259,Z1032,Z1032⟩,⟨Z1920,Z6764,Z1920,Z1920⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7421 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z515,Z4390,Z515,Z515⟩,⟨Z1201,(R (R Z5373 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u121 Z2121 121),Z6892,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3373,(R Z7603 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3658,(R (R Z7817 u52 52) u98 98),(R u65 Z22 65)⟩,⟨Z654,(R (R Z4903 u124 124) u127 127),Z654,Z654⟩,⟨Z1590,(R Z5660 u120 120),Z1590,Z1590⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z7080 u52 52),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z854 65),(R Z5110 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R (R Z5814 u120 120) u124 124),Z1815,Z1815⟩,⟨Z2661,Z7243,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4269 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1074,(R Z5307 u120 120),Z1074,Z1074⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z6809,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7452 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,(R Z4689 u127 127),Z546,Z546⟩,⟨(R u121 Z1280 121),(R (R Z5392 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z6933,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3424,Z7668,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4944 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z5699 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z7121,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z291,(R Z3978 u84 84),Z291,Z291⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5186 u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),(R (R Z5869 u120 120) u124 124),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7271 u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4297 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1108,(R (R (R Z5325 u26 26) u90 90) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6843 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z7485,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z575,(R Z4749 u124 124),Z575,Z575⟩,⟨Z1377,(R (R (R Z5414 u26 26) u90 90) u127 127),Z1377,Z1377⟩,⟨(R Z2237 u111 111),(R Z6980 u52 52),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3471,(R Z7705 u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z745 71),(R Z5052 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z5731 u127 127),Z1724,Z1724⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7151 u98 98),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z964 u84 84),(R (R (R Z5207 u26 26) u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1874,Z6735,Z1874,Z1874⟩,⟨Z2829,Z7302,Z2829,Z2829⟩⟩,⟨⟨Z479,Z4321,Z479,Z479⟩,⟨(R u7 Z1148 7),(R (R Z5355 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u112 112),(R Z6867 u52 52),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3322,(R Z7555 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z591,(R (R Z4794 u26 26) u90 90),Z591,Z591⟩,⟨(R u30 Z1449 30),(R Z5472 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2258,Z7005,Z2258,Z2258⟩,⟨Z3524,(R (R Z7743 u28 28) u98 98),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z7778,(R u1 Z10 1)⟩,⟨Z635,Z4862,Z635,Z635⟩,⟨Z1566,Z5573,Z1566,Z1566⟩,⟨Z2339,Z7055,Z2339,Z2339⟩⟩,⟨⟨(R Z188 u84 84),Z3827,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u1 Z817 1),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5790,Z1791,Z1791⟩,⟨Z2646,Z7198,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),Z4233,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,Z5272,Z1051,Z1051⟩,⟨Z1924,Z6780,Z1924,Z1924⟩,⟨(R Z2877 u127 127),(R Z7434 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z522,(R Z4418 u127 127),Z522,Z522⟩,⟨(R Z1207 u32 32),(R (R Z5378 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2128 121),Z6896,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,Z7614,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3666,(R Z7828 u52 52),(R u65 Z26 65)⟩,⟨Z663,(R (R Z4921 u26 26) u90 90),Z663,Z663⟩,⟨(R u96 Z1638 96),Z5667,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 Z2415 47),(R Z7093 u52 52),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z868,(R Z5129 u84 84),Z868,Z868⟩,⟨Z1819,(R Z5831 u127 127),Z1819,Z1819⟩,⟨Z2665,(R Z7252 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z387,(R (R Z4274 u26 26) u90 90),Z387,Z387⟩,⟨(R u30 Z1078 30),(R (R Z5311 u120 120) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1984 7),Z6814,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7463 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,(R Z4702 u124 124),Z551,Z551⟩,⟨Z1358,(R (R (R Z5396 u26 26) u90 90) u127 127),Z1358,Z1358⟩,⟨Z2198,Z6939,Z2198,Z2198⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z713 7),(R (R (R Z4949 u26 26) u90 90) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),(R (R Z5705 u120 120) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),(R Z7128 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z295,Z3990,Z295,Z295⟩,⟨Z924,(R (R Z5193 u26 26) u90 90),Z924,Z924⟩,⟨Z1852,Z6715,Z1852,Z1852⟩,⟨Z2758,(R Z7281 u52 52),Z2758,Z2758⟩⟩,⟨⟨Z440,(R (R (R Z4301 u26 26) u90 90) u120 120),Z440,Z440⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5330 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2036,(R Z6848 u98 98),Z2036,Z2036⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7499 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4768 u26 26) u90 90),Z579,Z579⟩,⟨Z1384,Z5421,Z1384,Z1384⟩,⟨(R Z2241 u111 111),Z6985,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3491,Z7714,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u48 Z762 48),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1730,(R (R Z5750 u120 120) u124 124),Z1730,Z1730⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7158,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4145 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z969,Z5218,Z969,Z969⟩,⟨Z1895,Z6741,Z1895,Z1895⟩,⟨Z2834,(R (R Z7354 u28 28) u98 98),Z2834,Z2834⟩⟩,⟨⟨Z488,Z4330,Z488,Z488⟩,⟨(R u71 Z1163 71),(R (R (R Z5360 u26 26) u90 90) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6877,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z595,(R (R (R Z4798 u26 26) u90 90) u127 127),Z595,Z595⟩,⟨(R Z1473 u61 61),(R Z5485 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2262,(R Z7015 u98 98),Z2262,Z2262⟩,⟨Z3547,(R Z7749 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R Z7798 u98 98),(R u1 Z14 1)⟩,⟨Z644,(R Z4867 u127 127),Z644,Z644⟩,⟨(R Z1577 u32 32),(R Z5578 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7063,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R Z192 u84 84),Z3831,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u1 Z828 1),(R (R (R (R Z5085 u26 26) u84 84) u90 90) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1796,Z5803,Z1796,Z1796⟩,⟨Z2651,Z7218,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4255 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1058,Z5279,Z1058,Z1058⟩,⟨Z1937,Z6786,Z1937,Z1937⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7442 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z529,(R Z4582 u124 124),Z529,Z529⟩,⟨Z1235,(R (R Z5382 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6902,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3386,(R Z7632 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7835 u52 52),(R u65 Z30 65)⟩,⟨Z679,(R Z4934 u120 120),Z679,Z679⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5671 u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u48 (R u47 Z2459 47) 48),Z7103,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩⟩,⟨⟨Z272,Z3883,Z272,Z272⟩,⟨(R Z885 u26 26),(R Z5153 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1825,Z5853,Z1825,Z1825⟩,⟨(R (R Z2715 u84 84) u120 120),Z7258,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4279 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 Z1084 30),(R (R Z5316 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6831 u98 98),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u57 Z3021 57),Z7468,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z559,(R Z4712 u120 120),Z559,Z559⟩,⟨(R Z1365 u28 28),(R (R (R Z5406 u26 26) u90 90) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2217,Z6955,Z2217,Z2217⟩,⟨Z3441,(R Z7692 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u47 (R u7 Z720 7) 47),Z4961,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1703 65),(R Z5714 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4018,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z938,(R (R Z5198 u26 26) u90 90),Z938,Z938⟩,⟨Z1862,Z6724,Z1862,Z1862⟩,⟨(R (R Z2767 u118 118) u125 125),Z7286,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z455,(R (R (R Z4305 u26 26) u90 90) u124 124),Z455,Z455⟩,⟨(R u7 Z1132 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2044 48),(R Z6854 u52 52),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u47 Z3228 47),(R Z7512 u28 28),(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨Z583,(R (R Z4784 u26 26) u90 90),Z583,Z583⟩,⟨Z1389,Z5450,Z1389,Z1389⟩,⟨Z2245,Z6991,Z2245,Z2245⟩,⟨Z3503,(R Z7728 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z157,Z3789,Z157,Z157⟩,⟨(R u48 Z776 48),(R Z5063 u84 84),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1734,(R Z5759 u124 124),Z1734,Z1734⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7168 u52 52),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4172 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z982,Z5230,Z982,Z982⟩,⟨Z1902,Z6749,Z1902,Z1902⟩,⟨Z2842,Z7378,Z2842,Z2842⟩⟩,⟨⟨(R Z492 u90 90),Z4348,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u71 Z1171 71),(R (R Z5364 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z6884,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,(R Z7588 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z599,Z4809,Z599,Z599⟩,⟨Z1490,(R Z5501 u124 124),Z1490,Z1490⟩,⟨Z2277,Z7027,Z2277,Z2277⟩,⟨Z3579,(R Z7754 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7808 u98 98),(R u1 Z18 1)⟩,⟨Z650,(R Z4875 u127 127),Z650,Z650⟩,⟨(R u96 Z1581 96),(R (R Z5585 u120 120) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z7074 u98 98),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z847 65),(R Z5097 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,(R Z5809 u124 124),Z1805,Z1805⟩,⟨Z2657,Z7237,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4260 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1067,(R Z5302 u127 127),Z1067,Z1067⟩,⟨Z1954,(R Z6796 u28 28),Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R Z7446 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z541,Z4630,Z541,Z541⟩,⟨(R u121 Z1274 121),(R (R (R Z5387 u26 26) u90 90) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z6919,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3412,(R Z7641 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7845,(R u65 Z34 65)⟩,⟨(R Z699 u94 94),(R (R Z4940 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5684 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7117,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩⟩,⟨⟨Z287,Z3915,Z287,Z287⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5168 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R (R Z5862 u124 124) u127 127),Z1833,Z1833⟩,⟨Z2719,Z7264,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4289 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1093 30),(R (R Z5321 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6837 u52 52),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u57 Z3031 57),Z7479,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4730 u124 124) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1372,(R (R (R Z5410 u26 26) u90 90) u124 124),Z1372,Z1372⟩,⟨Z2225,Z6967,Z2225,Z2225⟩,⟨Z3447,Z7698,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z733 71),(R Z5019 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1717,Z5721,Z1717,Z1717⟩,⟨(R u121 Z2550 121),Z7144,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4058 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z943,(R (R Z5203 u26 26) u90 90),Z943,Z943⟩,⟨(R Z1867 u98 98),Z6731,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2825,Z7294,Z2825,Z2825⟩⟩,⟨⟨Z467,(R (R (R Z4309 u26 26) u90 90) u127 127),Z467,Z467⟩,⟨(R u7 Z1141 7),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,(R Z6859 u98 98),Z2053,Z2053⟩,⟨Z3318,(R Z7527 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z587,(R (R Z4789 u26 26) u90 90),Z587,Z587⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨(R u48 Z2253 48),(R Z6996 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3517,(R (R Z7739 u28 28) u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z162,Z3806,Z162,Z162⟩,⟨(R u96 Z790 96),(R Z5069 u84 84),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1765,Z5779,Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z7183,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4187 u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z5250,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1909,Z6757,Z1909,Z1909⟩,⟨Z2851,(R Z7409 u52 52),Z2851,Z2851⟩⟩,⟨⟨Z500,(R Z4362 u124 124),Z500,Z500⟩,⟨Z1177,(R (R Z5369 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u121 Z2112 121),Z6888,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z621,Z4839,Z621,Z621⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5541 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7036 u52 52),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3606,(R Z7762 u28 28),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7771 u98 98),(R u1 Z5 1)⟩,⟨Z629,Z4850,Z629,Z629⟩,⟨(R (R u30 (R Z1521 u26 26) 30) u32 32),Z5551,(R (R u30 (R Z1521 u26 26) 30) u32 32),(R (R u30 (R Z1521 u26 26) 30) u32 32)⟩,⟨(R u47 Z2306 47),Z7048,(R u47 Z2306 47),(R u47 Z2306 47)⟩⟩,⟨⟨Z178,Z3824,Z178,Z178⟩,⟨(R Z806 u112 112),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1788,(R (R Z5786 u120 120) u124 124),Z1788,Z1788⟩,⟨Z2643,(R Z7194 u98 98),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),Z4211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1044,Z5263,Z1044,Z1044⟩,⟨Z1921,(R Z6769 u28 28),Z1921,Z1921⟩,⟨(R Z2874 u120 120),Z7423,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z517,Z4397,Z517,Z517⟩,⟨(R Z1203 u32 32),(R (R Z5374 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6893 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,(R Z7605 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,Z7823,(R u65 Z23 65)⟩,⟨Z657,(R (R (R Z4905 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨Z1591,(R Z5661 u124 124),Z1591,Z1591⟩,⟨(R u48 (R u47 Z2411 47) 48),Z7081,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z856 65),(R Z5111 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,(R (R Z5815 u120 120) u127 127),Z1816,Z1816⟩,⟨Z2662,Z7244,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4271 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1075,(R Z5308 u124 124),Z1075,Z1075⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z6810 u98 98),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7454,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,(R Z4690 u127 127),Z547,Z547⟩,⟨(R Z1282 u90 90),(R (R Z5393 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6935,Z2189,Z2189⟩,⟨Z3425,Z7672,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z705,(R (R Z4946 u26 26) u90 90),Z705,Z705⟩,⟨(R u1 Z1669 1),(R Z5701 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2516 57),Z7123,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z292,(R (R Z3985 u26 26) u90 90),Z292,Z292⟩,⟨Z917,(R (R Z5187 u84 84) u120 120),Z917,Z917⟩,⟨Z1849,(R (R Z5871 u124 124) u127 127),Z1849,Z1849⟩,⟨(R (R Z2743 u54 54) u61 61),Z7273,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4298 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1114,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z6844 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z7488 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z576,(R (R (R Z4752 u26 26) u84 84) u90 90),Z576,Z576⟩,⟨Z1378,(R (R (R (R Z5415 u26 26) u90 90) u120 120) u124 124),Z1378,Z1378⟩,⟨(R Z2238 u111 111),Z6981,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3472,(R Z7707 u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z748 71),(R (R Z5054 u120 120) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1725,(R Z5741 u124 124),Z1725,Z1725⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7153,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z966 u84 84),Z5208,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z6737,Z1879,Z1879⟩,⟨Z2830,(R Z7322 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z481,Z4322,Z481,Z481⟩,⟨(R u7 Z1149 7),(R (R Z5357 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z6869,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3323,(R Z7559 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z592,(R (R Z4795 u26 26) u90 90),Z592,Z592⟩,⟨(R u30 Z1455 30),Z5476,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u48 Z2259 48),(R Z7007 u52 52),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3528,(R (R Z7744 u28 28) u98 98),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7787,(R u1 Z11 1)⟩,⟨Z637,Z4863,Z637,Z637⟩,⟨Z1571,(R Z5574 u120 120),Z1571,Z1571⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7057,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z189,Z3828,Z189,Z189⟩,⟨(R u1 Z823 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,Z5791,Z1792,Z1792⟩,⟨Z2647,(R Z7200 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z341 7),(R Z4249 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1053,(R Z5274 u120 120),Z1053,Z1053⟩,⟨Z1925,Z6782,Z1925,Z1925⟩,⟨Z2888,Z7435,Z2888,Z2888⟩⟩,⟨⟨Z523,Z4472,Z523,Z523⟩,⟨(R u96 Z1210 96),(R (R (R Z5379 u26 26) u90 90) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2131,Z6897,Z2131,Z2131⟩,⟨Z3382,(R Z7625 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,Z7829,(R u65 Z27 65)⟩,⟨(R u30 Z664 30),Z4926,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5668,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u47 Z2417 47),Z7096,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z876,(R Z5140 u84 84),Z876,Z876⟩,⟨Z1820,(R Z5834 u127 127),Z1820,Z1820⟩,⟨Z2695,(R Z7253 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4275 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1079,(R (R Z5312 u124 124) u127 127),Z1079,Z1079⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6816 u52 52),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z3018,(R Z7464 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z553,(R Z4704 u124 124),Z553,Z553⟩,⟨Z1361,(R (R Z5403 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u47 Z2200 47),Z6941,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3434,(R (R Z7689 u28 28) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u47 (R u7 Z714 7) 47),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u65 Z1698 65),(R (R Z5706 u120 120) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R (R Z7129 u28 28) u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3994,Z296,Z296⟩,⟨Z926,(R (R Z5194 u26 26) u90 90),Z926,Z926⟩,⟨Z1853,Z6716,Z1853,Z1853⟩,⟨Z2761,Z7282,Z2761,Z2761⟩⟩,⟨⟨Z444,(R (R (R Z4302 u26 26) u90 90) u120 120),Z444,Z444⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5331 u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 Z2038 48),Z6849,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7502 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4774,Z580,Z580⟩,⟨Z1385,(R Z5428 u120 120),Z1385,Z1385⟩,⟨Z2242,Z6987,Z2242,Z2242⟩,⟨Z3498,Z7717,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u48 Z765 48),(R Z5059 u84 84),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1731,(R (R Z5752 u124 124) u127 127),Z1731,Z1731⟩,⟨(R (R Z2608 u118 118) u122 122),Z7159,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4149 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z971,(R Z5219 u120 120),Z971,Z971⟩,⟨Z1897,Z6743,Z1897,Z1897⟩,⟨Z2836,(R Z7355 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z489 u90 90),Z4334,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u71 Z1165 71),(R (R (R Z5361 u26 26) u90 90) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z6879 u52 52),Z2083,Z2083⟩,⟨Z3335,(R Z7578 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z596,Z4802,Z596,Z596⟩,⟨Z1484,Z5495,Z1484,Z1484⟩,⟨Z2266,Z7017,Z2266,Z2266⟩,⟨Z3550,(R Z7750 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7799 u98 98),(R u1 Z15 1)⟩,⟨Z646,Z4868,Z646,Z646⟩,⟨(R Z1578 u32 32),(R Z5580 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7069,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨Z194,Z3833,Z194,Z194⟩,⟨(R u65 Z840 65),(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z5804 u120 120),Z1797,Z1797⟩,⟨Z2652,Z7227,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4256 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1060,(R Z5283 u124 124),Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),Z6788,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7443,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,(R Z4586 u127 127),Z535,Z535⟩,⟨(R u57 Z1248 57),(R (R Z5384 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6913,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3388,Z7634,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,Z7836,(R u65 Z31 65)⟩,⟨Z680,(R Z4935 u124 124),Z680,Z680⟩,⟨(R u96 Z1649 96),Z5672,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z7105 u52 52),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩⟩,⟨⟨Z284,Z3895,Z284,Z284⟩,⟨(R Z889 u26 26),(R Z5161 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1827,(R Z5854 u120 120),Z1827,Z1827⟩,⟨(R (R Z2716 u84 84) u124 124),Z7260,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨Z410,(R (R Z4282 u26 26) u90 90),Z410,Z410⟩,⟨(R u30 Z1087 30),(R (R Z5317 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1993 7),Z6832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7469,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,(R Z4716 u124 124),Z561,Z561⟩,⟨Z1368,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1368,Z1368⟩,⟨Z2219,(R Z6957 u52 52),Z2219,Z2219⟩,⟨Z3443,(R Z7693 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z722 7),Z4962,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5715 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z7140,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4030,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z940,(R (R Z5199 u26 26) u90 90),Z940,Z940⟩,⟨Z1863,Z6725,Z1863,Z1863⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7288 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z458,(R (R (R Z4306 u26 26) u90 90) u124 124),Z458,Z458⟩,⟨(R u7 Z1135 7),(R (R Z5336 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2045 48),(R Z6856 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u47 Z3231 47),Z7518,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z584,(R (R Z4785 u26 26) u90 90),Z584,Z584⟩,⟨Z1390,(R Z5451 u120 120),Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R (R Z6993 u28 28) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3505,Z7729,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3801,Z158,Z158⟩,⟨(R Z779 u32 32),(R Z5064 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1735,(R Z5760 u127 127),Z1735,Z1735⟩,⟨Z2613,Z7169,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),(R Z4176 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5231,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1903,Z6753,Z1903,Z1903⟩,⟨Z2848,Z7398,Z2848,Z2848⟩⟩,⟨⟨Z493,Z4352,Z493,Z493⟩,⟨(R u71 Z1172 71),(R (R Z5365 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z6885,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,(R (R Z7589 u28 28) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z4810 u120 120),Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5502 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2283,(R Z7029 u52 52),Z2283,Z2283⟩,⟨Z3591,(R (R Z7757 u28 28) u52 52),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z7810 u52 52) u98 98),(R u65 Z19 65)⟩,⟨Z651,(R Z4882 u127 127),Z651,Z651⟩,⟨(R u96 Z1582 96),Z5653,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z7075,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z849 65),(R Z5103 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5810 u127 127),Z1808,Z1808⟩,⟨Z2658,(R Z7238 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4266 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z6802,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7448 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z543,Z4632,Z543,Z543⟩,⟨(R u121 Z1276 121),(R (R (R Z5388 u26 26) u90 90) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6924 u98 98),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3413,(R (R Z7644 u28 28) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3694,(R Z7848 u52 52),Z35⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4941 u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5686 u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2507,(R Z7118 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z288,Z3931,Z288,Z288⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5169 u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R Z5864 u124 124),Z1836,Z1836⟩,⟨Z2735,(R Z7265 u98 98),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4291 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1099 u54 54),(R (R Z5322 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2007 71),(R Z6839 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R Z7481 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4732 u124 124) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1373,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1373,Z1373⟩,⟨Z2230,(R Z6969 u52 52),Z2230,Z2230⟩,⟨Z3449,Z7700,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3760,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u71 Z736 71),Z5023,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,(R Z5723 u124 124),Z1718,Z1718⟩,⟨(R u121 Z2551 121),(R Z7145 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4059 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z954,(R (R Z5204 u26 26) u90 90),Z954,Z954⟩,⟨(R Z1868 u98 98),Z6732,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2826,Z7296,Z2826,Z2826⟩⟩,⟨⟨Z470,(R (R (R Z4310 u26 26) u90 90) u127 127),Z470,Z470⟩,⟨(R u7 Z1143 7),(R (R Z5352 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,(R (R Z6861 u52 52) u98 98),Z2057,Z2057⟩,⟨Z3319,(R (R Z7529 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨Z588,(R (R Z4790 u26 26) u90 90),Z588,Z588⟩,⟨(R u96 Z1426 96),Z5464,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 Z2254 48),(R Z6997 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3519,(R Z7740 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3818,Z163,Z163⟩,⟨Z795,(R (R Z5070 u84 84) u120 120),Z795,Z795⟩,⟨Z1770,(R Z5780 u120 120),Z1770,Z1770⟩,⟨(R Z2637 u52 52),Z7184,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4189 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5255 u120 120),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1911,Z6759,Z1911,Z1911⟩,⟨Z2863,Z7412,Z2863,Z2863⟩⟩,⟨⟨Z503,(R Z4364 u124 124),Z503,Z503⟩,⟨Z1182,(R (R (R Z5370 u26 26) u90 90) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6889,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z623,Z4840,Z623,Z623⟩,⟨(R Z1499 u125 125),Z5542,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2292 u124 124),Z7038,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3608,(R (R Z7764 u28 28) u52 52),Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7772 u98 98),(R u1 Z6 1)⟩,⟨Z631,(R Z4856 u120 120),Z631,Z631⟩,⟨Z1553,Z5553,Z1553,Z1553⟩,⟨(R u47 Z2310 47),Z7049,(R u47 Z2310 47),(R u47 Z2310 47)⟩⟩,⟨⟨Z182,Z3825,Z182,Z182⟩,⟨Z811,(R (R (R Z5078 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨Z1789,(R (R Z5787 u120 120) u127 127),Z1789,Z1789⟩,⟨Z2644,Z7195,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z4223,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1046,(R Z5267 u127 127),Z1046,Z1046⟩,⟨Z1922,Z6774,Z1922,Z1922⟩,⟨(R (R Z2875 u120 120) u127 127),Z7427,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z518,Z4402,Z518,Z518⟩,⟨Z1205,(R (R Z5376 u26 26) u90 90),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z6894,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,(R Z7607 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3663,(R Z7825 u52 52),(R u65 Z24 65)⟩,⟨(R u30 Z658 30),(R Z4906 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1605 u127 127),(R Z5662 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u47 Z2412 47),Z7082,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z859,(R (R Z5112 u84 84) u120 120),Z859,Z859⟩,⟨Z1817,(R (R Z5816 u124 124) u127 127),Z1817,Z1817⟩,⟨Z2663,Z7247,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4272 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1076,(R Z5309 u127 127),Z1076,Z1076⟩,⟨Z1977,Z6811,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z7459 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,Z4696,Z548,Z548⟩,⟨Z1341,(R (R (R Z5394 u26 26) u90 90) u120 120),Z1341,Z1341⟩,⟨(R u47 Z2194 47),(R Z6936 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3427,Z7673,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z707 7),(R (R Z4947 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5702 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z7124,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,(R (R Z3986 u26 26) u90 90),Z293,Z293⟩,⟨Z919,(R (R Z5189 u84 84) u127 127),Z919,Z919⟩,⟨Z1850,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1850,Z1850⟩,⟨(R (R Z2744 u54 54) u61 61),Z7274,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4299 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1123 u94 94),(R (R Z5328 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z6846 u28 28) u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),(R Z7491 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z577,(R Z4754 u84 84),Z577,Z577⟩,⟨Z1379,(R (R (R (R Z5416 u26 26) u90 90) u120 120) u127 127),Z1379,Z1379⟩,⟨Z2239,(R Z6982 u28 28),Z2239,Z2239⟩,⟨Z3473,(R Z7708 u98 98),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z754 u111 111),(R (R Z5055 u120 120) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1726,(R Z5742 u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7154,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z967 u84 84),Z5211,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z6738 u28 28),Z1893,Z1893⟩,⟨Z2831,(R Z7343 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z484,Z4323,Z484,Z484⟩,⟨(R u71 Z1158 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6874,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3324,(R Z7562 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z593,(R (R (R Z4796 u26 26) u90 90) u120 120),Z593,Z593⟩,⟨Z1458,(R Z5479 u124 124),Z1458,Z1458⟩,⟨(R u48 Z2260 48),(R Z7012 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3545,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7792 u52 52),(R u1 Z12 1)⟩,⟨Z638,(R Z4865 u120 120),Z638,Z638⟩,⟨Z1572,(R Z5576 u127 127),Z1572,Z1572⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7060 u98 98),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R Z190 u84 84),Z3829,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u1 Z825 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1793,(R Z5793 u120 120),Z1793,Z1793⟩,⟨Z2648,(R Z7213 u52 52),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z342 7),(R Z4251 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1054,(R Z5275 u124 124),Z1054,Z1054⟩,⟨Z1928,(R Z6783 u28 28),Z1928,Z1928⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7437,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z525,Z4478,Z525,Z525⟩,⟨(R u96 Z1222 96),(R (R (R Z5380 u26 26) u90 90) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2136,(R Z6899 u52 52),Z2136,Z2136⟩,⟨Z3384,(R Z7628 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7832 u52 52),(R u65 Z28 65)⟩,⟨(R u30 Z666 30),Z4927,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u96 Z1640 96),(R Z5669 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 Z2418 47),(R Z7097 u28 28),(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨Z877,(R Z5144 u84 84),Z877,Z877⟩,⟨Z1822,(R (R Z5836 u120 120) u127 127),Z1822,Z1822⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7255 u28 28) u52 52),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4276 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1081 30),(R (R Z5313 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1987 7),(R Z6819 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R (R Z7466 u52 52) u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z555,(R Z4706 u127 127),Z555,Z555⟩,⟨(R Z1363 u28 28),(R (R Z5404 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2206 47),Z6942,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3437,(R Z7690 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z716 7),(R (R (R Z4951 u26 26) u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5707 u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R Z7132 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z298,Z4002,Z298,Z298⟩,⟨Z932,(R (R Z5196 u26 26) u90 90),Z932,Z932⟩,⟨Z1854,(R Z6721 u28 28),Z1854,Z1854⟩,⟨Z2764,Z7283,Z2764,Z2764⟩⟩,⟨⟨Z447,(R (R (R Z4303 u26 26) u90 90) u120 120),Z447,Z447⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5332 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u48 Z2041 48),Z6851,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7508,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z581,(R Z4782 u124 124),Z581,Z581⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨(R u48 Z2243 48),Z6988,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3500,Z7719,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u48 Z771 48),(R Z5061 u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1732,Z5756,Z1732,Z1732⟩,⟨(R (R Z2610 u98 98) u122 122),Z7163,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z973,(R Z5221 u127 127),Z973,Z973⟩,⟨Z1899,Z6744,Z1899,Z1899⟩,⟨Z2838,(R (R Z7360 u28 28) u52 52),Z2838,Z2838⟩⟩,⟨⟨(R Z490 u90 90),Z4337,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u71 Z1167 71),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6880,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨Z597,Z4805,Z597,Z597⟩,⟨Z1485,(R Z5496 u120 120),Z1485,Z1485⟩,⟨Z2270,Z7018,Z2270,Z2270⟩,⟨Z3572,(R (R Z7752 u28 28) u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R (R Z7801 u52 52) u98 98),(R u1 Z16 1)⟩,⟨Z647,(R Z4873 u120 120),Z647,Z647⟩,⟨Z1579,(R Z5581 u120 120),Z1579,Z1579⟩,⟨(R u48 (R u47 Z2402 47) 48),Z7071,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z5805 u124 124),Z1799,Z1799⟩,⟨Z2655,Z7233,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4258 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1062,(R Z5284 u127 127),Z1062,Z1062⟩,⟨(R (R Z1948 u46 46) u54 54),Z6789,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7444 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z538,(R Z4614 u124 124),Z538,Z538⟩,⟨(R u57 Z1250 57),(R (R Z5385 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6915 u52 52),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3390,Z7636,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7838 u52 52),(R u65 Z32 65)⟩,⟨Z683,(R (R Z4937 u26 26) u90 90),Z683,Z683⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5678 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z7106,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩⟩,⟨⟨Z285,(R Z3903 u84 84),Z285,Z285⟩,⟨Z897,(R (R Z5164 u84 84) u127 127),Z897,Z897⟩,⟨Z1829,(R Z5856 u127 127),Z1829,Z1829⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7261,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4283 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,(R (R Z5318 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6834,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u57 Z3029 57),Z7470,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,(R (R Z4724 u120 120) u124 124),Z564,Z564⟩,⟨Z1369,(R (R Z5408 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2223,(R Z6961 u28 28),Z2223,Z2223⟩,⟨Z3445,(R (R Z7695 u28 28) u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u47 (R u7 Z723 7) 47),Z5007,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R Z1706 u98 98),Z5717,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2547 121),Z7141,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4042 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z941,(R (R Z5200 u26 26) u90 90),Z941,Z941⟩,⟨Z1864,Z6726,Z1864,Z1864⟩,⟨(R (R Z2770 u118 118) u125 125),Z7289,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4307 u26 26) u90 90) u124 124),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u7 Z1137 7),(R (R (R Z5337 u26 26) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2047 48),(R Z6857 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7520 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z585,(R (R Z4787 u26 26) u90 90),Z585,Z585⟩,⟨Z1391,(R Z5452 u124 124),Z1391,Z1391⟩,⟨(R u48 Z2248 48),(R Z6994 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3506,(R Z7732 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3803,Z160,Z160⟩,⟨Z785,(R Z5065 u84 84),Z785,Z785⟩,⟨Z1736,(R Z5777 u124 124),Z1736,Z1736⟩,⟨Z2632,(R Z7172 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4180 u84 84) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z993 u52 52),(R Z5232 u120 120),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1905,(R Z6754 u28 28),Z1905,Z1905⟩,⟨Z2849,Z7400,Z2849,Z2849⟩⟩,⟨⟨Z496,Z4356,Z496,Z496⟩,⟨(R u71 Z1174 71),(R (R Z5367 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6886,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z615,Z4821,Z615,Z615⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5507 u120 120) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2289 u112 112) u124 124),Z7030,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3598,(R Z7759 u28 28),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R Z7811 u98 98),(R u65 Z20 65)⟩,⟨Z652,(R Z4893 u127 127),Z652,Z652⟩,⟨(R u96 Z1584 96),Z5655,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z7077,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z851 65),(R Z5104 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,(R Z5811 u120 120),Z1813,Z1813⟩,⟨Z2659,Z7239,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4267 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1072,(R Z5304 u120 120),Z1072,Z1072⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6804 u52 52),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7449 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z544,(R Z4646 u127 127),Z544,Z544⟩,⟨(R u121 Z1277 121),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6925,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3415,(R Z7645 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R Z7851 u52 52),(R u1 Z36 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4942 u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1659,(R Z5696 u124 124),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7119,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z3955,Z289,Z289⟩,⟨(R Z913 u84 84),(R Z5183 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u52 52),(R (R Z5866 u120 120) u124 124),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2738,(R Z7267 u98 98),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4294 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1103,(R (R Z5323 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R (R Z6840 u28 28) u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7482,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z573,(R (R Z4735 u26 26) u90 90),Z573,Z573⟩,⟨Z1375,(R (R (R Z5412 u26 26) u90 90) u120 120),Z1375,Z1375⟩,⟨Z2235,Z6971,Z2235,Z2235⟩,⟨Z3469,Z7701,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u71 Z739 71),(R Z5028 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,(R Z5724 u127 127),Z1720,Z1720⟩,⟨Z2556,(R Z7147 u98 98),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),Z4097,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z958,(R (R (R Z5205 u26 26) u90 90) u120 120),Z958,Z958⟩,⟨(R Z1870 u98 98),Z6733,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2827,(R Z7299 u98 98),Z2827,Z2827⟩⟩,⟨⟨Z473,(R (R (R Z4311 u26 26) u90 90) u127 127),Z473,Z473⟩,⟨(R u7 Z1145 7),(R (R Z5353 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,Z6864,Z2069,Z2069⟩,⟨Z3320,(R Z7537 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z589,(R (R Z4791 u26 26) u90 90),Z589,Z589⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5468,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u48 Z2255 48),(R (R Z6999 u28 28) u52 52),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3521,(R (R Z7741 u28 28) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,⟨(R u96 Z796 96),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1771,(R Z5782 u127 127),Z1771,Z1771⟩,⟨(R Z2638 u52 52),(R Z7186 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z334,(R (R Z4190 u26 26) u90 90),Z334,Z334⟩,⟨Z1023,(R Z5256 u124 124),Z1023,Z1023⟩,⟨Z1914,Z6760,Z1914,Z1914⟩,⟨Z2864,(R Z7413 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z505,(R Z4366 u127 127),Z505,Z505⟩,⟨Z1189,(R (R (R Z5371 u26 26) u90 90) u124 124),Z1189,Z1189⟩,⟨(R u121 Z2117 121),Z6890,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R (R Z7595 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z4846 u120 120),Z625,Z625⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5546,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7042,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3609,(R Z7765 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41694 ok41694)
