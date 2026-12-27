import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s32435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 918820090991247388) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 981890280339488832) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 837769590141796392) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1080989263351119972) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 6051225691885624573972) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1103486373316771876) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 738672809240461334) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897477251082) (lf 1080980466318344203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 66524816023593) (lf 125352782102580) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885015) (lf 5534689829625983565832) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 8191102056431446442020) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 8855274910680699322396) (lf 125355869642884) (lf 125355869642884)) (node (lf 15369674949) (lf 9150566957436944203852) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820014244) (lf 8781316788803793485836) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112710479126669) (lf 85771235426332) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 963875879145439272) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1103490769484300296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143398363182) (lf 7010501419716539875348) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3557007381) (lf 136348770959412) (lf 3557007381) (lf 3557007381)) (node (lf 1387139475112869908) (lf 9150611975841031946284) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 1103478677137915946) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781943) (lf 7969885235038023893014) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 1117012563415990362) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 918834387998048310) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 6493929528659879837704) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 855774096133701668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 963856090620674076) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 8486529211176512684116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 765688905285763084) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 85770967695388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1117009263874179112) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1103466581033435156) (lf 7449862223) (lf 7449862223)) (node (lf 7584161873) (lf 828743702276407316) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782145171) (lf 963872584167505978) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 963872580610506804) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 134702523285560) (lf 48934106488855) (lf 48934106488855)) (node (lf 16376496348) (lf 6272631660065350516762) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214846491) (lf 1117019159478976523) (lf 2214846491) (lf 2214846491)) (node (lf 96114251522628260181950494) (lf 1116992771602710582) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 882780298318970888) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 7969822193439333613606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 1026915279751708712) (lf 57727649128457) (lf 57727649128457)) (node (lf 118761216049288) (lf 1035945570495938646) (lf 118761216049288) (lf 118761216049288)) (node (lf 13282160193960349040680) (lf 7674674273965792755724) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187857) (lf 126452897726504) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 1117019159478976552) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448525) (lf 1103483073842315286) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 7969687076654419230742) (lf 811059) (lf 811059))) (node (node (lf 5973155863) (lf 1116998269764829248) (lf 5973155863) (lf 5973155863)) (node (lf 9076653868811560468630) (lf 1026937269984591924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 134704670769240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 828753594659684384) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 837755296490520604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953509409) (lf 1080966173606936634) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967087321) (lf 8781397851398063046664) (lf 14967087321) (lf 14967087321)) (node (lf 3309873) (lf 882806689014251576) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3277119) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 1080949679992504348) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1026926276613275712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 6124985642184786214924) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 1026920777309929512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 1117019159881777254) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 693635713455046676) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 100064618266676) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880016) (lf 9150503889449974857772) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698586323) (lf 1103496268921569316) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7969741119849947774998) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 116557293273172) (lf 120407194837147) (lf 120407194837147)) (node (lf 12886417590) (lf 131949851967540) (lf 12886417590) (lf 12886417590)) (node (lf 2040025) (lf 6124985639985762959368) (lf 2040025) (lf 2040025)) (node (lf 3227927) (lf 7010528450110397169700) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 864776898818342940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 7453160222693544607756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 819740903416971292) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 105561572507688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1103503963624030216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 738671709728833556) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670547) (lf 954863185621057590) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 9150666019036560490540) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 1103489672657010736) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147481) (lf 972859989864153110) (lf 8121147481) (lf 8121147481))) (node (node (lf 1279039888305635340) (lf 1035953267681312868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155389082) (lf 8486466144289054965814) (lf 104466155389082) (lf 104466155389082)) (node (lf 990912328639266970) (lf 7305586267904576503816) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 1071946878650482724) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 1026906485403975708) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564335815) (lf 9150621005030519259220) (lf 14564335815) (lf 14564335815)) (node (lf 1108016365720617126) (lf 6272631652368769122316) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433745) (lf 9328558120) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1080981565829988392) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1103478675661520916) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 8191246162823429537812) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870385950048390) (lf 1116994971498381370) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841255) (lf 954868679756480564) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110882003) (lf 1103512763743715396) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884494345342271550) (lf 6272640667264605274138) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080595991) (lf 1117024658043895920) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 918836587021303866) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913148743045081579550) (lf 6493992579054663139336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 855775195645329446) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 94566456066088) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175256455500821782538) (lf 8855464095949909688410) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906660523) (lf 8781559983183671934988) (lf 15906660523) (lf 15906660523))) (node (node (lf 5435957261) (lf 131948911853579) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 136347898544168) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948559) (lf 134700510019610) (lf 16174948559) (lf 16174948559)) (node (lf 2007267) (lf 792716001010778134) (lf 2007267) (lf 2007267))) (node (node (lf 3825377289) (lf 1026932871938015243) (lf 3825377289) (lf 3825377289)) (node (lf 3825655861) (lf 116556688949300) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 5460866824533992112136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 101162049536032) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 1035913683047612444) (lf 1335331) (lf 1335331)) (node (lf 12953567408) (lf 8412670166292385923136) (lf 12953567408) (lf 12953567408)) (node (lf 14899970264) (lf 6789194527430081380360) (lf 14899970264) (lf 14899970264)) (node (lf 3424565) (lf 972878681561825336) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 7084369465202851627036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 1080969472141819968) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603336999258325028) (lf 7010429357724455305228) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 100064014286888) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082829) (lf 1103464381204840456) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 792714901499150356) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 117656804573236) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 8412679162496524402732) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1103512761596231716) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 7969786155846221561878) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073901723) (lf 1035945571099918422) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 7969660047360073564168) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 7305703376888051138596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3539277) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 8486457122796149047324) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664488512300269574) (lf 1117004866230616140) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214755541699262988326) (lf 6051225687487578062860) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046280383705464964) (lf 963856091493089308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 1026932871938015272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1103475376589717516) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 7969741118750436147220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116558702747794) (lf 981884783653765174) (lf 116558702747794) (lf 116558702747794)) (node (lf 93696104730989123407855654) (lf 918834384642424884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 1103500667773452336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543862660726840) (lf 738675003700281370) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 121506572230797) (lf 1117018060974129252) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 981884782781349942) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 6051225685288554807304) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 7305703377987562766374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 1080949680932519964) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027366537) (lf 1117009264277127252) (lf 14027366537) (lf 14027366537)) (node (lf 57731273498665) (lf 6494001588452941152268) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695883) (lf 105557411561483) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1080983764853276712) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1103492969312894996) (lf 14966972615) (lf 14966972615)) (node (lf 132507124990128) (lf 936830093333495828) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1543675913) (lf 918839882200645643) (lf 1543675913) (lf 1543675913)) (node (lf 135802505322663) (lf 1116998268757737524) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 134703462809670) (lf 122610110881943) (lf 122610110881943)) (node (lf 991345) (lf 828747000811290650) (lf 991345) (lf 991345))) (node (node (lf 6375596055) (lf 131949851967499) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 8043744288718243676218) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070935) (lf 738665112659066888) (lf 14967070935) (lf 14967070935)) (node (lf 3440941) (lf 999890383721447462) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 116553870114856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980291) (lf 1035947769519194202) (lf 13758980291) (lf 13758980291)) (node (lf 16040681643) (lf 6124994653782087483412) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 9060728872) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 963864884029063212) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16174948557) (lf 134703462531104) (lf 16174948557) (lf 16174948557)) (node (lf 2023635) (lf 82470351667222) (lf 2023635) (lf 2023635))) (node (node (lf 5972959241) (lf 1117004865827602443) (lf 5972959241) (lf 5972959241)) (node (lf 8120639543) (lf 1117010363385823284) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 6051162634893771505672) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 118754235842592) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 774704901304713244) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 954868682575216704) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8781442887394336833544) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 8781650087062056714310) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 9150404801462079504412) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182403) (lf 954875279644983372) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 7674512144379207122956) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 1080966172666970152) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1103478674856214536) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856897071) (lf 972858889278324756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013756563) (lf 126453166161972) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 1103489671985922086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 7969849206241004863510) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539944263818) (lf 117656200593419) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414162721943142426) (lf 9150449851752004452406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733373595) (lf 675614713043927048) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 7231952429390097743908) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 8412679153700431380508) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 9150548947436481200212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 7453178237092054122508) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 1080949681804935196) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 963886874261880872) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1103496267310956556) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 7231952420594004721684) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1080963973643681844) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1103489673193881656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 855768595756744730) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 120956816408716) (lf 125352782102539) (lf 120956816408716) (lf 120956816408716)) (node (lf 69823216705591) (lf 9150620988537844842550) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810589) (lf 747672307484590088) (lf 1810589) (lf 1810589)) (node (lf 3309863) (lf 7231952430489609371686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 918828887084204072) (lf 57728185999397) (lf 57728185999397)) (node (lf 972891882010476680) (lf 9150611998930776129622) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66528037642341) (lf 7674638245168773726220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433759) (lf 117656804573224) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1080989262411497512) (lf 16040452263) (lf 16040452263)) (node (lf 1513254010252525584) (lf 134700107366420) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974947) (lf 1071938082557460500) (lf 974947) (lf 974947))) (node (node (lf 3825475607) (lf 1026926274868150283) (lf 3825475607) (lf 3825475607)) (node (lf 9076653869361651925158) (lf 1035940071326974004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 134703731245130) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195139) (lf 855774093314916384) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 136348771008632) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 9150611983537613340730) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 6789149491433807593480) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 828759095439196208) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79174032212100) (lf 3342697) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452195) (lf 126450682724392) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 8855473108646722584676) (lf 14698504387) (lf 14698504387)) (node (lf 130857723052202) (lf 7010438369321756573716) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 11879456909) (lf 1035922479140667403) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 94566456131628) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712273) (lf 1103473179177041956) (lf 1712273) (lf 1712273)) (node (lf 1728691) (lf 6789140491931134230550) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 1026937272333533268) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639465) (lf 1117012562409111604) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 7231754255613330292744) (lf 14564384981) (lf 14564384981)) (node (lf 3326221) (lf 6789149506826970382372) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 8412490002516081475612) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9150548936441364922432) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7674728314962298044424) (lf 15369789635) (lf 15369789635)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3162431) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 963856087936040988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8486529200181396406336) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 5682263784414951669772) (lf 1859779) (lf 1859779))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 918834384642424872) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1117018060370149476) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 6125012668180596998164) (lf 1941709) (lf 1941709))) (node (node (lf 936845489248239752) (lf 94567060717612) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1080969475564880044) (lf 9150449846254446313516) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107603027) (lf 1103489671851704356) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 6494001593950499291158) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 1117019159478976564) (lf 8120705081) (lf 8120705081)) (node (lf 1777877) (lf 5682263782215928414216) (lf 1777877) (lf 1777877)) (node (lf 3293455) (lf 747687705076613156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 837755301054070812) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295801989) (lf 981896877409255500) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 5682272791614206427148) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 774704906874748956) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 1026926274868150312) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1103492968507588616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541343790) (lf 7305649324896429572116) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 5704491029) (lf 9060728884) (lf 5704491029) (lf 5704491029)) (node (lf 11363446580124630417428) (lf 1026915281496997932) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12544182333624451366932) (lf 1103500667370799146) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577650871) (lf 7674755344256643710998) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1117012562409111563) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 9150539923744552026166) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 6789077433839769534472) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522845) (lf 8191246171619522560036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027382981) (lf 8855464092651374805076) (lf 14027382981) (lf 14027382981)) (node (lf 1108016365720846502) (lf 972854491231813644) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 85770362912779) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 116556688949288) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 134700106776596) (lf 14027448523) (lf 14027448523)) (node (lf 7584161841) (lf 8781478922788425629716) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782210711) (lf 981886982677020730) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 1080966172666970164) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 134702925938750) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523735103) (lf 7010501423015074758682) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214846487) (lf 1117019160754192486) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 9150449853951027707962) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 972852292208558088) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 8191183122324250886182) (lf 3522857) (lf 3522857)))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (node (lf 57728185999369) (lf 1035922479140667432) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 828739304229896204) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140957193) (lf 126453166161960) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446959) (lf 126452293746728) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 1103500666028621846) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 693636812966674454) (lf 679987) (lf 679987))) (node (node (lf 2214764553) (lf 1116998268757737483) (lf 2214764553) (lf 2214764553)) (node (lf 1515577) (lf 1035944469373550644) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1103512765085892696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 972868784883023904) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 954848888546983964) (lf 2214830097) (lf 2214830097)) (node (lf 106115691389105) (lf 1116994970625966138) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967087313) (lf 6494019600652427411464) (lf 14967087313) (lf 14967087313)) (node (lf 3326257) (lf 891813888269008952) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 1116978477548339228) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 9150620994035402981440) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 6272559594774731063308) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1035927976698888232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920055308) (lf 1117024657439916144) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177901) (lf 738671705165398036) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 100064886702132) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863632) (lf 8412670155297269645356) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295916739) (lf 1103500666968145956) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 747680008495218710) (lf 8121147447) (lf 8121147447))) (node (node (lf 102814874558611) (lf 116556688949259) (lf 102814874558611) (lf 102814874558611)) (node (lf 136352328261814) (lf 136347898544180) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 6493920521460625080328) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7453250307880231714852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 8412634117704157593628) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182341) (lf 1035940072937799756) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 7674521151578461880332) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552966797) (lf 837755301926486044) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 954875276826345512) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 134699302060040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 8781388850795878055956) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670533) (lf 954863185889493046) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930791) (lf 1080958477025542188) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 1103490772168654896) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121032793) (lf 8781623039076013375510) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279038238836817932) (lf 1035953267949748324) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816283967642) (lf 8855401025763917086774) (lf 102816283967642) (lf 102816283967642)) (node (lf 999919527894007962) (lf 7969669054559328321544) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326241) (lf 6789167522324991524902) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 9150620974244193681436) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027382921) (lf 1035944470984310868) (lf 14027382921) (lf 14027382921)) (node (lf 9076870067985174806694) (lf 6789140486433576091660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 100064618266664) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1117010363385823272) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1103483073708097556) (lf 13893198023) (lf 13893198023)) (node (lf 132507191877809) (lf 891794097059708948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870386419851398) (lf 102263642112058) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642841239) (lf 963875879145439284) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 1103496271203270726) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040505) (lf 6789149501329412243482) (lf 1040505) (lf 1040505))) (node (node (lf 4228112411) (lf 1117024657037197323) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 7896161328929044070458) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 6789140484234552836104) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 100059182432296) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 9150612001129799385178) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906463915) (lf 5682272796012252938260) (lf 15906463915) (lf 15906463915))) (node (node (lf 2214731785) (lf 136348502523944) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446953) (lf 819749693805723692) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712333) (lf 134701180551200) (lf 1712333) (lf 1712333)) (node (lf 2007251) (lf 828744798566613014) (lf 2007251) (lf 2007251))) (node (node (lf 5972860937) (lf 1035940071326973963) (lf 5972860937) (lf 5972860937)) (node (lf 66524279136309) (lf 1026938369496236084) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 5534653800828964536328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 104460584468512) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 1080949679992406044) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 8486457142587358347328) (lf 106115624272048) (lf 106115624272048)) (node (lf 14899970256) (lf 7305703361494888349704) (lf 14899970256) (lf 14899970256)) (node (lf 3473717) (lf 999900279326097464) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 7822239228152575868956) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295802051) (lf 1116998269160849472) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727093284) (lf 7231790286609372577804) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 864793387331960872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871749) (lf 134699301470216) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 828743699054985236) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 117657073008692) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 8486466138791496826924) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1103475378334548006) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 792716004769005590) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 1117010364392734806) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 7822284278442500816950) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 8191020976244990836744) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 7969786163542802956324) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8855392004271011168284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 8412679184486756958292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526599) (lf 6125012663782550487052) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1035940071326973992) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103478675124649996) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 8191102047635353419796) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558232961156) (lf 1026920779927552054) (lf 116558232961156) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 954863182198259764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1103503966308384816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 747682203089240090) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506572181645) (lf 1117018059967332363) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956091) (lf 8486529194683838267446) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 7010456377123196321800) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 7969786164642314584102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 1116978477951549468) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564237449) (lf 9150566962934502342742) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642343) (lf 6789149493632830849036) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302663) (lf 112159514787880) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 1117012562409111592) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1103496267847827476) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919390896) (lf 8191327227616722354196) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825393685) (lf 954868679756480523) (lf 3825393685) (lf 3825393685)) (node (lf 135802505322647) (lf 105561572507700) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 1103496271471706186) (lf 119311441649815) (lf 119311441649815)) (node (lf 991297) (lf 747687700647411744) (lf 991297) (lf 991297))) (node (node (lf 6375858207) (lf 131950724497520) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 8855401027962940342330) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070927) (lf 8781388844198808289288) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 8781650069469870669862) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 117653515960360) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 9150666044325327929434) (lf 14698520779) (lf 14698520779)) (node (lf 15235375275) (lf 6272568606372032331796) (lf 15235375275) (lf 15235375275))) (node (node (lf 5436088337) (lf 8456044555) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 981879282806980652) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 134703730999328) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 6125057705276382412822) (lf 2023603) (lf 2023603))) (node (node (lf 5973155873) (lf 112159246762060) (lf 5973155873) (lf 5973155873)) (node (lf 35737953542185) (lf 117656200593460) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901719) (lf 6124949611188743929864) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 130849266532384) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 6715389547731715719196) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8412679173491640680512) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7969822176946659196936) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 972891875701358672) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 819740902544556060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295867589) (lf 8486466156383682871372) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820260004) (lf 7969660049559096819724) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577771) (lf 1116994970222805032) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 1103483072902791176) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 999880487445200916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 131950455947316) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 981879285223211052) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1103496269055787046) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 7453367393773962166294) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618172539877081226) (lf 117657073336406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11584834533905444192282) (lf 864791192469504054) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066955) (lf 6051207670890045292552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 7969822192339821985828) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8486466129995403804700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777987) (lf 963886876946251860) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 7969687071156861091852) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 1116978478555529244) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 1026937269984591912) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1103500665357533196) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 7305739396888977145876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838921751) (lf 1116992772475125814) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 1116992771199516724) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1103490772705525816) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 972862187813208090) (lf 2007277) (lf 2007277))) (node (node (lf 990878240020267148) (lf 1080990363466727526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96111964126363120197550110) (lf 1035927978309894198) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 765686706262507528) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 7305739406784581795878) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 954857684640038952) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362498449544) (lf 1026938371241181270) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129454227497) (lf 792710507210866700) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695903) (lf 119856096297000) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1117018059967332392) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540220432) (lf 1103512760522489876) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974931) (lf 6051225692985136201750) (lf 974931) (lf 974931))) (node (node (lf 5972959255) (lf 1035933474257109003) (lf 5972959255) (lf 5972959255)) (node (lf 9076653869361651925142) (lf 1117004865827602484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 134704133898320) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 972867685371379744) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 774704900767809564) (lf 12819095703) (lf 12819095703)) (node (lf 35738356228145) (lf 9150620990736868098106) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245099727) (lf 7305658325498614562824) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 1071953475720249392) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 131948911951912) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 9150621013826612281444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129757540335786) (lf 7969669061156398088212) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14026940557) (lf 1080958476085461003) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 8412535047308448284716) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948497) (lf 1103475378200330276) (lf 16174948497) (lf 16174948497)) (node (lf 1108019663920054450) (lf 7010501420816051503126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 50031738740763) (lf 1026937272601968724) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279119913) (lf 119855223881780) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043093) (lf 7453115184498247565320) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 7010510435711887654948) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 963875881829974080) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3211583) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1026906483658752028) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8855464081656258527296) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 666609712812425228) (lf 1859747) (lf 1859747))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 954863182198259752) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 9150666050922397696102) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 6272586620770541846548) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 94566456066059) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 864785694911365164) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 1103490771363348516) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 6789149499130388987926) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421711769747) (lf 1117009263874179083) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 126452293746740) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 666607513789169672) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 7896071240443822080028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543813) (lf 9150611993433217990732) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616135) (lf 6051207673089068548108) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 774704907143184412) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 1080969471201902632) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1103496267042521096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332299202606) (lf 7969732111551181389844) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5704687637) (lf 8456142859) (lf 5704687637) (lf 5704687637)) (node (lf 1387137825643986964) (lf 9150620983040286703660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 134701583761450) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1117028512710705334) (lf 7969903249436533407766) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 1117012563684425818) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454634) (lf 954863185017077814) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253867162) (lf 7010438362724686807048) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 8781559996377811468324) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 981870489130188828) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564253893) (lf 9150611997831264501844) (lf 14564253893) (lf 14564253893)) (node (lf 1071983720075411622) (lf 76972793528332) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 85771236130844) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1026938369496236072) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1103472078591655956) (lf 14027448519) (lf 14027448519)) (node (lf 62129454063665) (lf 7453367392674450538516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819742003734659206) (lf 1080966172666970123) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669479) (lf 1116994970222805044) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 1103500669115629636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523604031) (lf 7453223280784909303834) (lf 8523604031) (lf 8523604031))) (node (node (lf 4228128799) (lf 126452897923174) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 864793391492759610) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 74773770272776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 828753597881057318) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 1080958476085461032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99739700883462732043010058) (lf 1080981566769725526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044840) (lf 7453340366678639755276) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2214731789) (lf 131948911853575) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 1117024657037197352) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712335) (lf 134700241584150) (lf 1712335) (lf 1712335)) (node (lf 1666396739890462770) (lf 738672804677025814) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3825475605) (lf 105562176995392) (lf 3825475605) (lf 3825475605)) (node (lf 35737953558581) (lf 1080980466318344244) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 134705073422430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 91266444738592) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 981870486713860124) (lf 4362346525) (lf 4362346525)) (node (lf 106115624272048) (lf 9150503900445091135552) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967054545) (lf 7010528434717234380808) (lf 14967054545) (lf 14967054545)) (node (lf 3375413) (lf 7674755362948341383224) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3326271) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 85770363109404) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1035933475868033088) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 6493920523659648335884) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 1080963973643681832) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082885) (lf 1103458883646619656) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 747678904554356756) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 102263909990452) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150539918246993887276) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1103503965503078436) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7969759134248457289750) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407060603027) (lf 981902375839809622) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644513974) (lf 8412553067204515938358) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 6789068426640514777096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 765702103586127908) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 918820094346887196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 9150666036628746534988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 7969669056758351577100) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 864776894657298443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 963882476215304232) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 6494001592850987663380) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771907383428) (lf 963870384875814966) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772698647) (lf 1116987274044571692) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1103492971191943216) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032761) (lf 999881587628425238) (lf 8121032761) (lf 8121032761))) (node (node (lf 1279039888305586188) (lf 1080989263955099748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 963870384271835190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810651) (lf 675614717875765256) (lf 1810651) (lf 1810651)) (node (lf 3195173) (lf 765703203097755686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 1035913684658733084) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564253833) (lf 9150666041026793046100) (lf 14564253833) (lf 14564253833)) (node (lf 62129454243941) (lf 7010501415318493364236) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302667) (lf 100059182333963) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 117656200593448) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1103486372243030036) (lf 14966972619) (lf 14966972619)) (node (lf 132507057660081) (lf 7674755343157132083220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7896026205551422750854) (lf 102263037575179) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 1026926274868150324) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1103500669249847366) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040497) (lf 7453250302382673575962) (lf 1040497) (lf 1040497))) (node (node (lf 6375596059) (lf 1117024658312331376) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 8855392020763685584954) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913288357382309134366) (lf 7305649318299359805448) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3375405) (lf 8191246172719034187814) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 105557411659816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 1026940570264436826) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878283) (lf 675621310113693716) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473609) (lf 136347495235595) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 864785690750517292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16174948557) (lf 134701985955872) (lf 16174948557) (lf 16174948557)) (node (lf 2007219) (lf 882787994900365334) (lf 2007219) (lf 2007219))) (node (node (lf 5973155861) (lf 1080976068271767563) (lf 5973155861) (lf 5973155861)) (node (lf 66524816023607) (lf 1035945568885194804) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 5682227753418909384712) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 108858631045152) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 1116978477548240924) (lf 2885984291) (lf 2885984291)) (node (lf 12953518256) (lf 8855392024062220468288) (lf 12953518256) (lf 12953518256)) (node (lf 14899937488) (lf 7969786148149640167432) (lf 14899937488) (lf 14899937488)) (node (lf 3506485) (lf 972886378143219782) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 7896026204447548293148) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543875) (lf 8412670172889455689804) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 7305577262904345001996) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 918836583665713192) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 1103472077786349576) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 855765297221861396) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 119856096297012) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 8855401020266358947884) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1103478676869480486) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7969822184643240591382) (lf 7986798647) (lf 7986798647))) (node (node (lf 6862900449933387776138) (lf 1117010364661170262) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629418) (lf 7896071254737473241142) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12765570287405265141786) (lf 666607518621007880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 792723701350400036) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 9150539909450900865052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504384708614) (lf 8486466160781729382484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526567) (lf 6272586616372495335436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 1035913683047514123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 1117004865827602472) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1103483073171226636) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 747678908983590932) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 1035927978913873974) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 963870381587218484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 134701986414640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437688) (lf 765696601867157530) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321998758028) (lf 1117018061242564708) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823350956087) (lf 9150611981338590085174) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 7969687068957837836296) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 792724800862027814) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 819749693805658152) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564335753) (lf 981902374967394390) (lf 14564335753) (lf 14564335753)) (node (lf 62129454243881) (lf 747674510937079820) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1433735) (lf 116557292929064) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 119855223881768) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1103500665894404116) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 972858890352525332) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5972877333) (lf 963875879145439243) (lf 5972877333) (lf 5972877333)) (node (lf 135801968320663) (lf 954875276826345524) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1103500669518282826) (lf 135804250415255) (lf 135804250415255)) (node (lf 925761) (lf 765702099425329184) (lf 925761) (lf 925761))) (node (node (lf 10671579287) (lf 136348502573176) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 9150566947541339553850) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 6272640657369000624136) (lf 14967070879) (lf 14967070879)) (node (lf 3506477) (lf 1071947978162110502) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2751602697) (lf 3228009) (lf 2751602697) (lf 2751602697)) (node (lf 11611234467) (lf 119852807651368) (lf 11611234467) (lf 11611234467)) (node (lf 120410416439491) (lf 1080983765792981082) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857723248842) (lf 6493929535256949604372) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 1080958476085526572) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 134704670638112) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 5973155849) (lf 963886877550231636) (lf 5973155849) (lf 5973155849)) (node (lf 4362543157) (lf 1026940568519524404) (lf 4362543157) (lf 4362543157)) (node (lf 8120901717) (lf 6272523563778688778248) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 6272640672762163413028) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 7822194192156302082076) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 8486466149786613104704) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 828737105206640648) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 1071975465952804952) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 7822257242551085383708) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369609413) (lf 8855401037858544992332) (lf 15369609413) (lf 15369609413)) (node (lf 1099004218327990436) (lf 8191020978444014092300) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 102263037575208) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1103486371437723656) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 81370840039444) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 131948911951883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 8486529189186280128556) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1103500667102363686) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 7674728322658879438870) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 1035947767908483083) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 8412634131997808754742) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 6124994647185017716744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 828752498369429540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 8855401011470265925660) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 9150566961834990714964) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 738667307118886924) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 1116978477548142603) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1035944469373550632) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 134699570495500) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 7674674278363839266836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279781031942) (lf 100064618856502) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 100064014286900) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 1103496270263746616) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 84669374922778) (lf 2007261) (lf 2007261))) (node (node (lf 120956816359564) (lf 1080990361923141643) (lf 120956816359564) (lf 120956816359564)) (node (lf 96114251527134608856891438) (lf 9150666024534118629430) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 14832803997) (lf 792708304429383688) (lf 14832803997) (lf 14832803997)) (node (lf 3375401) (lf 7453313359374526644262) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 963864884028997672) (lf 31339370061833) (lf 31339370061833)) (node (lf 118760544960648) (lf 8855473100950141190230) (lf 118760544960648) (lf 118760544960648)) (node (lf 66527500738601) (lf 7231952416195958210572) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695919) (lf 125353386082344) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 125352782102568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513271052884099088) (lf 134700240994326) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 974899) (lf 6125012669280108625942) (lf 974899) (lf 974899))) (node (node (lf 3825393673) (lf 1080969472745799744) (lf 3825393673) (lf 3825393673)) (node (lf 9076626847213796245654) (lf 112158642372660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 1103512764549021776) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 90166933094432) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 85765396955164) (lf 14966579351) (lf 14966579351)) (node (lf 35738356228129) (lf 1035930177333149754) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610245099679) (lf 7969741112153366380552) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244337) (lf 7453367412465659838520) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 136347495333928) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1035953267077333092) (lf 1679437) (lf 1679437)) (node (lf 130857051963562) (lf 8191029990041315360788) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11879456905) (lf 1116987274648551468) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 819749698637578284) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 1103478676735262756) (lf 16174948497) (lf 16174948497)) (node (lf 2040053) (lf 7969732112650693017622) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 1080989262411497524) (lf 8120639541) (lf 8120639541)) (node (lf 1777879) (lf 7674476113383164837896) (lf 1777879) (lf 1777879)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 15235080355) (lf 774704906270769180) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8855419045659984740416) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 7674755336560062316552) (lf 1892579) (lf 1892579)) (lf 3473723))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1035913683047710748) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 9150611986836148224064) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 963870381587218472) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 1080990362862747750) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177957) (lf 7969687075554907602964) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 94567329153068) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 8855355984270085161004) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150867) (lf 1103492970386636836) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7305658333195195957270) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 1117009265149542484) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 1117024657037197364) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 6051198663690790535176) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 6494019616045590200356) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 1026932873683042380) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 7231799293808627335180) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 85771235524636) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 1116998268757737512) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1103500665089097736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538181550126) (lf 8191093040436098662420) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801187861) (lf 837769595577647158) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112755220) (lf 1035922480751755308) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522401300) (lf 1103483075587145776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 909809595080851478) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635348) (lf 119855223881739) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454618) (lf 8412679167994082541622) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253801626) (lf 7231799291609604079624) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211553) (lf 8191291207615796346916) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 9150611967044938924060) (lf 26940786663433) (lf 26940786663433)) (node (lf 13356277897) (lf 1026937271729553492) (lf 13356277897) (lf 13356277897)) (node (lf 1108012517094375590) (lf 6125057699778824273932) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302673) (lf 9060122664) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1035945568885194792) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1103475377126588436) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107217) (lf 7674728321559367811092) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 963857191810515078) (lf 1116994970222805003) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669463) (lf 102263037575220) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 134703328591940) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826438225983) (lf 738675008263716890) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 126452293746699) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 8486421110491804434490) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364418639) (lf 6125057697579801018376) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195179) (lf 8781478932684030279718) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 1116987273641295912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12175202411205714526218) (lf 1117010363788755030) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960171) (lf 855760901994168332) (lf 16040960171) (lf 16040960171))) (node (node (lf 3288473613) (lf 131950455947304) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 131949851967528) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948559) (lf 1103472078994309146) (lf 16174948559) (lf 16174948559)) (node (lf 2023669) (lf 747680004065984534) (lf 2023669) (lf 2023669))) (node (node (lf 5972959253) (lf 105561572507659) (lf 5972959253) (lf 5972959253)) (node (lf 31339772813353) (lf 1117009263874179124) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 134706147213416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 96764002959392) (lf 3227913) (lf 3227913))) (node (node (lf 10625612834976808796176) (lf 1026906483658653724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953567416) (lf 918839885556187200) (lf 12953567416) (lf 12953567416)) (node (lf 122060556402896) (lf 7969759126551875895304) (lf 122060556402896) (lf 122060556402896)) (node (lf 3391797) (lf 936849884542795832) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 88253503491431971867082756) (lf 6863008536317934354460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868503918561476612) (lf 9150666030031676768320) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13134550210374361710628) (lf 6789068428839538032652) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1116992771199516712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301387) (lf 1103463281693196296) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 765693303332274196) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 116557561364532) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 954857687458938924) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 134701181108260) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 765694407004733462) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073885339) (lf 1026938371845161046) (lf 120409073885339) (lf 120409073885339)) (node (lf 16644571321) (lf 8855274924974350483510) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224275482) (lf 7010429355525432049672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 6789194542823244169252) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 8412670146501176623132) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 1080976069211586636) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 675616916899020812) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7526974222789667537028) (lf 954848892238331932) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 981896874993221672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1103472078054785036) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 6789149498030877360148) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954848892909928580) (lf 963870385144250422) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 864791188308672564) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1103496269726875696) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 1071939182069088278) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86322065875085) (lf 1080989262411497483) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 9150566945342316298294) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 693629111553441800) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 6789194543922755797030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 9150666010240467468316) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564335813) (lf 1080980467258097748) (lf 14564335813) (lf 14564335813)) (node (lf 66527500755045) (lf 738667311682322444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 100064886702120) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1035947767908483112) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1103489670777962516) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990160) (lf 909808495569223700) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2214780949) (lf 102263910547514) (lf 2214780949) (lf 2214780949)) (node (lf 105015642742935) (lf 1080969471201902644) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 1103503967784779846) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040449) (lf 765696606027989018) (lf 1040449) (lf 1040449))) (node (node (lf 4228112407) (lf 131950456062064) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 954865384040333370) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658223678075989245982) (lf 7969732104954111623176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 972868785957175334) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 112155286732840) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 9150621008329054142554) (lf 13893214411) (lf 13893214411)) (node (lf 16040878251) (lf 6051207677487115059220) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957257) (lf 136348770959400) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 954857684640104492) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432081) (lf 134702522892320) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 972859988789952534) (lf 2023651) (lf 2023651))) (node (node (lf 3825475593) (lf 1117004866834595916) (lf 3825475593) (lf 3825475593)) (node (lf 3825655849) (lf 1080981565829988404) (lf 3825655849) (lf 3825655849)) (node (lf 66526426882133) (lf 630578716770140168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 114356189265952) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 85770363011100) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 14765719760) (lf 792708308187611144) (lf 14765719760) (lf 14765719760)) (node (lf 3522869) (lf 999907975907491910) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 8043600157037493141532) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 7453151215494289850380) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 954865381221548072) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1103473177297993736) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897103) (lf 882786895388737556) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161207443) (lf 126452897726516) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 963864886713696300) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1103483074916057126) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 828744801788035094) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043492070650799079562) (lf 117656804900950) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 8855301946572114755638) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 5682272789415183171592) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 8781442902787499622436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 954848891365916700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504854511622) (lf 8855401042256591503444) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 7010456379322219577356) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 1035913685531148316) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 112158642372648) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1103492968776024076) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 792714905257377812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 116558702747780) (lf 1080963975187660854) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091763) (lf 1026920777309929524) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1103486374658949176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 792718200034033690) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956816408724) (lf 125353386295396) (lf 120956816408724) (lf 120956816408724)) (node (lf 69823350956063) (lf 1026920779055136822) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810637) (lf 738665108095631368) (lf 1810637) (lf 1810637)) (node (lf 3260711) (lf 7010591501604692099110) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 864785690750451752) (lf 31338833158153) (lf 31338833158153)) (node (lf 118761216065732) (lf 8486529212276024311894) (lf 118761216065732) (lf 118761216065732)) (node (lf 66527500754985) (lf 7453250294686092181516) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695879) (lf 116557561364520) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 1035953265466703912) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1103503964429336596) (lf 1712209) (lf 1712209)) (node (lf 132506990543024) (lf 999880488116797460) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214780937) (lf 981890277923356683) (lf 2214780937) (lf 2214780937)) (node (lf 7010591510958326464662) (lf 963882476215304244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 1103503968053215306) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 828752495148040224) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 136347898544139) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 981886981804605498) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967038159) (lf 6494001586253917896712) (lf 14967038159) (lf 14967038159)) (node (lf 3522861) (lf 828755796904312874) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550774955) (lf 125351036878888) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1117012562812010586) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248810) (lf 6789077440436839301140) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 9731940489) (lf 918828887084204043) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 1116987273641361452) (lf 132504104607919) (lf 132504104607919)) (node (lf 1974481) (lf 16442523680) (lf 1974481) (lf 1974481)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 963886877818667092) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 1035947767908483124) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384981) (lf 6493884492663606050824) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 6494001601647080685604) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 7895981168451274506268) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8855401031261475225664) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 7453367386077380771848) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 1071978764487688286) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 7896044218846057807900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931077) (lf 9150548943038434689100) (lf 13758931077) (lf 13758931077)) (node (lf 9003074083391570215076) (lf 666609717644263436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 954868679756480552) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1103489669972656136) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 6789140490831622602772) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 136347495333899) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869924) (lf 8855464070661142249516) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 134701315325990) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577781975) (lf 7969876227838769135638) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1080983764853276683) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 9150503894947532996662) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 6272568599774962565128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 7453340379872779288612) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 9150548916650155622428) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503909063) (lf 981901275455766612) (lf 15503909063) (lf 15503909063)) (node (lf 135805189808295) (lf 747674506507845644) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 1116978478823964700) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1080980466318344232) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1103464382010146836) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 7969822183543728963604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488019) (lf 954865384912748602) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 954865381221548084) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 1103500668310323256) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 6125057707475405668378) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1117019160485757030) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608588390430) (lf 1080963974583681078) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832738461) (lf 828737101985218568) (lf 14832738461) (lf 14832738461)) (node (lf 3408169) (lf 7674674288259443916838) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221798021) (lf 3293535) (lf 13221798021) (lf 13221798021)) (node (lf 57728186064937) (lf 981879282806915112) (lf 57728186064937) (lf 57728186064937)) (node (lf 118761216065672) (lf 9150621006130030886998) (lf 118761216065672) (lf 118761216065672)) (node (lf 66528037642281) (lf 7453313345080875483148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581133446) (lf 125353654517800) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1080990361923141672) (lf 1450033) (lf 1450033)) (node (lf 1513271052884082704) (lf 1103472078725873686) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 811091) (lf 7010456384819777716246) (lf 811091) (lf 811091))) (node (node (lf 5972877321) (lf 1080969471201902603) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651826838) (lf 963886874261880884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1103503968992739416) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 792724797103849504) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 819740897712603164) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 9150666026733141884986) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 747672311913824264) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260721) (lf 7674728341350577111096) (lf 3260721) (lf 3260721)))) (node (node (node (lf 221195) (lf 3260783) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 8456142888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 9150666049822886068324) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 675621314945531924) (lf 1974509) (lf 1974509))) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 837764097147093036) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 1103483074781839396) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 8191093041535610290198) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 1035944469373550603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 1117018059967332404) (lf 4362543145) (lf 4362543145)) (node (lf 16711885015) (lf 630578721601978376) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 7969741127546529169444) (lf 3244303) (lf 3244303))) (node (node (lf 12013887651) (lf 819740897712701468) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 9150566950839874437184) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1071931485487693832) (lf 15504007363) (lf 15504007363)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p32435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c604280b08c371bfc30d423380de08ca11dc06f047508de0378236846b01bc11a423980de08e213fc08904fd401604490048a671c04299414580da05120a5c06d02950536036814c815f021405740ad810a02b2059c085016505260368148828f01b40a346198dfe1862310c6ff0c41187637f861c8c3f1bfc30f45398e0214e229ac7010a6914c638085308a6f1c0429b4ffd810e3ff20cbc087032d06560438194a2771c648254ff980de3fe289cc2db21751f163e2826ea0ff01b483f51378c0600da89ac6830e8144ce3f587d3910e1f4a874c67f0dad438e3468740a1431a4415547338b021c6c3995081857203c41ef82eca0eb013403690808f8f42843e345c38b8a170c87183c0888301c4220480b90c2202a3dac2c300ce072c87487b520e944c616181cb072641d41e087b58f6a222c403482b901e20aa3c8c8970f2144be03e80e705120114048512d806610b2895c1f10435421e84382708c9713443254781910221742e540c18f020302894c04d00d64202893c051206944960269034a247040426280dea2431d4463a511f8202447626380de80f3009c00f8078a2371ec404a51198d7e136a88bc4f70dad4456040909aa227206c3b151118f262072887c53b0bbd44361fa846aa12f425c060510b857a41d2884c1012209441e40e8829913220a2882c0890592037a3bdc06301821dec44b876300ee001c875510385fa037a2e7c7470b9d440635f84dca1ff01bc16580dea1f7072c03f90faa1fb131c2ef50fb821243e6197909aa1ef181c10d47c98ece1f22877c0ed096e43ba87ac4af00c60fd4219477f8efe0302879c83309b51dfe3bf876700ed1e163c280c0a1e31d1c1e050ef84c21d6e031875aa1db1dec06050eb8442089a871d0e3018143a61c983baa1cf1d9c3ee50e587be0bc284bd0970455438e3c08809910220223e5c8610f9543861f4838ea1bf01b40ee8551028d205e4458816a1bb07cc15650db821641da412c80f10491ec63d880c0a1b3015c14e908983e6085a3bec77d018105f61c980c1211205f2808c0c109ba40443bd50d7859e1b3a86ac33d07d142560f89094a1a71d2c6405067821601b483350d18ece1dca136c39304d941a60379068a19f020413647f991361fe2816c06b2059433641e880f0ef11dde3e588610eed432e16582328f831fac44387c0a193031c069909e8ec31d844235069859641a2863c38d07cd213e44d884e911f224444747838f060302420c89b108143161888320a1870c441cb502d81fa427a3e2c7c5205a0bb2860c311063d42fe0eb83d6a17b0c4c1dc8396a177132406f475f81ee1d7a83bc06d03b641da859c3112165421e06090870f8d42e644b87c4a16f17942b350b591161ed23b3c88b0ecd426e03280c1213604f2859c31f20ae0e5a3fbc89f0fed42c606d83d6a15f1f1c85082ee8ee322643b850a7a0e20bba83dc6e520f6219a84cc8990f8d425e84c87b48f73019c85347b18ef6225c3b7475f810a0134056475d904a03043af87848eaf1ec43dc87570eba1d8c4119096903f1dfc060475b81821dec3bf87570eb61d8c40f9097a12e01da856c88b103d42ae3dc8861104542a626685dea14f07bc11350a587ea150c21c50a381220bb43b890a191321f6a84fc04f00f1427604584c301bd1e264458788a1371e2484cc88b0efd1f863ae87e0a12f0024219509585ae01bc19e82328f2f22043cb509383be17aa83ed07d0f61424616b835ca11f225c3d8479391321e4a40dc8971035423641984d8a1170304844c793210f22643be4199810e0662842c3d7059a0fb2841c0c70601420607b8078a0ff042c0a2478b8f1622043db507d912e1d8a83dc89f111141e63ae87b8a0ef0cfc0a242218f7203043ae87828433086400f82208337021c0cd507583de08920cdc113033541ce176907181821f6444b877aa0df299c3a58a68a0db031c06483d6a0d701bc16b906983e208ca833c1db028941960108035042d418e596874d16514186043819aa0bf1c0420d85bb0a61415e82b87f683f707ec0fe86faa0bb1bf42c387328ec31d8444947e791361f9a39bc71d0dfa0e1c39b505ba04e00da82cc05704351fc644f87f0a0af227c3f250558a061482829c13b0665414618782230661413e27a86d290872244421484d909a227c3ce47358dfa1cd2826c89f1099412e37e8732a09320fc425c89f1095411e190879f0fd322443f4504587d2410e17f82f701bd4106282858ea07f1ba4803503d85a609fa81dc6830b6211cc25050398dfe186439f8530a06f140428f41f583ea07cc1d545578ab6155c08e503580d603f403c456987fe15a2819c10b025940c60968031043940be3d8902d912e1f62401c897100540ae410902991021e2a813c1f503ee1bea812c0710e661c6438d8440a0471b3c36b82cf2043135406f4ed382221462764c5b7094d39f67698e7d0a823b2280fc06b00f1216644b8858a03b042c097501b8b6e12aa39cc5890e7140663488740a02f1bf439c501589b2404e40d9011912e20ca807c2cf0d6d15a604584cb08f5158e2b486f10ac540362f18740a017022c1fc848d098611ea804c6910dd6401e2df8740a00b07e413f4869913621a2801c691200316dc3a04fff89ca13e406f489d913e22727fec11b032d3fee285850d006d3fe60fc82d10475) (ReplayFast.packedGroup 6 0x1a0c33b524f80be00da867c1ed050e433a926c7210df5492e17c869101460ab23e3c2b505da1f1c8675249856a07b4141826ea48f12fc3128432a48b1afc178524383aa044c0a643d183ae0e8416983d0a4770e8481e430b854a03e4058430386160324181523387860c541d251f58b7e02ac0de49c7938e47d453e865b16fd47d632f865914ed271e5c38a7b0cba2df24e0c2cd07ad26f61f6918f0bdd26762f9860c92ff21cc433496b8b6a1d024adc5b50a6123e638e8734916b143c2d24137821a0652098c137003a04c242ac8f910aa20bc041807d116a26742f784d709d625aa45ac8f90f4201f491988b500fe06ac91988b523ea27042c2812312fd23e64e387d524761d343a789bd12b6445c03e808105be0bec47c52418b6a485a919d233247748ec33f89bca46716e4919523f8dea186291ec5090a6148ee3a689c6a473162491052378cfe1d0291ac6fd245948ce8fa9169138148c637e9134a45f1a1c36b522d8d0a1d02915c5fb0426186a914c0fb0161489e82586ef0c3548963f7831ea44717442f4485390a620b424452218b5e1424299521f88e6470290ec84110d2182c36f851ea437142429b435b8e460d6a90cc4210a71485e27b85eea42b141c2995213884e187a908d0572189483e13b83aaa41b17dc33a520b8b6211cc2d15209831e169281cc4212071481e20e84aaa40b0b4c1e952038f5a20d22fcc5fb0bf200da881c2f5220523e614888f892d7121c4b55201824e06aa4cec07f010616b42da899d23de25fa8ffc2fb07d147f613b8676a3f709dc1d251f985f61b4a8fbc311073147d63a589c6a3e7131c27e80dea3e31a2c3a051ef8a06164a85fc2d3074242fa8f6c067104642b483c881f001a089a8f5c083097621928f4c01d042d479e2d885a8a3cb016405751e387260f028f0c05b0439477e3b8881c9cb303bc07180ed1cb1477613091db87ea4766219911300ed40ae0328543110e40ac09e51d7834a02428eac6ff0439474e02080ed04c201da8e8c5fd0ce9473e15c83df0f06202c1dd51cd8b7206f22edc5db0a1e168a8e5c1d5022606528e4c59d1ff9471e06585fd22c5471635d86250d41470e0ea8144a383143c2d685d10b4546fe0748047090a02528bac68122e946f60ca81990236168a857c28303da42ba8b9c03f00ed44de8b986b68c73181489b46338c6618e437d51bb8b16177a8dcc5bd0e8146de2c4838ea36b100c20086fa82fb020415f817ca10f020415f8393210d46ce83e8226a36304cc2de81b8a29f0a948a751af89a211028d6c4b310c946ae0158144a35301b40ed80dea34f00c409651a5907a13728d1c1dd02890c1e1678306a3431a0c33d519fa0ee467600e901ea337006c80f51998bee18628cbd19707a51b363668740a30317cc3084307a3020c1a8cbc3d5232b0c541d551938d160aba8c8c3c701bd463e16681df223d46360ef9020a3171adc2fe867aa31315e4283905ea30f0fc421851858d56037a8c1c53b028d46063448740a273076c0369138a2ff089c8bec015086545ee26a9162a2f30d4c1a586faa2ef0adc31386bd0d41408616d9020a2eb17dc33d51738bfa191a8b8c67f0cf545be1888394a2db1214049516b8b7614ca8b4c6fd0e81459e2a1813ca1e7219487951658062087a8b1c2db0d6d45861fb8440a23742d488d515f87220f428aec39107ad456e2dd8740a2b301dc83e910aa2af1d9c03b51558c52454e1f88432a2a31314220514f893602c28a6c6850555452e16d914989a6037a8a3c4ed0dad42be15a90af04dd451616d83d4a28703ec24b80b0a2831a1415647c581020a0c0f687c4a2631d5417647c98f9201da1fdc3fd07f61bea891c2a70e81446e0e684b3103d44360e68864a1f71fc43f250ef809e407a876c7a903cd43ae15b823d21cb039c0228289213d42ae1af8146a14b014480f435f8e460d621abc3570de60d7a851d0ab08651f1615a87c4a13f01f4851509780fa446a818c06721d540960339096913f020c877475780d21d5a44dc067226109b6040826c913303bc26c489789661372448c2b921c9222e041910c8b9f13042e74889858643ea443c4b92149221637e90249107016c818488180e2448a43dc05b042d1ce637e873880ef018c03b422580ce089204ac07d012909be040826e82ff01fc0bf418380fe060a21ac069086910ce0348432812301f404844678106119a218c069086110e60348438886f01a421b418180fe0602114c067045108b6033822c844f019c113422b80ce08aa09ec06502791196041846488d3020c234409380fa024a04bc07d012d09c6040827088d7020c23547338dfa1cca43cc06d213d1fd644887f490d7224443547cf91361f3a43ac88b10e9219644b90ec904f225c43d4811912e209a400c81110011fbe40887ee8faf20443eb47c390221f0a3d1c8110f4521564328854908f2194423482f90ca20ba3d0c8650f4120b6443882c90db221c43646e5913e1b92439c89f10e5203e407888490ef203c43c4863901e218a41ec80f10792066407881890c32184441485d90c221da3d7c8610f5d2056440885c8f5322043d440179132005a3d6c89910291d6644c87ac8dcb222437240178eb2005a89fc39303960afc1dd510b80ce442a865c06f219544f638c905ca07b022481e447b811611ea05ac0850169)) (q (ReplayFast.packedGroup 6 0x24be10486129257022c04385b30b4d249e4938e2b08fe389a493c48109063c7248cc7190e69245601682328feb1fd406780cd07ae0f9a485c5b71215243627585ee91c7022c042868311c5241e3438740920316fc25348db8cf619f433f86b6914f1aa436847f5914e24043fa88db0e96241a485c6891229238e27584a691b71d4445b88d38e96274a467c5830a61232630688c590da1faa45bc08501120bec94948b1861e048419048af861e0c823fac8a712021fd43a5894e915316d4450c5772429223e25d86a510c21e0a3fece8b0342381a3fac8a7120246ac0428089010e36cc45b88cf0fea22844858f3f125e16ec46d88d302f2023c71a47f5805a0a041b188c9116221ec48588a9118a0c4c38583950ff61ff444787f50fa60cc414685b5049222bc2ba873091632324067802d046602247ba88b11f0e09247c648b1810e02247a080cf005a08cc1f188b09193033c01682330112238c48688c91baa096c7d648c9810a022412088c91b3e35d41f18de51b760cbc0d088a8921b030c8cd48e38112021c7a482431e9d233e45b873f2356229c48080cf005a0a04061808b010a006c044890d07c60c148ba867904361aa446783931232237e49388df0c9e238a493c6570cba26aa48cce67050e3e82467c281005a006c10d80cf046602140438919119e24cc32e82091e8d246648c82871dbe3d0a48cce231c660cbc71b490d819e033448648c9848208f46f148b19162232445449158116021427884a6916f22dc14080cf019a030c33f8305121b0f5c1f4490b81123a1448581a103463a3a485ce85010a0224705819f1c81232604280891c9206847aa48b7811602243a086e90cf5229e6d988a691633e2477a832f1ee922ae32d860c914f033c0168233235624ac45588a71162048448548b18036030c80f88b0916715ec4a148b1925e021c090890d119224540bc88b1027605540a889130af636d2458c0871dba088c89e8918914f00ac00d812d019e00b411988a9114e22842c28943116204ec2da9219227a22cc10e88b70416088c77948ab925600ac00d812d06c646ac0448087124e22a445588a706260c843f287f10b0a24c445889438e36412a498c313129124be04580870b5e36c2493c927125600ac00d812d23560214043892f0b0a16d490a89410276266a497c927125600ac00d812d24722632493c92b0056006c09680c3203e0d8c8d58085010e249c485899b06220c843f687a1125e24c40ab85851b2124c60d38179247224c2497c56d02b648840d38179126124ae015801b025a030c80f836323560214043890f1286249c454890b12560c4419087ed108e266c4d2893b125e022c28191c11261243e4bb81230242243a4bbc8a7024a22ba4a1c9430056006c09683632356022c0448087127e22bc487831306421f943f8898d238225dc4a4c717027639cc19949438056006c09680cf005a08cc061901f06c646ac0668089010e250c45588a711420c4c19087e50fda1fc442389491cd636246c0832f07ae363a735c31302ae05c473983330db614824a4ce8d1b0a39b419782471d2a0f8c74849438056006c09680c3203e0d8c8d58949121a0c3c19087ed108e022c0428087133604ec4a091c11286140c4d2c52102b6057c6c249498056006c09689491319266e7358e01034239b24c6d1ab06c6033c01682330e660c4c0448087134a0c843f2899b1ce604ec197898d02f23a0a739ce73072639aa4d2c087122a244c0bc813b1cd5266e18987f10fee0e5c0bc898d132b1c5c82949498056006c09680cf0186407c1b191ab019a022c04385ad251e169c2d485c109fe0f5c18990491226266c19083b90fda39e46c7884702be148249dc5010ae21482480d1ab129224046d988bf02f226942d68949235624046d988bf02f2269449d808b010e4a3c2d385a9132a170427f8509130e412638b813b0ae2048c2a290490a413cfe015801b025d3ce62908f3786423b6e3f788489b670214015801b010e46c40da4db18a1216a24ecc73f03712406045801b011200b4480828113b245d410d49d993b2240447780c3010a006c0448087203e36cc7188f431db63d046d8828507c6055c79b4db3811602241049175136927664ec893a920324ec4808db313b30ee44ec4edf9e7e0cbc76d4db38186021400d8089010e45041f18edf203e3ce40ab8db2a35703348d552938d160ab2948c86d0c153cd6104899c9d0b021404480871c6a3cd40d28e84a3b712dc8ed48c591520ee4462528f8116021c946c50f0b514a2e87d83328ec31d842904e438346390a3aec75d08614a2616881f904694a1e165927ea50b0164058528383fe080437d528181020ad43c1527f83e208d2883c4b707ea10e4883846aa4fb12ec1fa862d087149ee3168436a4f3098412e8fc4a4ef0d2c0a2527580aa49ce07c8299016149c60eb83a10329124e2db84930e8149be164829724db07cc13f425d84ba37bc1258fb484bb097c122825d1bbd49ae3a98c0ca4d31d2c3a88c86a4cf3044933874d0e9e303a933cc8b0eaa304a608c7510e961d4c608526589ca179a2b1c06d0ac548262879208a4c7494c06f808707554986240847f1c25497e70d815f1c01497633e868308f5158e0388562a4b7120404952598b1a119292bc05b026549568688090a4a7022416980dea4a3) (ReplayFast.packedGroup 6 0x121c33f88310d0226bc48e88cd00fa020c040868511f6083414987d5105e122420689810f9a1fdc98c8945209a11f403f8f411e9a3e2c99080570b8202d42c8818f133d3d06243867f10621a044d7891d00fa020c040868511f6083414987cd0fee4c644a2807f0cce09f482c8fa51e8a0e847cf8e358e862742243c67f10621a044d7891d119a01f404180810d0a23ec10682930faa20bc244840d1302121c3e6904d00fe19ac7a08e35262e17042cf8591133d3d06335867f10621a044d7891d119a01f404180810d0a23ec10682930faa20bc244840d13021f343fb9319128a413403f93210b8216444cf859f1e8207d482c5321810601f4466808111f60a4c3ea882f090e4c5e26b9316a63f18b43ab531d831e169a98dc5a50df20eaa98cc07f010247da98bc73f123125c616a80de92d30e841f448318d021a1448e896910621f5c3a6897092d31cfc48e88cd0d0201f40418489090e135c98b85ef12d216243a88984a62f020c03e88cd090e135c39f93158b0617ba984c74d0eaa259a4b4c40d12d125c603e8081120a26e44b6c20d052525a62c48751136524662c185e691ef07c411948cd8d0223343418968919b2334341867f12d92336466868511ed233603e8081041a0a4c3e887e9119a1b842f9831f10aa1d441b1891912e12336040807d041a0a4c3e8886b0fd222ac306864d0cb221544b887190e6a0d8c18f830f0eaa4c2495388cc92e31a0c4b848f78d0623da989c31506b14c46092893a9157082c45553098d06254248ec67f26122472987c5790a614c36298930b8de2412a984c74d12493cd63288f34a60f0b2c11c53058ca208243dfc267133a21a43df53038062007410e51d983e208da114d1d904514c0637b8646a5ff17dc340861aa4bb497433b52fd87e210d279dc0fb01651d5e8ec87569d2b07bc74a4e4380b604d271dce3b1c863cea97dc5b50a6505b60b68d80a5f304042f652f78e4217d432052f581fa0c22979cc49081a30a22cec11b0b39408603580f720414076027901ca5e307cc10d52ef8b5a14242d252ed8c0200da975c3f308fe1192967c3ab07ad3df67be8247259d4ba60899076940b1a0c30184710ce9276e4ed8a0513e2082c4fc4a05840e082450249db93b6279c10689dca5cf16e48f852e58c8a19041aa871f02994b8e0ed83d4a5c309dc15552df859608d296ec2b901ea1b1480852db80b202b296ccd9102ba39ea901c48501d212c41f89203202a461a901c485008e03a42b8840f240613627c4c62d1f1115ae37586e70ad54b5e2cf8196a5ab085c30f4e3b834a067c71d52d38b721d02968c5b1094d4b3e1208f90a59b06949664017810207bc00b52cd81ca024a965c72306c102561448094a5931a1c6d852c79052119a962c1eb04494b0e42487ef064d4b060f79030a57f083495ec3272577231430947b9857a1ee23acc7590fb54ae601280190e0204ca6fecdfd090635f295bc6ff0d1a401a95ac5f50c3537be37a86ef0acd19266f78dde8c8b19243778644893b12743a04daf88e619d26b7c3f508c935b66b68d851ad206846c14d6d9ada35bc0d18dae9adb06940cf8d6ca567083430951d9802a001c8ec52b18d0e1862957c4110f5a1d92956c5f30c154aae17d83ec9fdf01b40358fee92fb25f446a52a9a3be024a953c71d070e1cd294bc06f00da3ec60af81711dcd3bce2a08ef29efb3df41298fb08e371c6c94b52a5847a09046f652a3929e2672873d0e705dd4a8677e8dcf02ae3d6a94fcf0902ae3d8a94ec06f00da01ac94e8d9d02d639c294ec06f00d6057c0aa8d88a5370c3c10585f3133a1c5483d529982be3bca94bc07100da141c2b3497d92fa088c4944ff791e21d34473492d932224b411188d89fdf3bac7f78ff7252b36340ac8d809fef01b403581651fe3053c6d14fef80da3bac0358d991b0a054c6df4eeb9dd605bc0ab81631ced3bae7758e9302ba39b2775c15102d23baa7e9c22d0f1604f27e8c24f1dad3f367f78fd11f9a18947e94fef9fee3fbc3138ff09fef18a43168ff69bdf08f46f752938b66063c0db4f6b865e3daa6e4c2491b914a3e6dc82491b793d7e12782611ebd48962d98740a383049486287ed108e24ea75bceb71b16093c75651b39db643128d8c24704823e3a8d5c68f0c41466e038806f22af17d432351518b3211ea896d01f003e08ca878c6710ce61902829c2b720611d5e3ab82269f5b07542a981469f4316cc0de4f8d83d63e2616282269f0f04cc0968f758b7a14c27aac4d91e9f455c41b4f499ece091c7b24f478bfa19027a1c4951e7f0fe423d459d8b3a418278ec1fb04653bd62c681829dbf074c16390f09dbb0724084813c9d2b0af41164e8f80ba10b4297845e9d0b06bc09b4e798b6211b42ed4e7386fe0dd453e4e6b8856016c30f45638afa179c2b18ffe89e713cc2f54e678372473408690609c93051c1b04a2f9c9204840928a2e9c9328140918b609c833a8c75285411cdd38de42681a89c57141c713c7230df5388e22e915108c1379636d86dd1e71378e2dc85ea9bab1cfc6ddc1b9036e015405844a988e612a26d8c5f50c31363e2fb82730ced35d6391856093571a4405582ac934b1054212803693370074896498d80b202d24bbc60d129f48944384949a36601da499c0d1019e022c04486ef0e32236a498c1231275))) (q (q (ReplayFast.packedGroup 6 0x27c17c82aca8970b24182544989a2117aa23cc4d0ae2318aa22c4f10bdd510e32e8a64a84300aca1052bba5760c7aa20c56723461582a1fc7050e123192a1ec7050e162efaa1dc5b90bdd50e606480c707a950de592820d170550d6106820b14cd50ce2dc85e896132c241068b5aa86313a427e9262a85f13dc22f542d911a1cc2a15c43f0afa1172a14c5c11bc5509e16683d4a84b1c8432154238cba2a92486c57d1219508600d8133276923ee2e888faa83f504c63b541d96061d3c596541b8b7250662be9216a82f1c749c154158b72162490b54138e9a31caa08c8291069503e638940d8e324e0aa05c0cb0bbd50263a7875518e9501e2de8532a74b4e941b88b36a0b307cc82c5405a0860fb2853c6c5214d500e1c683e4929f253c30654018e3e1bec976c5ff25d94ffe0c783a686e70dcc60953fda6c24fee7398b50a7f31974534428d85be0a329fbc43f08ad4fd634484aaa19b433426c53f390221dba9f8c689200d4fbe76d8524a7ab4f543f25393841a4e4a9f6cc3f27d70c3c1b48f36a7d3030440a85c8a747082c9d153e782ee06da8b2c05b22c94e4e9c98af8a7cb16fc3449168a7c744cc19347d78fae21c2317c223260913be111862e89c31384277514980e245229f0c0350a314f7e106938c9e730c3c2818f38a7bb06dc0dc93db80aa04ca8f1c12523c54f6608b8148a7af144437d53d5a09a163a9cdc30f040e4e6a9e9c05903754f464d28618a79f0cf41d253cd884a187279bc1251e6d4f1638f93c4a79717d430e53c9887e4d629e3c68725694f1621f8646a49b1bfc2fa924c965f09ac046829287030dc45358381165d4f0e173828ca7834edc1d2536186fa0dd49b04bbb8e0a1c2c3838bbaa77f0b2407c8304a77b2d4c1c08a7ea7770e9c1d48089276d4ee6043808907514ede18d831d006d4ed6043808503754ece06e80cb06094d869b08b98a763102401b49078dfe241a986c58726194ebe3788529209539261e183151c914eb6103831ea66b1a3499a494f8dba253a9d5c8c513394ea6019802102594e9e39086010df54e961b5837b15114e8e1068a5ea7431bdc1d25047861e04841b490470355101e3438406a73f081c55d51f98d1647e252bc20d0416295a9cec1250a414e6e1b3831ea6fb4df4506521d881a48729ccc0cb01ba0c029cbc6e70dd2190293dc5b724f53e2e07e8f8aa72b217441145278a4e21ba9c9c20b14d14e465ae874b16b54e3e18787150dc94e36187831ea717231419350d7a1ae1b5a9c4c72106b935d62878d74a70f168437d437386e62ba279bcf3726214e16396860c89db13b436753838b12412a9c0c3630e694dfe02b80b4a6fb1d2c505537ba56a191436a92f720d1101e01a8021080d4de60808300a6ef13dc36753758e962e029b9c6eb0b494dc63f78324a6df133c06f536d8b5a45a296ac31507860e9a203c40707f24b529b5c057015d0cc619890fb115d4d9643788710fde211c9b28324a6d3082c554536785560ab402b80af01f61b5a9b2c6e30a494d8e07d80ae8a4f211c293536186ce2a9a9afcbe50e9e30c29aec17711694c8e2619322a6b7082c4ce53598e3e19029abc45700a6117a9aac3ab074a075c0cb484d909a47ba5c6d0c506420c3c5c6535381b60f529a8c10d02594d3e9a7874f0e962ffa9a7cc010ea631da9a6d34d0e9a1d2c626534d989e1d4462851dda69a1d3c8ee534d97e21d4c6285349a6924d2e3a9916ca6932e2c3a78b50a68f00cc0108132a68b008410e44ef89de037a9a1c511006d4d061c78cfea67f16dc8b4533d8a4a4cee423886ea6730fe430c5337840207cc30d5335883a36c2999c1d50226065a998c88d0fce210419086e30a414cbe0808308a65b1c64320532b806e0c74994c5130df54c9e9618524a1e703d487953258fd22142426c84d24014c8e26786d2a6430be4158531d8e9e1d4c5f15057a3ee415c8604beda63a2fc43a68beca63b1d3c3aa8c4ea62f13ac2c485e6a5d7107c25552e180e201ac66b89b6885310a4966c2150c3d335e276841d08b5333652781271899273e66b8ccd0e8e336a4e4c9c90e9a1d444ea49c9939e1d2c4e4527b89e217aa93cc74b0ea22e22922d1c3241b1d343a88b8aa41315b48f1d2c30a4d47763a58beea3af2da43a58b66a3931d2c60451c5889219128e1cb890e962e1a8d8c7050e162cf28b6c74b16a53d560778f54a29f16e4733514780e649e284fc4b723b905f60e5817ca10f072c8434f5f81ce427a7a4cf5f1e91451607a9244a09312cc2e6502b83a240aa810c2bf23c5401625f91c49f5b02148104fa58d0a4b8204ac04501293e7e12591b0802f019c00b4f8b859644b277ac1cd1de939ce1c18e72895316c42544e2b8e0238aa7a6c4bf24f53d16074916c9e8314048244e698086475a732c689228d09b615f826c912f03cc44b489181e2224272bc4b71115173e0e985ce910f01a444348cf8b6a233a71cc5b3263938d625792ea9b1f076496b49af80864b324cfc6851b1d238e2db88e29303044c7d649458c9a267248ec1df228923ee2d99208919b044c8e1483181f6453a38dc681241916760ec859c8af715ec38d482f83b24722244c2d12009121e48e807f010601f404088310cfe1a1434088fb135e083414987cd0fee4c644a284870912395c71c8667074239a471a8e648913) (ReplayFast.packedGroup 6 0x8e411a834503f5468e3a5875114a122fe340874091731ad413c86768a5b16d46c8852f0bd214b4294808d0e0222e40ee810b00ba468c0a383470ba204b4a5081b891730f9c2da852f0bd2077403685b50a5e17bc2f4870107da0b3488f86cd1b6622e439c8751117d4a0e941827ea94301b4043819b032e48cc1e1831525060feca504d91aa3a16d46c881670b0617bc2f4952928f5124e24984cd0b3e3cfaa97c1d7074246f298ac6170e8136462da8d91262952de2668f3e9b2354746c885b5296e055c2f2952902e239ea6c8cd912a5b16d4a5b552b82ae39fa9a8d3511cfd36462f295291b2236060ad8d80aa5322a42da85e503ba14cc2868146a6a33b5c2a18eca9b6b162c0cb45298a5214bc02e819d2a3a4d4402e8db4aa4f16d4a92c7010e8136d60d0819d025a042c6cbcd971b693b861fa84b70865365e0b8815b1b2d36d66da81571dc114a62948d838b064bea294d51d034a06840ce85b50a5217a44178d8302e23a1aa91d10524660e32a54c1d903294a560ee814a9ceb059494a4d8b9cea52a46c552959dd64a52838c2bb20e245123e3c1ed05061f1aa90c14f02b2383aa8ec5b52a39547e22885eeaa3b114422985ee903320643bc551b80a2087410b95198d1e1862a8bc68527e154560fc82d10465544e47b951180a2543e064901ea917044ca45550d809e04caa85c4cb07fe110243bc6271f1a1eec43b8660aa1347b42199507801e005481854d78d02535a353c4c10d4d541634582aaaa0711cc8f3550182160522a7fc2d9047153f60ed814aa9f716942d484cd07f246449dd54f9824e22ba4a7c6d9129d439e07690e700ed53de187836b1e6d53d625784da843f017c10f49198b6a13dc48c54f3899a11eaa78c5bb095553be2fe8642a9db3fec29845c78b8e0302991d3230d5619d2a75c5130acd53a631e845ca9cf017ca4154e5874e1bb4803c683200d446607a9118a9c706bc0cb477f80c61dfaa70c4b10a82461a88ec0ff00d6077c88e54df81120b4406f54dd896e0fd421854db8226363a8b3c1d122cd53661f8851d081d39d60b181571ce9535e2fb8676a9ab055c77e54d381da01daa68c4210d1e36c2a67c5fd23f9217e405885ea99b049473d54cb8c9e2672a64c151298f053c6e2497f86221b92318c97f0c61531634582fb0da1530e8fe8277274147f634291fca98310846d854bf8c7a517a98bc5b7262d451615d9144a043072c81054998cfe526291ec5b7246110a63488428a4271a349094fad83be3eb204ac0e7012912a634184a89cd3039473448b58b5a22d28cbc5b3232d48ae347922aa39f16bc91e488f8106223a252c1c5239d128e252873f0945428e31690a31f1152f6028905aa9770be417980dea97321a430954b78b0617a2a5ac127218952ce0b48ebf1be6054478a5321813e4c82a58c087011616a2a57d46128d152b637886f3023952ae07b80b0a56f16cc95b54a982c6053c6d054a78c761beaa52c5030a494ade95b85a90bb6076406f54a38e42191a1d8c3b11825528601b818b27754f5e39193d6a93f0d1c37d4ff18d5a523c36948b58ba222d26dfceeb1b7e3fc46c6549d871e3e3aa4dc7ef112a1cc2a4cc6a90ced4ca638f9328a92f021c04483aaa907022ca41549583be0e9aa49d4611c4d524606180cf0601465e0c691969c4f143c713548f85920b3c33b548d8bee1a1c95a86a924de19daa45c1d5028d51962fb861b290a5192453c687114d420e06c9082a9031a1c30d4f45808e3d1296cc74b29012cee1bc8b3a82d34b640b481531b5552260eb9060a3d300c48f4548787860e32a42c05f0c31520e1fc8036a9030df41c28a7ea8f751ec74c8d9102ae39eaa3fc6a3101e2032a3ec2fb056151ee6e18dab02c63bba6e1c14f02a2370aa3cc6ff0e8151de202847aa8eb07c4a39c35d06b2076c0a3540b818e502aa38c2d704690ec65f183b1178142ae85583569f3f06242d24b998e42518437d4b9197222e626f4cde91b963e7c7bc4265840e0992a37c207218151b61ae946b822e1beaa34c7232651519e33d86ad04fd51962fb867b2112186aa30c31728c1450e02c9142a8c70cec37d545b8a1e4ada739c3730e9639ca6f4d45b1bd1518618c8036a8bf0b6411a46db8db6147a5cccbc307722e62a2ec185036d516e129823d1bb151666fa8fd9048e3f12a2bc7230a260c6437d54558b7a3fec01b81290a65514e5e790c116d124060558900a77b1be41ac4373a8a64ef41b98b8aa8a7304ca27c37d16a54ef61bb93bc9bd33ebc7cf8de8a7f701740994e73a7f639cc1bc8aa697230ed41d98b90a7fb07741ab425d84ba098c12f824d1bad4fc62dc9168a673043c08886faa40f16fc903531b86320d624d5c9ab1f5e093c6f452b78b66168a912c685200d421e0f79086a337027c0dc51978a2e16924d5c24904c237621c0c1b127f900a62fb868504ee19dc0148381031e16cc98d83a905b6077c8cb4381a56e17dc34282770cee19ec267933908f506c61be838080531a140d880290dfe09dc2fb86850cf619dc267944d289e1bcc0458429135611c49f893b72336403a0d8c6ff244900a613b85f70d0a19ec33b84cf01161bfc23d802904ee1a14a2691910752061c06f82f3055a06c43a05191878a4642a28c68525a5513e04583ab074a061c0c783c501be00a495b847aa89b)) (q (ReplayFast.packedGroup 6 0x1ff6282938e80475584a0b80228feb1ff474044939c7a3cc40d18e8a8047008c1c4893280474a9c3fa8023019a034406180cf254e124c044808727724b3c37b930111b53dde127826104b63ddaaafc0850036022401682a92abe0872ab0c8ef0112554c4da86510cb6270c6f689cc9c7f068c71f555f810a022434782aca6031bcc980555d9c0e1824709555b8b5a16a28cac089010e46526e4cdc91b8d236e06880cf0116022446d5111a15a10ca128c82504a1221e44391111de924ce4998734aab31a3430c555785320b341d581d701bd11b623685d30b453b2634882f3297613842368ec8aaab17dc0198277063a47f48ba83ab099e064c23d55538112022c8ba52cd8d1e10ac966555184ee3e94157954f81f202ba3afc2990ebd553689383ecaa97133c8b15543aa862d9a2f3c57d0ba2179aaa4c46f0ce9551e3a58b88aa8b1d2c5fd5543881a2d6aaa0c6ed292e1fd2a9fc0ef01da34baa9ed0ff0c8554d6a9a8b60aa77292410589eeaa73133426a8674aa6f1b8418f46b18d62059c67b553584122bbaa99c18f25a954c61c78d40aa5352ec1f4551d84ee48ca83dd07b0c15158e39e856301bd53b60f591e5856e089a409c81b1025125624a842c930f117422f8987092e4792a6cc4431a8d52be2f9938ea9571bfc37e8b7f024e291a9dac5d90bd125ee39d86cf21ae25ec37386eb2046037c269856098cf036c39d84c7204531063a68c828ac7175c2b14c39946a0494505490f823e1cf4380890e92f71b9c375806d00e2159a46ac74f18cd1ac635888d50dfa1c04a558c3891ab1bf42ba812516e11ac62b688d50aea1ac42b688d50dfa049453e497989f61b5a358c56d11aa1bfc37e897b0ca2197462086b1024a271a358c6e70dd210fc32086eb0ac213542b381dd0e761ac4a6c897898831bf455ec125170525ee2b688d50dfe1bf44bd812516fd261e07d80f708bd25ee2b6857511a925e6036811f0e7a1c0406f890fa76a243a46bc73d0bdd235637f86e90dce1bf4380873b0dd6235446b897b188a25e432b865f188252bca768c4291af1ba437386fd0e021cec37586510cba196c6248983130e547462648d58dfe1ba437386fd0e021cec37588d51576235c56086590c9e2afc55e951d887e53b62b386410ac2077426a86b101be536627d86d701fa117aa57c6ff0e0210fc62054ab8dfe1c04619865d1571012602494d8a0e303d483854998e420d82a4ac6850bfa19daa25c27704fa086a277c71509dd1f06a7f93070da109963e08264a77b027c15851b98e0246e29c3c05501694c7e347861aa61f52bc01b4e3988e638e2957c4d5099a47427dac1d929293cb628794768c933cb43248dd09e5b3cb412382411f293cb67c182531f691d660e481cd1e59083e07682b503da00fc141825305da1d6410750cf8a963c7285cc1f123c1428e38085af0e813f662d685b9032d3e3e39f82ac9e2b16f4a764e99809a52aa743c05724510a6e14d83029d0722a42da85771c6701742984df3a70e0eaa6f6c5fd293137a62de85369bcf141c9874da58d5247426cfc1a5033e38ca6cbcc5f0ae231226c8c6f1277931e616b8232966f12fc98f4afb80820fcc24192af15d7038c03b4251838a03cc3c2424584a22bac1228fd9047a3f12575caeb04aa090c7d74aeb9f1e09247bc425184a2097c12c824d1eed0946122823f04a23ed256cc25d1bd109167ca8f83048a3e7248ac5bb0a71228e4518e08914b386c74381a11d31228e74181a11d1914b67098e091c2a12fc0f583f1214514a6296852915b62b943268ae08ed32b6c53e820d14cd194e103820916fd14b6296876915b2194c56b47a78f4e2cdc1038afa8f4f082c1048aea8ed3193c32c8ade8a5b195c32e865f18f114a62948c7f0caa31ea294c6510cb63212249c91501bd087e1238e5481770f642da8701011a0394a8e85291b2214bc2f4852d114602ec0dc87410926087ca6a876907c637b489795330eea094c12a87a903ce070c6d6476981ca54746c8852f0a5a16d429480bb0e021d042f4808d0372124c10f94d5008a17bc6d9805d07b20fa436684130ed21e9c14080910eea1ea40f381c5038636923d3c1010f4e0c123b4c1570ed11e9e06a82cf05925154302867c843f36cc30b821f07d20a8c10c421f8bde17a43428617043e009c0fb81f309f2463433e40bbaa3a3644297852d0b6a14a41ec87010f4e0a043a0868f0176220ca6a413783ce1ea43ef40bb81ca0114048876f0eea42e43d481e7037e02ec0e281c10386365c08681370722433c45281711e1a0e8478c48a59b4a49c46cf47a7aa3a3644297852d0f4e54a4a6a48a3914622940ad81591be522964518da302e636aa451c17102de055c78a47a787b20394a8e85291b2214bc2da85ef0bd214b43d3804511460a1c0809217114a055c0ad944b1bcd22963b4944b1b3d1da61ec817102de3ca478a825b07c601dc78c8769038a43b2451c0e511462294048918f0eea1ea40f381c5038636940b88f188f4f14b46c8852f0a5254741ec8ded0f4e54a4a6a953304a609546d655299b220174a9447a781ca54746c8852f0a5a017429483d90386079c3d38771225e54a4a6a4ded9bda05c40ab8f109bdb37b46d054d5aa6205c4a6a553381ca44bc8728775017643b26f6c15b1bd954c66e7815b1b3554a68f4812ca943) (q (ReplayFast.packedGroup 6 0x387aacbc7471c3a17947e9d5cf1c0900461688e0b01020b2c70682d91c42019415980f5096a1afcacb400d839e0194197800b103e426c85a80110459002e005800d1fa557ce15982cb059a382470881ef065e57c6116878b1db943ce35f90f2abdf070c0e28e01069e3842af6c1571c0157ae1a7814d28d70454a35507da0fa01daaf4c1571ad1579e07e95e59ad2578e0ab8e04a8730ca41ec9438abc3055c0a28e00abbf387c36282df01c2135c08195d3089a380470d95df02e6383aaefc33f25d254540a58e031c1201fc0e08067056e4044aeec55b1c3940462599010abb7386407f84492bb338146b495d782e2386aacacfff2b2a12d470c559585763ffc70c86bf09ba565435055d583be19c4aad85deaba73814ae8c44d2b9f056c70d55cd87e6119aae5c6271c3d572603580fd01bd536e8e694daab8f071415c8864ab8b020415f881eab8741f41155109856e0af470691091c15493e1fd924ea48f10cc92386230c523884704807928bd570607a883729ea1b1470f55bf869e3822adec1dd028d56ee3148e1eab7307c470395b700f156d67058e071c1a0aa414195b4ab6f07f40fc8e0b040a03f470682a90506111c70f861d2aba56d612a8a60ab4312f4ad08e1cab6701e411a55b181de01da9cad395086556be07a86c509b94e569ca8660ab5b0fd41f98e15088e384aad4c0670f0a40c4415801508d54b0604092c090fb387c35e82c5097e18b4ad595a910fa1a82ad5c2491c3d56a631684bf215a42d421980151f11569e4488e04ab4b03c40e39598ab47008c70f55a1896e12c470b8e1901164472acfc0f11c09567634486d0ab375674705959b0f71567626881df00d632b416992530742167470281c31c02156c0cd91cb2486165c1a9957b2505566635e862704920adcacc800d044e566e3dd880f0d41566615b80672b2f1e0c43086a0aad3189c0019568ab2b218441d4949838e3812001c003001a2522ac9c083095e1deaac8c117173146960e78e010ab6522a8a2ce1f10eb12c403491a510ea451412f824904aa383c7048e07212a381470881c52b22491c00792dcab230aec4118861200921d643a825f049209547078e091c0e425470283df1c2121d635f80f5096221d441b84dc90eb1afc31288750ea619928d2c6bf01ea12c48d287e2ab1f208c3b59247001201daac6c2db1bad562e25f866d1c41562646695879c0656160e08e04ab07387cac0c243224e381aabfc0230d761af470c8e0d059a2202abec62d07e212fc21c5081a422430a09bd08107be071409b557b813e06f25c8c16702b639da1d8cb91076139b60af816b02e239b2abac01f28b3031c80f4a2797de289c0938b50a683157c37d4061895601842df813095df51841ad49f582861c8c2b249f195de27d409289f095df04840918aee9f3f16cc7cf4ec7a4c23b1a766d3411d9a120c70c5341890a11fc70b4f4f81de3d3ca7a4f49806a07f4a40842c87031bf417d838f07025164677438187020becaba934105fa0bd43458f49003e08d4abcc6a90d9d55d6abc84552ae955de37f8ddf83e208721c0d34105f6396c1c08ddf2aee55e639e9216aaef1cf486f84550bd555d69a082fb1cb53d4e25884dc87031bf417d838f2682377c37386ed0dfa1c0417d835d07023d4c670814f2a1a332a9a0c6fd05f60e3c9a08ddf0dfa1c0417d8e7327b633bc0b1928ea8b31bf417d8e72a6834d0401f86fd0e020bec140838f1ce632d40718d4104b62bac3b28771012206740989459251d55ce2a086b0aae3017c2164cb58dfa0e3c7398cb4826b015409a449580b21bfc3808494aadf11fca7a92c7a58e20d2ab6c05d026912561fc84949f0700f47c1534185f64d04ab654f588fe53d29a0cddf05f61bf4ab7816f268155be380816324ae4a3aab6c6fd071e39cc677556b82ae337aab4c2c5049e1dea7c1d3fb1989377e37e82fb071e1bf417d8e731f06377c0858ce129df055c6774ddf9f060bec37e8ddea8b30bec37e8e73071e058c677528f8dfa0e3c7398cca9f07007417e82fb1e913dde55d8adb1ed715bc5624f538dfa0e2c1c08c9a9e93407c72dc6fd071e39cc64d4e518dfa0e2c1c08d409bbf0e3c7398cef02c6332a6e3c2c10d4535de35494ee946328c47ce8fc5048237d2518ca31049e090c6e54a319ef2096c6ec425784ae3e0c1318dc684af095c12c8dde940f0eac0eb83a4935728c40928a06843f087c4d58d77049235ca4d5c24f04c2394210fce5b043e35fa12ec25d13565162775cf49251e371275bc1250246283275ac243049e374a73ace751ea6093c6db4ead9de23dac7b24e7584b6090c6dc4dd78dee19bc9674d899d6e36246ca82471d69372608c81949b133ab41248d888c9319246eb8f771b9129b65368a571545375e324825504b6090c6eb41539dd636fc73a8d8502a63662ab3c57128f555962218618aac7022c04491709c7714042b7852091bf140c0918520914b38ec45248d38b06485a011d55311a6008c0448ded11bd234e011875111a548fe210923f119d5586220845691a7234c0114de78842379a90cc5b50b0648628c9c0850112464a945c01b005a0872798c6430a5113b634484ec9d5b093c1308eac8047008c068802f2ac21ccca0684409d031bcc37b86408917023c2454e3da31619e2499c03b1ebd236e38b813b2515) (ReplayFast.packedGroup 6 0x136292ec4d303c60b3cad195c8a25b0b6c867c1e321770f8c1ea477f859e42ea137c2c104dd1dee0f182b30576572470641fda0f23a520f1d25d1c32078c2598e1d03fa44b46b441fdab0238543bd925d1c32078c2598e1d03ba4e5470041e39c0a07f46b481e31c22076c3bf8e0083c707f46b48e052b0238543bf8e01089a07740f18e1c8eff5604ae88e148ef7113470d41fd9c0a07f403f8e0303aa57b20fed25d1c3258143bf81fd1c1206fc70f824f219e1dea3aac755112d58160798e048eff188cac08e1503fa38243bf8d69088e387c70986271c4246d4ac08e1524ba38640fe8e0900ce06fcb06950b0a7658140608865102a20cc26c847d0ad2162c2ee85c91c3958160fe96051c11583692e8e191c2e3b341f995f7a58e13623bfc77f03fa433c704477fabc6560470a81fd1c1206fc2228e1f1c26093cafb80411c421dfc8dac081010646d4705558183fa3824ac08e0103b63844161925d1c32381407996111ad212c4b0687572c27093c70f5611a4ba386425895811c020754701807f037e07f470480671c0a03cc0ed8e110586207c85681dd1c3a036c06c90110d72455470d853d086e3d3431186b71c41560692e8e19096207f47048067037e4e5470d8e0501e656042a18e1d03be07647088e03058601fc40f90ad02ae35a48aac4531c3e45547095581a4ba386470280f3096207f47048067037e560470881d71c0601fcb069611103e42b421b5611ac1a497470c8e05096203cc0ab8d69272a386c0fe8e09058a0af47108e0b08a610dc70990ad106e13643388eccac1b07f4add8e08ab03497470c8e05096203cc0fe8e09058656ec006539582b6381292ec1fd1c124e546b48e1f24ba3834ac08e052c26386cb06815b1c01583692e8e0d272a35a4b068e1f03fa38240ed91271c22381c16181eb2c22089ab09d39508aa35a2b06c7bb104a387c9ca8d6903fa382422a844b08a2386c70a8e130c524bf429e85412c1a387292ece1f272a35a470281fd1c1206fc12482b701e2115422584511c363854709862907e2542492e84bd0f76387441281dd086a150470056118c52112c70a560d83ba38029cace1f272a55d60758e04a72b55d40fe8e09049e06fc9ca8e150c525424867c2c3219e3842b02c2bd2bfb19c470555f7849e0b14ab455b38bfa19c43215575a25a387425e8e15272b1124af1525d817e07f47048629097a08ac70e81dd03be38041978e10a36b19c470b512d83ba200a867c1db100757b470243bf857658120fed5b3018e03641df8e0503fa35a489683431c1e407c00f82350c46031c80f80531c2601440b98e1b08aa113470c8e151c3e12c41f8955d0d824e520fec3bf1c0a036465681fd2bc605bc7108e0f068608e4afe863b219d0efeb08912d2bee3884ad980c71c3e0efc70a86252aea58321dfce1f225a3814afb8e211c02019406c95b9046a0f7439086371c1a1af4a908e210576381407883292b6606fc06d8cad067a0ce470891b50df60f7c44887d9100647ac1df8e170e8e387492e859b089619ac2b4844720355846afb8e2103fa35a2afbce012b66031c06c95f7046a08cca5f86231c2a5794b06ce1f1c02407c1ee8e0500a2014c706815b1c26557470d845507e2386436284b1272957de063801f203e3814af68d68a25b031c06c912cab6756cc70080c701b258346b4901f003e01441198e07068657dc707560dab66380470280d902de383cb06834311ed56ceb0895b32bc9584606380d90466007c0f8901f2c1a35a2ad9d5b3018e08bc09c8e1f07ba383412a90a51c0d56ce06380d92b655836703825b1c3d078e70d80c701b2578c6b48e05203e056c0b9801f1c02383c0f18e09068608ca0f1ce1b2bc635a4702815b1c020754701807f036a031c80f80511c0e014c0df82c303d6387caae82432c1a40c40f189e7279627a2b06d5e31ad2387c2e086291c2a112c2f655e39c364d660b88e0483fb387c702816f02e2383c70d960f0d260364b068e092bc638041a18233047257f40fe855326b1583e25f84b51c2a112470c560d849e0b140df8e0501d655a2b05c543086d58260078e0b0872188c9445607852e0c12b02c6bd05e145de1948232a29701c401180df24a60acc16b82cd1c16382470681ef2296089c3dd880f22ed580e25684c51c3203bc26e560181de1dfa92ec59b24b9573e80f8d68805b07e4705853b006a00b401382c11c42573c8c68e1d0a86385431e95e789a61102ae7c2b52bce3832923c1db029901e60fc951500f20f72114c24f0c5208a23d6c4cd1c390f7607e82cb046a407c3908e011c0a57bc70f803900a2014caae8259067a38441ee8e131c3e386470280f300ca03f47e9844d1c2a12c41f89247103a42b43d695c50822382c8788ecc87bb381422a95ce84b33804a908e0480f3114470281010596387c1a783431c22383c1ee8079046a58040288e072aba4f2c12c8a7715464a9c1be8adaac03040480f55ff81fa0b2cad955fd846600c40a44263ab62096c1318e071c1e0d0c83455fb80de0d3437d83fb022e3fec28c55cd895e5732afcc6bb1c3d57de12c8e1eabeb0fd42195597865e442c3dd88250a824bf2940c44b1c3121de703955d10ed452e01186290c4e38548a58e208023188c0088e1905a2382c1658e0d05b2388403282b325022184acb86a50d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x579c1fa8e14a00b00ac2af863f1c122b3e7a68e1e91170d4c96745ab8e9a172a2afc55f019602e4708863f1c12044c08b96050656386426384c30b56222c70196051c32130c70b84c71c3a16342628e210c8a3824b028e19098a38543168ace9117584c6b4919f1c1e093470f455f8226380cac284ad0c7e382403381131c0601fc12c87830f0a218441583471c42157c26584c31c2a38648028e1e8abf044c701807f04b212b431f8e0900ce1e1441583471c2e3884256807f04b2019c3c2882b103e42b42af858d1c3a134470a862d2be9157e256846b07ea0fcc70a8e13088e1114aec4347895a134c26a84cf1c2a38742af8e16817318fc70480670226380c03f8259039602e41958347095a134c26a84cf0f0a385470e8e171056157e2c6888a868f02e419581131c06072c31f8e0900fe045c08a82590056078c65683470c4618cc70a8e1f1e9a45f4705855f0ce2387470b84bd0b1a56a28bec25903de0e4c3dc90878f66412684c82709e9b078c124824f1c1a57246b4455f8cde19c437d955b0abd0d1e015802503c6037c05c832b0226380c31f8e09022e045401987df068e412470b4347806602e41a387811c2a0cac0898e0300fe09640e5863f1c12019c08a8117005600940f180df0fbe1e1441583f500ce078c656846b0b16157c37d866f1e99157e2ae85de868f02e419581131c0601fc12c81cb0c7e38240338033022a045c015802503c6037c3ef878510560d1c3cb8105195a38748438e170b1a3bd41c98e0b0cde1bec23583f51c2a157caf350879c06412603386711e9b421c70547df995a1f7c70e84bd0972385470b887fabce19b49a047df8f0238542588e1909fa1ada3c0c55b2bcd0d1e05c832b0226380c0e5863f1c12019c03f8117022a0964012802b03c632b406084ad01be0d1c70e8781096212bc70a8e170ab618cca8547818172044c70181cb00fe096431f8e0900ce0cac060802b004a078c25680df068e38743ef87b71c32447c07f8e051c1a35a41ef824705e21ae4aed8e15096e385c35b86230f7257f21a3c4b3097a576c70a432b804a00ac0f180e12c0a037c2648e188173044c70181cb0c7e382412c80250056078c710832b01c2581406f8e19098a131c70a8e1d0c5a1d1c05c887f0d4d02e6b028e19098e38742618e170b1a02e43c0432b9c42044c70181cb0c7e3824033807f04b21d6ca3480c1103e2054856832b0a760d1c7a68e14868f14ec0898e030396009401581e30ab638743a385cf2092162c2c68e191c2e13842b4432b8226380c03f8259039618fc704806728d21e0c430832b1c3a572c3a382590d4d0cae31f8e0900ce044c701807f04b2072ca34881f215a1e0c83c8033235e385431683471c1e0cac116d17d04590d1e94a863f1c1218b403381131c0601fc12c81cb0f0641e408b8115003a32b419483471d2a08b481286fb1c1607acad58e071c1a17dca25926ea8d3045408984c1097e12ec70e8e151c2e155ca85475b83c61d6c38f872102951d6e08b8115195a17f437d463f822e045465695d506aa1bec2fe95d68c6f18dc31f86fa88d332b49028e21097e188c03f95890eb50966159803108d20964119429b9c3203fcaf242598536388412c8e1508d202fc08281e3195a0ca418c961d0c4618d4359920528d2045c28b8e010bbe38748b3878f2c3f2094b05561d88d20accaebc03104690a6e23482b300621a4c16382c1057638447058e0d2bae08cc11a91d10cfe1a1414d83c304fd575e23482b3006208cc1608e0b0ce60b1c708869304b211a4159803106a2190411a4259abae587412c8e10ac3b0c642348033195a0b1c15f8e211c1618f433794692bcd0966aeb8469069e0cf412c55d788d20accaeac0310465529e77a8e16a5d340ac70052e3846a481631a94a688d3382415e8e0b0586384490283a1006600ac012801d276e4b8c1628e210062078c656866f08d2387488485132656157408e5109abaa145c2ef44699c120af470582c51c4219c470b82c31c2248141d08e0307220adc70681e300560acc97195c91ad2009470291091c3202fc082858d1dea1e6c415846b08d20fd49308e15088a575a902ce09056e38340f1802b05664b8c1618e11004a037c15e8e0b006240f417c9204a5c7382415e8e0b056e38341618e11058a388415981e3195a4b8c1eb83d3063238141f1866f28da0d4ca908e00a5c70b1471084cf1c2e134c70a83f509aa387415e8e0b0586384405f810507220e84701858d1dea1e6c415846aa2130b1471081e3099244228aec2b303c64ba419f90771c06052c082853b0aa638549718e1729ba20743c9915d1de94b8e19f82b32c3a38341f192e2ac3b0aec15a95fd1c41586e0e99589067e3842ac0c1e3028d4b1e25a84d71c2e3b34ac083f3258d40460e39010ac07189c162824f044e1eec41e9602ac335724af2561783863812af8c2c50a8618b4af855bf80ca019cadf8e00ac2b12d425f84bb1c32385470b808b1101584612394d2abf33854afc86251c3d57e670a83f1096210cc85688372bf2225ab06ce131c2a0fc42588069011658140f184cd2c1a3884702961100d603f4ae490ff220a0b347048e0b1c2218b40e291112b89584626b845aac1b133426b81e3059e572422d549f8632045ca4f55d1ab5e387aac0d60509ae385c7669395895e) (ReplayFast.packedGroup 6 0xcacb0c84a5802a388403a8e01039201fc3c58e1500ca096425684cf09aa1e1470b8e1d104a12921a3c0151c4201d470081c900fe1e2c70a806504b23834acf85130f0a20941a384cf09aa385c70e84a587ea150c21843479c1a01d470083ad1c120d1c1978e11065202e40bb8033003a009401581e3094a01d47008cad03c605dca5680151c42383405c834706520eb4704832f1c2221dc70e959f0392096403f80650a261df43c9810503c60f5c3388391294d21de015802500660074018958d07ae4edc99591090755144e03a8e01075a38241a3832f1c220ca470680b9002a38840bb878b1c2a00cc00e80250056078c25b8e170ce212961eb93b7259d0d1e70680b90f16385403a8e01045a38441a395a12bc90d1e706822d1c22567c00a8e2100ea38040e4807f0f16385412c81052136150c2a08e1d1c3645ec2f290e8845b02e4acf80151c420eb470480751c02072403f878b1c2a019412c80250056078c116877d11121294414853b0a86382c70e834701be19c470b83f508d60a6e2c5940a845b1e2c70a80751c02009401581e3053502e6acf80151c420eb4704807502ee52b470081c90f16385412c810503c6037416d82d51c22382c1978393017212940c184bd0962162c70e8e190bbe144c85b4015875a38243c58e15002a21f47064015802a1e2c70a83ad1c1218b403a8e0105920b347058e1103de57cc19795f10a8208b470e8e1b0f0758142f28e18802b1e2c70a83ad1c1218b403a8e01020a009401581e310ee005407096052b3e155c06f8e191c1a0cbc19684c7098638447078e1d1c2e0f8c8af8886802b1e2c70a84bf075a382431680751c02072403f806504b21e0c3c29079104a08b443f8e0d2b563e2400a813b087121fe03a8e01075a3824116832d1c1e0cbc7088877219d08b63c58e15097e01d470081c904b201fc0328785104a1e0c83c83ad1c1218b411648778f16385425f83ad1c1218b403a8e01039201fc03282590652155c430c7830f0a41e4412822c8aaf1e2c70a80751c020414012802b03c60384b0280df1c32131c2618e1d2056385a1d6c0310aae0eb4acf92df1c190eb60bb855710c200c443b82d105ae0b2c7058e111c1a0eb425248778aae575a430c78b1c2a01d4012802b0062078c25684bf097a388470e82d90476037c18c811d0a2e202e289940a894b01d4700807f00ca0e4c2528e048aaf05dc3c58e1500ea3804012802b03c6202c16c8557053712b4258829b01bd155e03a878b02ee202c16c832b0c6a38040e4807f1c2a019412c810500660074012802b0062078c65680c12052155c8b38edd1c3a14ec26a85df0a2e2e64119480ba95a3a0432086f502391f6e08c811b0c6d1f2e85d8e0c8f1701d4700878b2ba635a23ccc0751c02009401581e3231e040470890ff065e38223cac44d0bd91e2e03a88028eb7091cb088007044905ee0bd8e208c7f1e2c74a455f8596155e018917688d3426c1d6c329046d02e63cc880b0f961e5485a81ef065e09b411282e5227d01d612c8105006632b40898115022e380c03f80b90abe01d471082cf05b60b5416c8e0d1c22382c704959f0726019c3ad83ad1c2a1e0470e887f1c2e3bd425c908a875b02e403a8e2105b238241d682d51c1607bc12c801d01920b3c70683db2b76089a1edc2472b9d0eb605c80751c420b6470481131c060b6c70882d51c160e4c0f78259210d01d605c83db1c1a0b241658e0b1c1211a43d980750c461ee4ac196131ad101d623487b301720f6c70682cb1c12019c0898e030592382c0f7855f00fe0964a34877d075a38547c4958300ea35a21d6c0b907b638341658e090226380c1668e110592382c1c98115075a037401984410aae387470f87470c4e2f72234c1131c0602e41ed8e0d059a38441648e0b07260b2c70481ef04b241221edc0b901ba045c08a8033006232b431f8e0907b6385431b8441028208da1edc1131c0602e431f8e0905ae38441688e0b0726567c3ed8d69022a1f7c1d682df08d2383c1ed83eb152511a60898e03022a045c12c8031068611a411b47df84c2387a3edc0b90192467231fd5ab2b3e096400e80310c7e12d425f94691c32385431184430896384c6b48e1f0d7a474c43b876b0fc221741778661050243da31fc55f2b3e566470f455f8226561a1a9c1e302f7452c70f40b99c0a05ec710802b004a078c2af80df01c20d4c05c96152b2a38321a9c17b1c4218fcae58e088173044c70181c10c7e38240bd8e212b9618fc70480670226380c03f8259005600940f1855f01be03843c1886106a638540bd8e2101723844350957f1c3d0d4e0bd8e21200a00ac01281e30abe037c070863f1c12044c70182590c5a12fc9a0417ba00a00ac01281e30abe037c07080b91c2218fc70480670226380c03f8117022a09640198cad2ab6385ca2583530fbe1bec3378dd71c160ca40a081ef22161ecc85a90991052207c138817b22f90d4e2af944b0d6e1ae465681e30226045408b80b91c22556c70b90050056009406f80e11c060964082835311160f5c1ea839107b2410c70682f10fb61e4c77a8e1d0aba4422a25ccad03c6044c08a811701723844aad8e170c4618cca258e14aab719b4338888b0df5512e802802b004a078c2af80df01c218fc70481131c06096425b9341ab0a54228bec5fd08d6)) (q (ReplayFast.packedGroup 6 0x2054138832f002a3802138c7b90f6e20243d988290016078c1d6827111360d6c1e042718f721ecc84c81ef076609c21d6c00b03c61ed41dd835b9c060e44830858b0b3e385c25d95ad08d504f6acf8e0500160bc444883e1027a38421a8c2b7096218a4ad78837215a42d48bf4347899e0b3cae4432d80165602195ce05038e070470e94db1c0509662589152847712c4ae8422d9c2a382415b9605095a451471084d51c3a2524add950884573834362959f046a07c40fc8e071c16095485742218016078c70295e103fb05bc70783432bd9060e0e28e04827b41dc70740b9856e002c0f18767216a1d6c92f8329028902de0a381450a961554a314075aaea35a200ac00b03c6051c0a2853b0ab60ca470e87471dbe173c44d83910b164184701401183c601bca6f8e0b0ed61f843b1882700c6008c06f90ff05b20b5c7068e211c22567c13086bd097647ac1df83b71b8d0036080877e801700cc3c58e15002a380c00584ad097a12dc2588e1d1c2e38642cf84eb08f5002e702800d016e38848da800b1c3a060c0088e090f16385403a8e0100ca09640e18157103e35a40ad90ad068d02de03a8e01003a02dc7068e0502ae40d46b440b78f1638540088e090c5a002c70e800d0306088403a8e0104b256acb0b80b8801b08840088e090f16385403a8e0104b208ac05b822d1c4218b40068e11059a0b4c7068e0b2b5645143dc8e190f76209493e957d1c2e402c70940b781ba08840088e09001638743c58e1500ea380408280b72c0a567c70c8e0d0f320b3c164813d1c42382c3c6862d03f908b611080111c1201d47008259020a0b6c16a8e111c16073c1979114845708840088e090016387400a8e0300ea380412c81050b3e385c041822b045a388416d8e11039e43e2116c0151c06002c70e859f1c2e162c11080111c121e2c70a862d220d08ae06e82210016387403a8e01020a02dcb02959f1c3238343cc813d0f0e20a411d4221801638743c58e1500ea38042a08e1b0f0601d47009617002238243c58e15045a384411082cd05a60b6c7068e0b1c4202040f7862d2b56414a110c53b045601d470080111c1208841968e0f065208b4708878b1c2a078cadd832b2b561f2a195c0111c12005470180751c02019412c8031258240c470581eb074248ec1e88e0724de0a041ec90731c1908863c58e150a760044704800b04423872116c78b1c2a01d4700853b002238240058e1d065e0886110822d1c4246d426a95bb04b20044704802b159e4092116c221002238243c58e1500ea380403282590c5a2184115c00b1c3a005470180250056078c0418e17099a167ca0580de8443002c70e80151c06078c06e82210106385c2cf85de8443088470680c90022382403a8e0100ca096400e881f216a08ac71082d51c160f6c885422b8f16385412c862d2b5608aa110c0111c121e2c70a80751c02019412c82cf05923884705862d0102088474a4011845a0cac1658e0d2b3e01d470082d71c22073c008432b8016387411682d11c16020412c82cb1c1a567c03a8e0100ca0b5c70881cf0f0a20ac11d80dd020a00c40f1910f08d108ee00a8e030f1638542c5859f1cae385a116c22d00ea38041958e2104765792195c0151c06046c08c8031195a4b8a11dc78b1c2a01d401882331c3e0f7443a8e0c845b002c70e80751c02009401581e31c32131c70280df01fe57a20c1c0250056078c070960501be131c70c400b8062002c704818305ae45dc0058e0903060b5c03a8e0103a21e2c70a8543002a380c08d811904b204140188cad22ce1e3c412822d21360204041800f1c16385c21c8623047619cc1a886fa845b00c41954183801638240188e11030608b4acf8e0d05960cae2ab8623046908b6708822d0f16385408280751c02060c8b3878f104a1e240058e0903a2150c00a8e030232019412c8031213657140078e0b08720b4431191b5047638841ad8747133108b63c58e15020a01d4700818322ce1e3c4128789001638240e8854300ca0964116909b2b8a5822116c0151c06046c656959f1c1a0b2ca5086230aad060e0058e090abe3834acf832900ea38040e88031046e0044119400b80ea3804005832f075a3842005c1831c1a1e2c70a822d1c4218b419580751c0207442a18259020a155c005909a875b060c706878b1c2a08b4710862d065601d470081e306520cb485d8e0e86571e2c70a80751c02041416482cd1c163844197863f22cd08b68da8e0503063834167832b00ea38040e8878b1c2a150c12c810521365484194832f225a38420c1c0751c0207443c58e1500ca0964acf81831ad238141168e21236a1e140ad8825068f455470d422dab3e01d470081d10f1638542a182590c5a56ac05c4183ab3e01d470081d10f1638542a18259048e0476add80b9a3da541c21c40158f16385403a8e0100ca096403f81c9002a38341a3959f0c4602e470e84bd2c3e1e1205cc015068e0eb403a8177295a1e2c70a80b9096e385cac58646817308b4708802b002a383405c802503c6567c25280df00ea38040e4807f02ee019412c8105006600743be87930a260ca41eb8391276e060c08e858b1015144e03f83ad1c1201d470081c9002a3834acf83470c460964ad59024845b005470683ad1c1201d4700832f0459005600a8e2100ea380401581e3059e) (q (ReplayFast.packedGroup 6 0x3804ad78837107642b43f08437112214ecaf58e10805b0cac7048e1f01fa383407f8e190d8a04f470a84b101c2089431180691c0a01ac00581c32b5e20dc41d8833215a1f842198259086e224400783f51c2638444328e1700a600b4a41432b827a385470f80ff1c3203f470680cb0192008c7a68350844b04f470a8e1f00460894704832b0192032c07e80ff1e9a38341a88e18865704f470a8e1f044a382431480791c42008c702806b03c60cac1168e0d001a0b3c1a38e1901be385c25884d507ea38742199013112d08b6704813d00f2388470f802300d6078c124832f01be13241168e18865f387c124813d1c2a18a403c8e211c0a0b5416d8e0b1c221ee48178890865704f470a8e1f044a382431480791c42008c035800b03c60bc470686c504923864264845101be384c16a82db1c16384422a87b91c361eecacb88251c02460c97e42f1827a385403c8e211c3e008c03581e3001a0d1c70c8e172c0a12c41fa8433215a20dc26c926105df014c80f422580f2388470282d929fe4a24a2f927f2bde382c00f8e07203e020409e8e1500d2387c07080fd01fe383470c82b50506095425890a6827b01e471082ef065604f470382251c1256dca2f42259c3e01e4710925d1c1a0bbc07f8e190d8a04f470382551c0a0cbc41d87e11122384441b90b52b3e0adc0f582f12872089209ec32b1c3e01e4710925d1c1a0bbc07f8e190d8a032493f8e09056e0924197883b0fc204f2197c32b1c3e01e4710925d1c1a0bbc07f8e190d8a567c702832f2bce574c44b835babba3802195ce1f00f2388492e8e0d05de03fc70c86c52b3e008c035800b0c4618f470482b704920cac3ee87e3216a20f411381e903d6381c0288037065f0fdc1ff835b1c250cae1958e0b00f2388492e8e0d1c3e18f4704824905de03fc70c86c51c0a078c44895df1c210cae03c8e2124ba383470f863d1c12092415b862305de03fc70c86c50f7242d43ee813d827a574c70042ef80f2388492e8e0d09a6387c0118e0500d6078c06f82b305b20b5416d8e091c16384412481ef05de188c11390b50fba2244362928085df381403c8e2105b638440e282d51c16020492e8e0d1c3e0b64704824900ce0accacf844b1c321b1444887dd0fb242d4432910b095e12cc1978e171c3a38041ff878080f3387c011806b001601e431386251c1238542258e192c0a12d435d82ef1c0e01440f8803707de0fdc1ff8e132ade385a177ce1f00f2189470a86271c12188c17780c92b6e08d2177ce1f00f2188c3128e150896386435d84b52c0a189c70492891c160b0401181e3088e384c26e92c71076132c3f090ff1c1a0954138c28305dd01e670f82710656386422880791c120eb470382430a590eb61958e1904e2385425f84511c260fc4219882320f201e470480ff00d6078c43e8e0d075a382cac187b8875b4414164829704df139c182407980f221541388e15097e387c1958e1908a2384c1f88433104a03fc03480231c0a078c9448e0b05820eb4af787852b3e383487f82cb250e139c11a826f24560c121d6d2891c16387c98391d91c1a0aa470382550506298a03cc2711c2a12fc70f832b1c32114470983f1086642b4034869300463814035800b03c6191403c805103e200dc2ff864125ca1c8470090692a2a41ac0e18e0d1c163844acf95c480f31a4c13886451c2a12fc70f832b1c32114470983f1086642b407f80691c0a01ac0f18e07279609bc03c951529be3834273959f0d7a095447495ef0576207a137ce1f06563864228955d1c0e09c470a84bf1c260fc4219881d213203fc01181e31c1656d40f690ff0596139c182828104dd0cae1958e1b04e2385470f88751c1a1aecb028e0508a6384c12c95f9215a387441b960d06b50cae1d6885504e2385470f86bb2c0a12fc03480231ea620dc41e90ad086610dc1fa853d0a82385c70e8e01065613343bd8784875b09c470a8e1f10ea383407e86bb2c0a12fc349802303c6191487f83ad1c26114c70d8f53106e42b4219843707ea14f43d68e16875b09c470a86930c8a387c01181e310ea383407e90ff0d76581470282592bf242b470e8837099a0d6ea7a8e1684e309c426284d10f2909c670f802300d6002c138835b1c1a092412a8e091c0e01440f8803707ee100ca8d435b84e2387c01181e301fa43fcac18e0884e3387c01181e304e238241ad8e0d01fa43fa1adc2711c1256e4702835b1c3a0eb470881c507be112c70c84b51c3e1af416f86931c321b5447488e520e10eb670f86bd05be1a4c0118e0505ae44741198e190daa57bc19e95bf096a0eb21adce1f0d7a0b7c011877b0d26381403581e30982071c1ad8e1105ae037c11980ff067a56fc70c86d5075b383c47483e120e10d6e260874711221a9441387d884e3387c011877b1c0a09c470e81c7075a38441d98e0d2b3e1af41ad8890876709c470e83ad1c221d1c70f80230ef601ac0f180fd220a382c3dc87bb101e1a9a1d6c4c11c3e008c70281e32b4a383416695c884e3387c011877b1c0a078c13880bd038a07047088e032afe566a138ce1f00461dec1388e0d2b3e1af41ad813d1c025664b078fd286b7019c70f802300d6002c3ee87d9216a47ac1138f8d1c2e07a470383ff00a200da138ce1f00461dec03581e301fa4414ae48e0b059a1ee470887b71012) (ReplayFast.packedGroup 6 0x13ac80d4079a96601e41128e7702d6368a112c15f02aa3632108c60327ad078e037800483a30a2c899831e82f7106c48a416d8dde1bc481c41698d0209f44d2919882c31a1413b867a829b11cc8d0411d815a03ec81d40bd8d22240205cc6f70dde0d6203cc16902c205d40b64075826236fa016c10d29c5005607991ac80231adc267867a801712440594003800601e2002c1f1249d000e0168d69002a00b46b496130006001470281011c320cb429d802d1ad205c470d85530aa2385470e84b1038e002c0b782c31c1e45747084005865a001470a85531c3600b49ac8d68800b00b46b48e0d000a3824196853b002238742a895e280230adc0168d69048e12f44a4800b8006038408e4005805a35a400581e300ea0512001c00b03c602f470a8003000a134470e81d11c02051c00180bd1c2a00142688e1d03a202e4700400580060014b0b8e00800b0cb41088e110006089405e8e1500e200b46b480050022382412381e3017238040e481d11c063874043918d02f502e60a68e19044a02f470a80111c1200140168d690aa602e441b95d08423000c05e8e15039e074c1ad40038452382c0448225017a385403880050022382415b802d1ad2091cacf806303c6084440f80831c2e132c06f82d51c4208ac31180028457004470495cb10a908a611280050022382415b802d1ad2567c0318081103e08460168d69000a00447048247029a38643b381831c2602f470a84450171060e02095b0829b089405e8e1500e200140088e09056e00b46b4959f00c6078c262814d1c3e008c06f82d51c1602040c1881f0ece08420c1c14d017a385403884c503c6387c01180df05b638440e981cb1c3a4694701414d9c3e053470b80831c4202f470a84c5044a00140088e09056e00b46b482472b3e018c0f186bd0c4e452c7088183111e47ac81283b50fb20efa0c1c1831c2105367108225017a385400280111c120adc0168d69048e567c1148e11029a542c2248e1f24be55a42ad81d31c39053600881e3017a3854038909d000a0b7c710822905ba00b46b4800b238a10fc92f814d0e4256ca114c0bd1c2a1314112802d1ad200140088e09048e0d4a112c079017a3854038802d1ad200140088e09048e002c0f18145028e0ca42ad8e1d0966130425c8e191c42385c70f909d05aa382c885908f0ec608468e984431c2502f600581e3042202f41124211805a35a4002959f0022382415b82470421089603c918300f201b411484b7044a385a114c0050022382415b802d1ad2091cacf811c844b089470c81e3213a00140088e09056e00b46b482472b3e2cdc7108e1f05aa18a470587b90f76423c4128763086a0024b084225800a004470482b7005a35a4123959f09620846add8756802308441688e0b05b23884002959f005a35a470f82610d7a00448578e068023001410882d91c42387c35e802d1ad2098416b8e1100de002c0f8801129ce384c8e9876b0fc2569a008c1f1000a00b46b4821105a20b6415980dd019e01bc0058e170022474c709805f006e0ff433e421180de00140168d6903c6089470c909d1c2e08a470a87df042108a61128e1900de078c26282288423089470c806f03c6084470e84c70453568c06f4211844a38640378e1f000a567c0168d6903c6008c06f84c91c42189435e82bb2b1e227c3f0885d04220efc33283831c1d0896037800505be078c70f802301be08ac70f8225087a3852112c623095a00b46b4800510ea38842678e1721ea42b441b95ae84430ad413840059c1a001470f4211ac36074470041fd80823d3a0f7c2c92c0d04f612081eb007e56c410887af0ed500160168d69002a001401181e30c4e18a47108e15059e4522002c13d0009073601f907c827b01b403cce01005a5792002c02d1ad20014127825b1c12381c834807583fa3812002c02d1ad2001400ac2211c1100160028e21004600b46b481e3058a01e488280df1c1601d416687b91c221edc8478809102a1d8c00a8e15097e1d5a00ac02d1ad201dc02080151c26111492f4079858a008c0168d6903c6037425680790eae385444084d10996386470e8e170d76564cb0181cd03a607bc7018e111c160e8493781eb1c0d01e60168074800b008c0168d6903c600341678e1901be581425684d3099e385470b90f5104641e4002813d23b600fc703928700f2382209ec02d1ad2093c12d8e09250e381a002c1e30046003470c802d1ad2133c70b84d31c2a43d4412876d104641e426a8e1d095a581403c8e090c7600141318802800b00b46b4800b195a0014020803f1c26381c83481f1249e0ca41a692e880f300b46b4800b03c608a419495e11c0900b61128623005a01e41788e0c80f300b41128623027a385403c8e211c3e008c035800b03c608b470c84c908a2037c70982d905aa0b6c1f88e091c16384422a82490f72386c3dd9597104a38048c18434845b00b41128623027a385403c8e211c3e008c03581e309621b1411682d901be133c11d8e17106e0fd4888402d844a188c09e8e1500f2388470f802300d6002c65680c901fa03fc7068e1909620cac704863b005a095412f8e071c1e014447b81f1067200dc902924f07de101470984331c2e42b4ae0402d844a01e4710832b1c1218ec31a8e1f01fa383407f8e190d8a04f470a84b10c4638140f18cad005a)))) (q (q (ReplayFast.packedGroup 6 0x420a61cc1b51f42066a5eec081056a207a5e6c5b709e21b5c25380f9172d2d963478b6524562692293c40d0a4e0cba5cbc4a725b612825c8c50d02592d0ea3080370c0a38aa074c0e916852df6267847a96ef1d3c3a989d493eb17644fa4b6596ca18625baceb7146e04845b44b51a2da2d425b8d33910c12d9e35a91d096cb17e410a862096c748ac9e84b4f80e2117a577c0cf28c22bba5a3cb471446049c5e74aef8e4642445774b4389022d0a59fc12102462cfa4adc50712b52d0e2579096967346cc82a4af39872048c0908b6695d73a74a648ef0959f1bdc18c93d086ff0dfc5a68379154528865e68a21024e2d0a549c17721790afe16182bf1f5529d676d832486ff0dfc1ba8a769467045492341138632044a1a8c24906a128c625e960a945303cc7a94a09896a4462502c67f26451a3634692069123091c44849bd896e35ba4d5c47f2b99200e2da8802933312c48c3497985324efa4bbc29d20b10d1e045834688db16b423648b98c0222e24b8c2fb2a09252601d8aea923b1a2ca3e44f38b6e13ca48ac6812331243633f8da49203141c741419b83aa066a474c06b2979239628792b6913f0c64a36489b8cfe519a448c2df228d223e076909e911705546e148898cfe3fc2443c5b7121921fe210930c90fb0c5c9d348778cea19ec269897090eb086410e81f31f1d218602d905a907704b4098805d239d12e625c847f1c6a504444c421180da02240f9810b00b600dc81e81db073a41fc1088146905700fc12d95b08d5f139c34386af087a4dea16bc2d704710dde2f9864f0ade0dda413c68b2371209611a92870bf6186a411c2ff0d0e25e21e9c68b05f60f4ca3e437786ee40da40cc7d30529202e230916108bd202618989949007161429947e38b7226f41f347df8a0641542c787d9823e4f9a277c5f309dd0dde948884486db16dca22436b98ea05e4528436586ca2d3c5c3836d16710d961b28b9706ee2ef21b2c36506d6303a3e5c71f0acd051685581448f772fc40938a288f6f17747cf47b5840e08245be47b3883a4ac23d7c57518751eb633d86750f330b5435b478fa3d2390a3c6c567021651023c5c31106491e269c589448f0f082c9c588aa8f07082c3288781a7560c9a3adcf611e0a055c6ec46c78b0a405a353c6810c411a9625884da8ce7011c2078819012518fe10688690fce54dc3064549829a1bd4a8144e18b7a06f21e9c219043a1a2c86e43498c7245c2125c551291508fe26a82db03be16e40dc808707a606f408686a50c7e08fc380824b208647cca868102849708fc39d86a50c7e0b6c2dc81b90496243404381df281613842cf92d0849708fc380873b0d4a18fc16d85b903720f4c0de810d09aa092ca05859f231604cc92b801f264248ea125c23f0b7206e40de87010e7604340ef82db09aa174483083a10ce6462a11fc6a50c7e0b6c0ef85b9037206f4086808709aa08fc1eb818f073e177c35387410e3e1b1c2a486fa847f1a9431f81df0b7206e41e981bd021a021c26a83c30b3a1a9c3a087210d8e1bec1a48337280a0fb407e94bb0d024a9c10c875b047e092c3bf423f847e1dfe572877b8e962b9a3adc2190eb608fc3ab475b8432092c3abc7510e0b1d3457446d5825614bc9d846a58b7206e435281bc8d93177c0c783d68d4b16e495c86a700e201bc00c810d03be0b6c26a86a50bbe063c1eb87210266234c89b46a580e201bc38f86c887a70b6c0ef85b90372135448e83d3031e177c39186a500de01c4364d419226d1a9e91b917a8d4b0b6c0ef85b903720f4c0c784d5037a0e840c580870d4a45ec8f992370cfe46e4374813324ae4feca86867b268e0186030847a8d4b18fc48e84d503be0b6c2dc81b907a6063c2ef8723037a062c18a80870d4a1cec36386a70df51b1e97691c7009e1b1c36481028d4f16e416d81df03720f4c0c784d50bbe18fc2a4c54909f217ba352c2db03be16e40dc83d3031e247426a85df037a0e840c58315010e17f4715867b0ce61384255805d290608bc92b82028ce74d1c23d463f9b664632307c6c90e8117fe37b8319062e2694958455f86224aea254c6ff0852524a08ec5f7029a1a3431084a900ae0a7408e45578c9e4a8a296cdf9090237da289c9271e3513b64d5812302422d8a262c687266d12ee261847a894b12e492c446b837201540db446982224d0a21cc2772aaa00a49aa432b86ce0caa21ac68b214510ce0868196880b01549b1425780aa02ba126c67b055e133c7a1424b9462093412b423f9462095c125823f1ba10ff60c7929324ea06e21f0c5d51f3d0f763418dae87b700d413f82d514090cae105832b064d0f46302814c87831a1413b82ae84e309c439843bf8d1240021dbc3b71faa3ea41208dfe876f3ad46f0825b1f090ece5ba8a7515e63cd45bb4113a5aa48cc1e1811325120d821d6c67f1b4a37b42b490f086f71aa4a67435b8d160bec36b43538d5a4612197c40d0c150cb62fa93cc85bb1aa4276427184e21c1436e86d905ba31b45bd8ad50cba082c1bd89768657231430742f184162b5216ec7050e0e31c42fa870918aa1c0c21f864084e31c1413887070d5231c2168c37b15a909c6382912084c710fc8ab425f84be048c0928a0884bf28cc0908b648477022c03782d926dd08b65278121170d08ae565837916e108a60b98b90844b) (ReplayFast.packedGroup 6 0x9c1b78ff680df023c14a4027804e2724037802700e21d2c5bb89970e1213dc4ae80c5004a0064469898901a604bc4608bff0246211c449873106b6240c05688f10006197404792e112e5034e01380710e962624037899701ae034c6f185df06564a4c4a591c112450cae2dc92b9246d01be013857d1271009e013806f004a006406ac1331fdd01be399802712ba0e1c2c4940d01aa01bc4888917118e2424111878681ab25f44ba8787125101be013895d070e1ccca06858900320094099806d00d604940379567125901be037929d1d61009e2da887f12ba161c39b860b227a15ec06a80c500da01ac00c8027043a0cac4c8893511c226a448b8787041604ec6cd9235048e0c14717432b92ba16d443f85870e6e182c195857b1006237446c88cb11ce231c2f9864d0e260c3c9c7907b0fca102c70b8320900725742da887f0b0e1cdc305832b0af6200c45dc9370e9a24f2401c2230f0e263c2a289108f0f01bc036813b1e1201bc036806b02764a5c6ce432b8c160cac89e89bb0e9a2712195c4ff1006047c30588cf081616d443f895d0b0e1cdc36f832b0e9a26dc478878712450cae4738937135a246c328832a8c17161c4b240719272160c03845458ca24a6a038c545081601c403589c909ee116a2a2c983127215b42a289bf0afa264c81b884510da182c4b788bb134226c245dc545137e24e44c1856d0afa264c81b884510da182c4b787d312ba1bfc4e484f70d0e48bc1ad82df11fa4bfc1028295011e4b4c45d460b80e201ac30589b119ae2722305c5f311d6182a4d0c5f3065e23ae32888ea927325944e4489d8ae240da3a4c6ff117d15164e4807100de01ac322930113aa1a4c4b2857d0b0613dc2b689931306116c3878501081640dc41f889d109615143a485c10b8a26842d685ea8a8b1c3c037806d075e1d14a4c8545027624e271dc5ad246d38c62d7921a9c5f01bc0368ef71c5309047814e21a0ba161437892fa9c3f39d47ae8dc504823d924aec95d071e505c1c44e1b8212386a70ec58b08f5386e2c5817e8a4714042914e19816206d25bbc573132d2596038806b285d257639c8b7712b90dde206837692bb25744b24e17823e14e270ac56f206d2d3e1298ddc92c317cc326860a92bb1d344ae896109ee01ac2c48b4e91a716d446949618e962582709c27d0755384602e93d29c1f19d433d82d5250537de20e95588c3b412c377861c9bdf16f429c4ddf8dde1bc42c3903897ff048c71d47f58fea08da5b8d0fb06691fd62fd81f10c35124e24987f4959f1cec3674493892606940cf8e309027398c0d28f688823121402383f104b2204c20849278b361334a3b451394a6290c2e28a3e869b12fc21b400583e20144002834c85d31c8c2b38def0df2144a002c00503e20ba2402cab5185a196c61247db97f2304c2e28bfe85d70b941758b288f27160c3acc5b50a7118ee7fd85368c6b1a2c88b46158bbe17b2289d3d7261d0fee3a68c7e8397072c8108393100a1e4c0c043458e961d4461743398a2e145401b42e980a208742fa951a846710ec3ed80368393249c2898e29090a3c8a0b9c69104490016a898051203e032493f872102e6008cabb806b03e2072400283fb08a611446ef86150466515ca0585ec83930c6470941bf95ca299c1748aa683473014a118c0e82e7114c228817303463b447f981671edd068e02881f1043a37dc16c88f703e2517c31a86230c76449c0e4844708a605cc19c8b7109620144abb806b082a185c20e81bf01122b3c4d2945704660d14afd8e7f1e4e3c4c77195f501ea20743b881a31c5e0a7474c41a38086068c92d41bf837e0144061901e837f185c20a8df705b223dc0f8945f0c6a449c0e4844708a605cc19c8b7100a255dc0358acf134a56444d2841528be18d431182d9096201a47938f131e1e515c1198345010657d407a82b51dc642b440f81bf0eb213542ef4df780a237da0e4c051039237de6fb951523b2535ca4a912a9bef07c40288e11069907261fc805100d607c4a41808b2aee0b6447b94611bee10740e44b719fda3b2c0b38f6c86ab12d4880434daa1e08d219cc33902e6114c74e81551ee10d1620a8087134a046c5cc433988a605cc0a78e0e839301446ef417388a60724a898173067200ac019811100a255dc0f8806b02b2056c80f8fe90192478443d927f068a1a3c5b8433980a2407c02881f100d6030c7094173aa260144abb806b02e621e4085834d06aa030c0024173aa260144abb81f100d605cca8891e121de49fc1a283390bea030c99c800482e707242298f2902e63c5a0e4c4471eda11447b784b108a63dc4028957703e201ac8939513203e44a47b38329018603240708e4524fe01f470981050632042c08681111de23cf4902854103923dcc15d909a9c27269410e4e11888e1c847a34e0f82b63b525b8d2b50bea2dc2706c5ad24452d9e5b387ac9c17058426791fc9c1313f43694e078d0a181413a86769c0b057c7b14e039ff219da700c077129200f40014df984ee4502119c06f006e08d41198517249937de267945f1e7e145c9024de19332477c8df4dd780fe44326e3c1d7073e37226e1c70122b536feade83609b5f0fa49334da5a72629fc6d1c20904162be26c6cb730ade2da26b7ca530e9a293a6b4c4b521e532b65928b290c9a2c8261dc1db07ce)) (q (ReplayFast.packedGroup 6 0x4b401b841300312ece38587071765367e17d86349147228c6cf8e3f1e653ffe2ba8c469edb15d46254aa39eda2a8a7fdc6df0c212e6e3a9874b1735098e38f826288c33cec23044f589ea0aaa7fbc3af218d3fce3488dc29fe3502c2f54fef8e962efa1b5c36b17c13fb62ec8e2e9fcb03ec9b54fdf8262000a7eed43b228647327e9c08f024e000a796c38d25553b8e08595bc9d9704344ec4eb7a03e03fc0659560825f4ce409740a38146129a10bd1e920ca085c28c9026938b015c02d81bc8c331c9c9a640759d6e01d42da8619138a48642108583119e142e2858e2313ab17bc27c90ee938b01d475b8681298118662da8de71d6d01d603a89c50cbe195c7658eb70d0201d44e2865f2a8e3adc95a85f5040a01d44e283850e4e4d3430c840b0aea478a4e2c0750ef71d443bd46af8d1e271231dc0d908bf031c182407588be13dc1ad8ee31d6e1a1c22f84f706b6008c4ea923f0dfe1c9c6d88721278e1abc7c2863b027e3c3c1c792e700e93c3e3938e729dc71d2c771865724d5117e75b868709ee435c88b80230bfe48fc7e98301210603f47ea85f725fe51943d991e91e5a542c22f91b7028e3c3a7eac4f71e793f4e75b868726ee13dc4118f730d561a1c86b802301be4bfca32906508f63d8e2d685d50bd527d6283857713e9117e011880b08be032c7b14f8f8196202a452d48b11493e36011893d0bf21862796c7230dfe008c2fb891528ae271437d842528ca422479684cf0ced3e2611a945f133d3e16223800522ad3dce20e891489eb4dac15644e389ea138c06f4f6d8c9e3db2619c5730aea30ca7b8c753239111864c68e9908c13dbe2ba857318693db63a58c0c9ecf104c4ba4f63aa1621da601c5ad0e8118ee011863a9547300c32b8aa29e9f00740584f439e863d3a75bceb71e993d4e35589109e9b3d343a58f4f95ba195c63e4f4d8e963d0e327865d15c51ede2d981891b75143e28787b69d6f3d0c27b8eb69e8f1bd42d14f439e7a3ada613ca491646023c6134f3d8cfe55e2195c727070a0caa793c2dd07593c8e38085090df53c6e38088fd1341139e27384fb01bd3a3e2d1873d0df518de21d85190c6d0f3e747845a879b0f341e780de9e2b4fe45914f138e761b5a787c45b27f6054a781c45f26ae407a77ac74b1dc71d4c5544bcd8d122f3276ec2ab1bfa0ab276dc381210538ce71985328f5f15cc3d74ed183be037a765c74b190d3b2648185ee9d6f3a0432e86590ef53ad674086590ea6068a174c14105d135d62e88d7497ff2ffc8624e8387860f9a602c7510ea63012740c75121a539de2e984770b4539d6a4583609cd708bca514e61825200da452c10b1149397e085835c9cbb227ca3949bf8796037a46cc501024e2362288c511137d256e4be898e834f22a42bb895b023e069a72bc38d1c2d391628193ef218938be2da8e2e9c730ebc8ff4e378aee256a717c5770bd1069e0d380bb0355385e2dc83ed07ce4aac4e081df03ae378c93d81b908d648a23f1cdb30fc650ca359c6b30d6a037a6fec057043935ee17f904e9af31a2ca934cd7861e155a633ce370b252ffe0bc93d497331414a574b77a9aa2ddc7ad815f1dc92ddea6a8db681a70724069815d16ee2e64240847f1cb92e667ee84851cbd034e0698dfd08fe12146bd4b779cc23f942418fde96cb48a42f74b63871a0fb25a1c0f906112bbe0eb81b694ef03e4059463b8d1624b436b4019803218ea174c01905d108ce00c82328673006419c4a7580322d0a430c01910c1275600c8b64939300645774877803221da4e2c01916c51f8e00c87e2869300641a446d580321b520b4c01902d117fe00c85fe88d3006423449bf80325002254c019095126ee00c904486a700641a949b7803242724d8c01929cd003600c800c935b0064aab45638032158a4d4c0191d91269600c9528934300645cc45f9803217e24cbc01918cd264e00c95229323006478a498f80324f024c4c0192975260e00c94fa91cb0064472497d803246424bac01928a925ce00c943092df0064a304965803250124aec019276d252e00c93ba927b00644d249398032441249bc01924a524d600c9262925b00648814929803247ca491c0192319246e00c918e922f006488f49118032410a484c0192045037e00c80de920700647ff4037803200da47ec0191ff523c62dc923686eb4c441ba92c2867f0cfca7e48eba37a169a473d21d28592386348916891bb140c09288d994ea4e72465c20d024e4154422884910da1fbc19283270dc24e12463c26b20ad23062b685ee917716fc91848938cea1ba49694397875e0e5a43fc03127c1200e0bc808f0355027600c95030326482c239867f07420d2433c918d09ea0274968478784ee4e840b04537885639ac29b4777816a263402b86a68e271c4c1d095028e271a0c239814d0cf217f48bd4639a41638e437a85b108e60534a9785a68af715ec37d460b863a04b22bdc0190c7114b62d89134881f1a2480d426d874206620f6c045050e07b4048877704d90df6117942486572b6c1be8a7681af042c0a340d5a8d6051a069c52d1af103161f8840e80e30c3c191406d847a325a035c6850ced009e0ab814f191d00962ba81230a4d0066035802706c6009400c88d301a901ae013836312ba01b40358025003201c44e488bb0e6e1614099815280e3) (q (ReplayFast.packedGroup 6 0x2eb2318cbbb0e6222348c8915a88bf1c9c97f899b071a4fec3188e0d2526117a706d2ff13364fec3938529071a2cf6760875104bd18c697f899b0e4e10bc9fd838d177613dc7b188e50c624a4c70b48e589ee008c33f90e91ea64dda318d025231d10be97f842f081615f470686311fba4d1c81446318e4e14a48ad92690e4e4ab4438875120f649143bd87ef27363fba217c67f25fe266c9fd85e71e9213dc2be8fdd085e008c88b937705fe23941a9442f88164bfc8ad874b17761c9c1c6918f08163db495688710fde10bc9c9938d0c622e82217cb3d141a29fc2178b5c9e933d2411b5193841a298a8c8c869255a184c3a593931709456e3a58bb718da2924623915b1701463e97f899b27f6102c398888d10d23b0451792ad09d9179e27b85ad0bcd4636a0592f8a30b1bfc84f4e75862a39d41d35079a0f217ba5f8c74b17e1460e4938674a2ff16f46d9908b8b063b227a7c0df22fa240c6f185d31e9d17e66d98903229110ae391908a883310ac20c85f89e9f52247a7914ea2fb16e46dd517b8b6a17ac2f7857728154576092915c86af4c6cade8356a2ef0f0c1f451718e4e1d44922934d04be45728b3c38d1f39457e093915d9bca4cc4398515b8a06455e09393ef29f1206640c87eaa2ab1c2ca4d939aa2a71d2c53f48eb88e60f742d881610f5a135406d88ea849b09dc126514b9b2e01641e04b9788e60f743d690bb09922e5a8a2c74b0aea4512607c0d9181d45262be943aa28f4a249e743838706513a8a2c751189d18c650d8ba5004b00942ba86d911cd10be2f9842f004a2c3a217c2230be608240478631260a391c2178073131a116289fc74b269a15d489b437795c62b0c55b8377159944de3a88c4f11ce0d12899c74b06e30e141b88a9085d7312c62382eb158544b63a88be09c4b023c71246458d5237b448695150ad21912895c65d0cb22b9a88fd4d70e3609fc06e8f3ea23b1d3c57447618ec21cc2175cf35161d06fe17581be90ff382406f41fb90fe07ea88cc65b149d44563439116855b44a489382aca2133cec2f74deb93da2ad40478a669bb73df46ed823d1bd5303e06390fe85d70bac60782eb2211444623780dea21f5454784510da60e0fa2885cac1188a196c62650438d16410a318c715044619443188f34a2130b9c5814399873247bc883c26b220b118c8ba42f58d16032417a82d309ea0ab424c86d2a2072a6c5ef865b17b14406a7e91fe8feb1a043fa4f01a766572275bc04f1d6d37467ae8f0102ae374287fc30507d143ee2108914a1f33cfc48a50f789d612ea855d44910153ba65868c17011e28d2197c503065d3a4633b86790c0611ea6decd9700aa0f02202c257080a032c8554d8b9b163a446de81511dd143ce01f95b0a1a71d2c3a990d2a117422c1d350e786a619da869c57517e1433e35485fd2791106e20d94f0865f103499e832ea15f017402a90aea1970f8406f4f33874a281c1ea489b9e66511a201d50b2bce00d4201889a925724ac19c85a4a17b03749a943db8c060f6c23850bb8192032c35b4c0b98161d3c64450b78e9e320a858c68323420b5433a50af89d6406e341901a913719fc44d8674a157110422c48e58bb217b2238c4712341176e25d856908ad143e23b85da88eb143c23a88e4a15311c48ba50a783be0f5a84fc68125a5427683d90629b2b1a0c6e14aeb95d63652848c5ed0bb22422766c5d90bae24426b6d0911ad93b1e9508241253d2bae57581632a5514469948511006d3b167668ec71d89426e1b88385150542663a58adca123124c12088a29b2b3654a638daca117522c1ab496b8d0a25aa23ac47501bd034e0698ab4a0a70b34182417582ea3f040af8f0482eb05d40ae8f089f673f9c7f084851cc53e4e3bd87058e0a2b92008c0110ced373e8298ab485ab0b5413f4c79a19631e41f44b4f969e4a946e782471f252d3e7d98b4f1efd421e0ab8f04a0fb3de472982871f5541ee3a8874b165541e626385e8a0ef0b5c1f4421f9dd602ec10f50738e9a30c2838cc5918d61714641506998c631cc2e28c8aa0b72a1409d8ab8a0b30374858445f87da0f9c4e082cd08bd149e091864d0be6149a2fcc5f912de38aa829c74b156d413e04480850186033c18482aca0931b7c2925045811202141575043a32624b49de80de8adf2c3c2b78b16a07b311c2b78c5aa077167c0ec90a89bcf16d46f34e3f863e1b743984aed848e38fa52bca5714da08245764be78e962f9a70cc14b248654040638e18a0730524a2e814a9af71a246bd435581ea0d52818c57f1c19173625985cc9e9307c47a4502f81e640c2519c0f3205d0df6300837c91630da4458426d83ae09b2207c4f1081d265e06589968dab0d2c519452b8a561b52126c24d0ced260ea58898287fb16cc1fe4d69857635a24d6c08513592096165882482d302240b44f6f81e2571a00ac1c7002917360e385cc9e93007c7a4413781e204da6cbc6852aa12cde7b78d96858b0b1459b503189621362817c1c703cd40ae3409464932f03444cb498fa772263a5e5c5750ae62f2a814c05d085940963a587aea04716e48e6810d037140862c190128f6f031c3db5013871a1f8a805cc6529ee2efa802cde3089e50ca800c1492a02143497d4c439886197455f4f338ae615d461b483b821a20ea5c7c30f171d38fe15b90e68033) (ReplayFast.packedGroup 6 0x943a58b5c804b1d4c0128659034600941c281b18a1a0862012c025036200943a58385040a0ff410c87271736499c511830f06f6155c60643fda2da00963a583710e9625ac1c2802505d608621d9c311171d00961c282050e4e08641fe83b3174a0c3c2ab8c4b06f600924b5c38504321c9c6cf92448db73e9436d83811c751b6e4e48d970dee008436d438592d64bfc7b8874b070a25ac1c14aa3881a14921c2c38512d62a763a98be693930f046cb920f23f63e94497801d03ae065c7ec8e0b0ba611dc7a347bb84120a4a1c2c96b070a1c9c2c189c8870b0e1403a874b12d61c9c9a5875323ba1eec2068aa904164af2516c5fd1341288e3a58727178a499c18885571faa30324e4d24124cd11d634a8474870b27241c28753139219744b587271446082c1c58f9c944725ac8b649d39faa3d0a0d1c72715463f540d149c992d63bd21cec75317364d24606839d160926b633f80d905a6439a4b5d2d9003124d62c185b51c6e3fb44809215082604b4015810b13923b22495c74b0e4e402c9a647b7841a1eda277c5ad18063d8c2f586ed07ae174c49a4375824a0dd223ac65109dd00be01784748c0716cc49544718c0611c2389cddf20b918de21f86368467021c119452b825214aa31cc0f32021027604e87130c7124be07c89ac92331d2c5ba48e5871a2592427c08f04d625b22afc30f06222a021cec20d19ad006697f8019073a14363a5850c87fb4d341d9c40d0c2621c43f7892e873b213c3a5839d00321c9c17583b307fa2394896855f06892396a2886e905f625c48ff8b63140a09cc1e5904287fb0ecc00c82eb109e1d2c1ce83fd068a23942afc77b0e4e082c2af840d26990ff61ce874b07660064175884f25fe009455b8a2d1792306410594b5118a0ff2012c8e51232082ca9d802515852466188855f0aae10347ea8c4a91cb2a745a38bcf0416103495e43b38ea200647d282fb2a3a0bac42787270765213e3a592ff00321a141ce9527109d21be6d985b91cee432a36ec3e9290e0fb236dc1611c1611ea286cf430a1a147635494c48a1b44ac47243b3a87a44fa1cec74b14fe0064393924505f6247495591ff22520e3419e864885d71c044b541fb873a25ca00cc74b076614749c992ff03f60bac03a80190a1a18fc4468751163e21c43f7831f064e1b7408f87310ada14e67ee8dee8a1b4e4c28688710fde430457f83c324664b540c383e9059245fa286c0750db641ea00cd2ff03f60ecc3a582eb0b6a14749c9807510de18fc4468751164e21c43f790c1063e0c9c36e811f0e6215b429c85330a1a108c48c89d317c2006413e92329233246441792d50242288a593c075163f184c306840b0db238dc3988af58ada490451bc57318c921be9c9807513fa41ec36d88710fde048419346db933a3f54593451d8e9607ec97f83b305d616d43808727246e4912175c0750db64e4c1758c19068a0ff443887ef024a0c9a1fec99d1faa30aa175c86f0db64e4c03a87270a3a18fc44682eb10e21fbc18f86dd0e620ff43d7451d80ea2c3c206851d0c2521be36d807510de306451689c18aea457a437c075272621bc49787eb10da0bae30982eb081a2b0a497cb75064d0bae497840d05d63f5430c486f961e27f4206812725791b6e03a8a7f16d22be45ae840d125e147643788470aea103436d88e687674bfc0fd874b0a3a27042de8701246e0eca4e0cb8100ea213e6238fff22b9147697f81fb0e96147403a8c2716462e0456e82071c9e02ce4c68f3b270e02cc718917a8a3b29245c08075188e3ffc8af41fba5fe07ec427851c91cb320432f8adc909f1d2c42786590cba3f54573484f9e2a2e0456e8bb7040e197c9cd8c810fd61aa46f6867f0fa609ac14686d08fbf1f7c32c94428fbf298432f8b1e8f97082c57a451d8a3a4bfc393838d0e962b7453f93931f3914763a587270f961d2c97f872717022edc59191550ada0e343f1851c8f97368c8b347b7811e393a392c43f0afa1f2a2b7c40d0c2507ee97f8f4d03f50946128843083f74bfc3a581fb15ba2b8c5488a7f2726335a0fdd2ff0e9607ec393838d204214746d18f9c8a3b2e045918a49184e04841038e9f270e392a217c8b113b64e321fed41b227d0ece3a88c8086ef082c66b41fb97764bfc39383fd071a07ec2dc83e706ee14a447284f721250dde1f383ed059a1f8c2b685b91b664bfc398888d048a17046f184f70c76240a122c84f108221a43a582eb0fbe0ecc636863f163507ee97f856f25fe3d3439392ff085e0e341fe81310a3a1edc2be872506ee07ec9838f9d1d823f143d3822309d907ee2be81fb04891476393838d25fe1d2c7ff8f6d1b4a04c47cc899d1d3e21c428e87ef146e2e944588b688f6f4bfc0988727071a2eec3988f9b1d7e223451784ed13e221a41068f3522a51ed616b86488c63343c68f8241195515be3a88fef0e962cac5c48ae71902321c3da8cd686ef1d2c1bb8adc83f71f0411b873b03f50ff639385ad071a15bc6d987b707ce0fb416689c107fa4a4c0c79347259e11ac4ae456f8e4e0e3497f81310ade14a459e456f8e4e117c1c684f71ec623940a581311ed23b040a78f1688bf16b42e8857d0bd110be21792ff1336102c22f93fb0ade40148e6940b250915be7a6863122b61d2c1bb856f1b1a24bc4378871108e1fbc9cd8ba51c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c84526836308064f1c96491e90bfe51d449e4403a54e1c120b2ca4d02ca100c343857d09ee208c848440386c605944718131254e2bcc5268f73143508ae2db90e282cb4a9c1bc8363149a2a7457981310e0a1a1c7418f7307da0bfc53b84f726ee20942018f03155217ac2d683e7079606640b284532a9a18820b2c22b06c6054c0b281470b8a47a4569849316f12aa649193fd12111c161bc8705154b1d344d44a9d86c60f9c1e483cb0b6a422a532c421119d295e3a68adc949b29340ae837e949b057495389fa943735bc50d8a238eee000a50dd063011e285e8398c2c86f32ba41bc8b8a93f727ec56d4a0f8bee0042249cb190926290a506c37916b527ee1bc8b7e8997132c43b4493840e124a490ca491702049c623416582ca3a6a477c9010af522e688e8aa6883f1c8445c415d82ba4b6420f88ef06f22482236c67f08d927ce88c89ec93a731240938a4a9393049c560470d961a049c4fd441f82ba4b644e4870d14fa107c3288fd51705107e0ae8e7313920d8c955815d0e1a39cc4e4836313e63a0c96c815d14fa2bdc1048607043239cc1b1867f13a60fb447292d305ee0bfc20f8ceb225205bc64a49d382ba4b6453e8af70412181c10c89d28e1b27240ae8e7325b20d8c1bc88d3158204949558e8315d219fc533820d153627f43c58ae10fca13dc9bb91170be61c34355897f1222140c7b18ad293fb1c846f684891aed27ce46989c893a704c45798ea893930574922837902ba4b64572815d0ead26a61bc8b8693232b9c3a78aa48f9726443e58a64932308241068a7a82bb1c749c0415982b236dc0ae8ee482b305640b78d9a92ef035c61c49658a9645e24a7cbe30e9a2f7a0b2c16f02ca364a49ac5bd025638446f4492f8256108c6f4492b8b0a1cda472c3cb07cd238e2bb87e312692376719872c91ab23545fc48cb862a47ea344c68921ce0d4c13d91110ce909be080826f01bd22e69c4810b28e522263038a5690df2dd43a6825e8ff31a441518384883f16e48a787410dd621ba054c0a9083e05ca3eccc952ad633aa3b0c3c326251cb67b389908e17417c5c8817a8dbb06c436e865d1de91b760d88683013a394496944ef8fce1fe41ee446d86a61b3a053c5bf014e4baa10ed0d1129106c610e872d043a181c23681b1003111b604e872708da0dc61b88e5688db1c9c922821d0d06370c443865912550876899821c848b42141f3421d848a0274380900704390ff6395886087af042c9ee43718d0640fcab18371078e0f5c06588e487af0f1cab1868312fa0d4caa443718b7e48dc3769403074e0bfc0c38683207e558c1a995491375091604e821d0e4e0914169c5bf01561a4481f81b9204640246d984e306e20764169906113520fa21b8d20b2912431a122c21d013a09142b684eb287509161228371048a49e21b8c46d111a18fc83d42d383be0f5c16982db24a1091604e821d0c0e13c41b6927b0ada0ff41b8846d048a2232236c74b0e621c2c2368afc87fb02ac8ff823f23f10dc604e821d06da15b48d88731111a181c122c36d0ada1a2481f927b09e216fc393913511121bb472b8fb50b8236cc393838d0dba0f9c4b282ff09de4abc122421d87fa15b4303801905ba0dc404e85b9138a08740f981f7286650ec26386850ec2381c33d954b201e0fa23b0c6850e5616e4a1d9451138a1bac10e81f31172513433d886f21ed1cae01a93448d5b51344be43fd8c0e0b741b8874b0ea250f4175913687bb43143ec90c286e31c9c796860705bb086400c409d8e960dc416e809d18210e7613b8fa5078211c404280a912ba263c85e892e85bb0b740128ff3004a0b741ee839d013a1c9c9a791dd26921d2c3a98b9b0a062aa42a28c0c87bb13c434186a90da60e041df439d9216028a16ec09d004a1c9c16e874b0739027604e8659004a1c9c1ee83fd0d0616dc17587410262097c1c68cca87fb0bec73243dd804a1a0c2db9525013a197432c86070e9627bc1ee872b13a62e245958c751196313a1eec659004a0ff490f892b171102763b083dd0139138e34885b711c61d0437686e90a190f7646e8727269a15d48b840a38d2216c4239852d0dd61ba42d191e707ba0764356835309c6028a46ec025116e16dc278923723f21bb437486ad0a1a47fc853927a813b02743b0cd95004911b6106894e813b0274236907b0c7e1d44446943d228a1cc2236d279013b02743a5846d13fa2704587446d804a13c42db874b0c7e223423689c913822e92236c20d14360c3c2ab8fd5149902763b0802509e216dc3a591b1013a2dec4608b690e6222344208b7520a902761df86eb121613c47b1846d013a26ea3b0c8dd004a13c42db874b07fa2dd43b089c1161e2e945e78c3f257e05e42059047011a4fd23b0d1b116d22dec2ba85030ec1237601283fd004a13c42db874b141a25dc44688dd13931c2c460873091bb283c50989f3142e0c44106857511b925de3f3863f13e222bc4f9496b9022423235ac47302c21e1c37a809c8a1b09dc8fd8e0b249625f21fec47317990096303802487a709dca6786b51e65068e3d081aa804b009454e81a3004a0d120d1c3850cfe068c6f6890d0d5208644bb82fb23f209cc1e98e09136e008425d91ff0b5a300c2ea90bf26e5068e012909b034600941c2820507fa0c3c2ab874b18550ff63a58ba08347) (ReplayFast.packedGroup 6 0x19d4355811b032226ea08dc0610d5648cc13e8315121a124ca8e80b5043219fca4b92d507864a9c069933306c21c8c08d835303b20fa4365823d225240b480f802100a611042518019016e549c5798ea71d8a39bc7518543183d08f603083c324664b5418a827d09264ccc1b086e7016a19fca8e92a701a608ce10c9527077e04c400c8af3016e39bc74581571b0d046e17f83e8816b54748158061246619c4a8e8407120e4b542cc8233062a525c05a81d9023508ce0658d7b08f5046e030890725aa1664a8e8407062a525c05a80db24f611ea05ac5f70d1219b2030c4290e9202d403a84292a3a034c10c801900c2343c89a4061816a034ca8e8219003210a489a80b500ea48cc13e831500c2124c13d94972a3a0f0c1948d431a3e303c161811b100e42d4962823d0c623c0469a411b80ea0f0c6a1839107b20ca43a583bc816b0184a8e92a7016a1bfc29481138432343c05bc4f30ed102d6214874107860184919827d062a124c08d80b703ea1bc496a948b085209eca4b951d254e1a04333866b0d06044c10c8529181e02d42d185d307d225e4ae4823309e6374205ac2190a52065c219801d016a08cc2798fa91d52360c0ae4233843227b456d8a6714fa1edc55a4113878654cc1f4830502023fc205bd23304fa0c54030849302364b541e1872302260d840a18233266610ac33486fb016e1564a19442b88521d02119d233062a10a471386690e81046e1e1831508561d82030c42924660c54a4b951d0786034c030811b04661cec37f91d1181e0864359801907d225e408084a68467547408d842901a622fc10c91350031046e35a85fd0e4210a4919827b04fa0c54a4b951d25aa0f0c60785f90df61d0408d8ffd0cce143432082330c6e10f409586528bf34a9ca8e80610bf240ac4e3891704320f0c96a8c0f0bfa10a491980d30e0233fc4b8810d2a1a143464a8ceb068655aa4b8c701198a2bcc1f489790379245ea1a83d28bf30f0c96a951d181e1ad42fe8721246609f418a9497254e17e40cb84331ffa007401986fb1e362bcc66c45f98786547460786b5085248cc13d83e9060a04042f585f92815194e06f809903790186919827b2a3a0f0c03090fe89e70f4c329943515ed0186919866b0d6a10a413d951d24660c54a4b92d507861d0437587010dfe0864030933309e61c94a0540618196031c0c583e912f2572408081bd268e04cc9fd806089e7032c0638197006613cc23d482f8dfe08643808af3105d1ad62fe872124660c54a8e92d507864a9ca998f2303261ad423986711b1e168492686fb04320e145798131105f33144e78da507a51ad696a86b5246654cc417842904f654741e183e9060a04042f546b5a5aa064439083150bfa3c8ca998429246609eca4b951d07864a9c2d1924d0df61cec10c813107d225e448b84a7070a2bcc6628cd119a6000c1e98481161110a62d684290e7e1cf4969450d8e42528c21f8e4888530f0c96a951d181e1cf439f8315292e065c7fe801d006628b408986ef22ee4ecc3d685b708f50f4e56d865316410d262fb84290dfe1ad413b91fd02c242a44c7895d2a96483c2868a0707a63ff4516424d8d1e17dc01482770d4e09340a6914a84cb0c3c1118b71273507de32a82e7044609949cd41f5862a451c73a40578cfe09dc17d89711bf23b74981872b00ae07dc18d81f50692382c28691508e3b082c9e187d10fd221ac9d686e111551b3e10a8213006d0e261c4871d071d19b653686870dfe1b3c267866d2562300c79f4a6d8dfe130c48a8e3b1e7d14fe6fd853f1b5129367e5853f1e0d26c637d9027023226c211ec2b7047a4b1250dc1bd03720434a864889911229b45a6820716012836750814f1df527ee7c28db0938b154c0a449a996164e7c5b0464580ea2baa1d6c3ad0e4219124bbc5b9120e2714978437197821d341b88bbc91d716c434188eb172d246690786f702c11e2e09381790f164c948f7478d841a460238fc43f0e3e1e3247ece87054e403247cc485202a0962471c0e717b92266257847f1131233e0a4814b003a5162382c705119e238c11e8ddb0a823672471cdcd0a82366a467cf7d04a6091c779430981b20c22445d47b1cda233c44581671b31233e7368d811b091c1638285411dee38a46d048258e9a2b32184c0c70611208eaa786488e6b545498382a88e0b376c7c8468d9b162bac6c48eeb04c209240a78d9c8c9716e437e9517226a02c2310d3a9025a25bc72f461f89921ada25ec4d50c950dfe8d18d6e86573eec25e8fc282bb097c5ba869509d9034e069955302b90ba6a4589d882cb0cac17488ce81a7059406992a706c64aac96c870484c716e49ee415d82ba0dfc95382628bff26a457245fb941a2ad2249d28928e20e92201c91915e50de610a92fe86571a3c2fd82130c3d0ba637a92cd11f9098e19589fa81a74b64069422f86c61cd473940d381a605961b188f91ce5034e1b1816507da0f9c4728e83079209bc6f180d30ba2175c8a780f901bd034e1b1816511ca0f9c1e48e83149a034c7b988231e9d034e1b1816511ca0f9c1e48a4d254e0fb4137917f06f2378c74185b927660c14ae485df01f23e843469023037225dc9fd859f154a034a0b2c165149a100c2be9335087e35d411784e521f240aa117c263045e10fc37f93f726ae0ba449e440382ca)) (q (ReplayFast.packedGroup 6 0xf6e3ad81630aa23b8c75743d181ae3aba1cbc9af1d5d0e567b08dd90eb6058c83f8eae86e333643a0435f81a606c49d2434993c60484538430b92de0d7a174c6ff24490b4e0148348845752d43f2904d0fee47bc88391f6823b523c27a40a38146302a055c68f04ee283a051c42b01560bec0518b628157047463d943701462ee45c180ab185216dc89a8ae104320d9c10dc38d19fd02ae08e8c7b286e028c5dc8b83061e02ac10d87010b6a0c2a10dc47d1892274c979832526ca1fb40a6c611108e412208ec6ff045602ac5258b8302422c94614808f19121d3464286872a4e04c451140ab970616e459289c3023a3dcc63d814d0fd61f4c0558683239a40fc04680a112da11dc1358aef21ce19ecaa59250829b028c5dc830f043504768c2811d18be31ec0518bb9061e2c941b493df0fca1fc47fb8994823b30a4592918518f650dc29d814d05a6312408e82e90b720c2e91b842a823b028c08e8bb885d31fac3f6886d108e184436f8aa30d62147a169c0a30aee404a0a6c40b1c6e4bca08ed39b15c1028e5c180d300c22f6c188814d1892028c637845f1e6e317a051c0a30b72034c08e806117b643143f2904d029a31244e18b390a0615b459b94330bb21704764858f079205dc21e414d823a053463d80a301a601845ed8b83218a1fac43685bd0e02514491b8d9525a62c9410c9437190a14a457092b31eba0b9c754840b1f2a04ac71b902d0616160c17494d4829b1c0484f80a2823b028c08f8abd189216f438091cd115206dca45814d023a31bc9698e312442016424f845315c20c2c0a990d50d19047605185bd036e05dc4548c5f0a0a04742c7414d823e2af462480a30b7a47340308bdb17060c44069885110ae1fa4400831f07ba0ebc1f48ae1275a082c5928c7b054a51e208ec5c51911028e215806117b6292c0518c2917060c44169814d0fca1fdc3f687a1023a05e4637817701a622d462f8f3711a63122169ca4b02422e0a0a6c14d164a01845ed8b830622034c9d68ae0829b10ac0308bdb17060c440518c291496034c09090c50fca1fb43fb87a1023a05dc0bc8c6f086a31248e088b518bd04761cb82d2814701845ed8a4b014631bc0bc8b83023a31ec069837120ae09ac0a640a3872a270c05188eb0dd214b21cac06117b62e0c188811d18f6292c069943721821f943fb814d04d6122482b839502ee05e41d78c6f0b6211cca81928d0b4e1bc437c85171b7d0536341806117b6034c1ed8c6f07a215240a6847302ee472c37b86ef0cf242cc1d7945f06c10f6e0308bdb01a643043f2904d0d06292c0bc90b307b619ec23185910e8a32221edc0d300c22f6c52590c10fda1e843f5886d023a31ec2f8860d0c22102c0308bdb02f204840d5808d081e14a21b8c20b15c10476525806117b6034c4e186ff0bee2e0c1b883db18be515c20b86a7023a08143678c6f08e205e4463441781a6270c2058427082e31244e984a91c8a31ba1edc41d14961a9c08e820518de43040bc85050fca415c826826b220a164a1b8ca4b15c2034c0308bdb164a2e0ca3787e5209a081c1ed85f70d06270c1b8826b22ea05342318c6f02f21e2c2c98c4909fe14142dd85372426317c8f48a7486e32b84069806117b6081c37f905702f214b463742d38356023c8ff8b2484372b84103831f2736034c1b840ab8b721a0c7b9903f170631ec10d80ab09c606e41698bdb02ee034c570820b2166415c1d7826b07d247fca47801084373dcc63d8d950b7244d4a1b84eb110e42bc6f18ee3026600c4811821b22521f6223bcb8307ce0d8c1f482df0b7206f48fa808d164a36547b98c4918f650dc14a87d10fd22af4193443d97060fa41f385b9036e047c0dc808d06c60b7c21e82fb15c22c941038476887b0fa41f385b9036e047c0dc80f9011a11ac1b182df087a2c940588f7318f6083423bc819064d10f61f485b903720a84152947915c231ec294820b1a1e4b4a215cc850e9a3222214c9771bd9101e51786dd15e50fce16c8ff900210ef63828b4e8777167ca79439187e6120c25293f3012509f62638ed0847f14bc9fd423d8e66162498b84eb215508ce00f91a683eb3eb411f41979246021411f411b8d76136a05cc70d15ed0186919827b062a547406980610cfe02d410c80b90ce2065c11e811b24f6006208dc061032e48cc13d92d5078619fc05c8671062a08f40fa951d016a086435c827d254e0f6405b82330236549c0988af31d5508ce68087410b324ccc7ac83bf08f64ea4506411b87220ca4119811a847b525c7da891110fd08ce16384c11dbe1d1ca3f411b858e0e441948d0d0e8216649998eff039e0eec406880f023612fc25a8fa31f4e123c2b4411b858e0c54350811b0c46542c24992ca832f07d491980b90ce2547403080b5043219fc96a83c3254e034c06580db099a11bc23b843300324ccc0cb801d105e407c11941f58172018418a949725aa0f0c0c389bb099a130c6f1411b858e1a8c35087470c463e8c249862d1f0102e60308315292e4b541e180b9030e046c35589ba8237018405c867f112502e6919827d062a018448684932a3a02d410c867f25aa0f0c953839101a60ca408d86e90dde19bc05c874106c207d4999853b0b16428c29685970262006405b8af31d423aac7538edf10be173a08dc31500c219fca4b92d50786) (ReplayFast.packedGroup 6 0x4ec508405380923ee4004800f1ec203041008fbf01c2067401280fd01ee3ebc72984851e8a1dd43bc87a9107a28247e381f51f6e0f7c0f34049809237640298108818307140e18fb70daa3c12029cf61001e002437b86f3018e345c0ad80d51e0901260398025801e002437b86f3018e345c06a875a801f00947b0800f1f7615342ad8fc102b63c12007c00f1f7203dc729804704023efc242853b13322074414877103f900960078fb904023efc6ec80251f761d6c2a88fc12406012472940258a9a156c0ba400f84023efc00784b11f7611142ad844702ea3762007c00f1f82114c6ec81031ec1003e012800f0ada002437986f90186014c060856707ee25744b7906c8183002437986f9069604542ad9440804b3d847db80251bb2014c060810988a63f02060c0251bb203f47d782b90092394c03e853b001208047df80c70186059c0ad8eaf1e0a156c83f8fbb12de01a41f78250809303dc6ec8f61004b040c23b400f9bb205c47b040099ec200246ec802508ed002600782011f7e038406380f71ca63d840048fb9090a01240ce81a503423abc7a5810d08663ef42c584af12d638d2024c0f71ca608047df80091f72121407e8faf01c23d143bc883d091e137a004c009088e3eea004c0f71ca601f47b080fd1f5e00947e0800f04023efc07080c31a2e01247dc8053001211f42408fbd07f2249ca5b83bb0b163d2c0d081c1018205fc08281090af63c142ae95bc818312c4034879b0f2e1e4441e80c10f4a28a417181e6801308047df84b11ec203dc72980251f82003c063902f106e20d485688290ee226bc75781fd001210c429d854107b907f607b8e531ec226bc75780e1018e024c108819d0342162c062c4331e9501267b080f71ca608047df80e1090a011c8178837106a42b440b877129c2031402480931e0a146c757819d2039009600782011f7e03840128fbb03fa394c12e80fd1f5e3d841a68fb9090a011c7e286c50d4a20dc41a90ad10521dc44cc82110a760a6a1a6c45304bb0234007421181c2031c4d78093137a105a0fec00f01ee0232081c551210d02367b083db1bb1009600782011f7e11142a68fb91f8a023472980f701f2376412e8faf23a61b143b581fd10ba3ef4a8586230cc2199430480750dba1d2c0128f7915ce027c214408d8196003c7e284451f7215341008fbf01c212140818faf01fa37641a6811b1f8e0234a858fbd29ea1ae4807411b896a046a046cfb904023efc242808d001e038468b863304224e547de434d9ec220d43b8845f072d084680d89268207080404682df089a040a007cfc304223eec0078e531ec201f403482011f7e12cc07081c7069a18e440f84271bb203f42478fae869b0d341008fbf0966124c6ec80fd1f5e0ae415a8fb71f5610d441b8835215a20a43388fbd07ea1204a6e84a508ca150c7a5858b1e0a0e840cd4493838e08047df84b301c2032c213883710b6136426e847d090212147de8fb91e7e162c2d5442780e608047df80c7215a05c43ad81631f823abc08580d70a7626641e8c23f1f710d361008fbf096603841a68fbd07ea1204afb434d9f8e109c7d780fd1bb23d8403482011f7e031c249849f112e20dc419834d10b21a7c2e6875b02c614ec1e8449f884e3ebc7b081c701fa37641008fbf0966038406586990d3623e47dc834d106e216c26c85cb08fa162c79f434d818e42b41a68a310a763c140b183d089273d847e3807d04023efc31c86bb1f89109e03e806904023efc15d86bf0c723d82007c2111f7601a47e182011f7e03e47d78f61001e3ef404184271f8e0aec35f8638884f3ef407b8dd904023efc7e18493084e3ee2249c899106a20a44d544279f7a020c7b080f91f5e01a41008fbf084e3eac15a8639091f1b147e2442780b23ef407c80f71bb208047df8427091e0a7481592f0891f376456c90f31ef1109e1008fbf096603843b1876d103620f487a84dd0c461ae485d440f8ce23f1a007c0f91f5e08047df84b3084e3d8407b806904023efc25980e1106e20cc856840f002a375c007875b1e9610c421ec53b2915103e07c840e84233f0c21e82111f7a123c6ec80fd081f3ebc15d82b5081e3f1a247cf6108be058c757447782e23f0222fcf6100e6031c23b421184023efc25980c708be20dc41a876710521dc41088faf01f203f47298f611bb212044d78eaf08ef05c43ad8fc10aa6035a108c2011f7e0ae415a8fb71f560844729848f1f7211dc2238dd8891f38d47a2858b0b1a06741368f4a88ef22444a442119f5608047df8d1701ee37647b08fc51056058c3ad8f791d5e0a74108445f84023efc07084d90902394c07c84271f5d10f61008fbf1f8612cc20e8e5301ee03e47d784271bb2018c7b082011f7e12cc07088331bae05c43ad8f4b13023f0221ac201084e3efa20ec41d1ec110ae41e8427ab5e3f1220ec07d04023efc7e184b3084e107400a442784023efc070883309b212147dc84451f82111c0b88dd8883b080403187951bb1105e7578fbd021b06740d08f4b021a4b5a207c6711f550f7606b8f04840303fc6ec806301f6394c01d807d1ec204047d780c70186345c0b8875b02c60e547e08eaf01ae042c29d85530aa23eec1958fc3038e0f743b1876710363dbc471918708623edc7d58fb907de2594100805d006d0f76070889100ed))) (q (q (ReplayFast.packedGroup 6 0x14c2004d28b07f9000600080091bb2003c782814f21de3aba007cfc5001e00246ec8015002611547df4015801237640008fc102ce21e4757401381e6522c29d81d51302114c1258fbb1f723f0c1958999215a20dcad7889709b23ebc35d847f1f8e0d1c7de400f80123764000800f1d5e059c7e0919d08a63ee47a58eaf020e067c0e0807f21be3f0c22a844d1f7e3f147dd832b01e601a40868e53009a004c0a381db1f6e4b740be8faf1f561d7c93985bf0bd5004e0cf853b1332208485687a9106e1d54519400f801237640008878801301cc0b181710eb63abc7e0810b011a3f0c00780090aa627140a3948b083e036c7a591612a163ee47de84490b1a12e47df4009801e01cc0b88fc1011a3f0c0b18eaf0eb6042c0758fbb002a3d2c00980090262146c29792ef1f7201041f8812d2752015472981a1072219cc2428fbd08fa12ec7df400983b6067406d80cd1e963f0c0e3810b01d608fc7dc8041001205246c88f9f0b064d1c9ed8e5313b208941c8847b1f7900267dc832b1f76042c68b853b0a9615540048e5300aa15ea009c01500e605c47e0808d02c63abc3ad810b028e004c729857927b5004e7a5832b1f763f0c0e380eb034200ec08581470a7601fc0318001047e3ee48c38391103a42b40098fbc802b01cc0b88fc1011a0cac0078fc3038e058c757875b021603ac0318001010e0754466948b028a14ec0128e5300fa00540ce9333032a49c42c583cd1f564fa42e482c1102a3f1c41c9139099e3efc7de848109b100960438e85035e00b41e68e7904ad0056a45853b1f76042c01d80151f7a08fc7dc94dd09064aa200ac07d291614ec0ea810b00c6000411f8fb9230e207485680138ee2207c7a282b3136e3efa007c07302e23f040468fc3038e058c757875b021603ac03180011a2e1be437986f7001e394c03e803b002a0ca41a58315062e3edc11f8fb900863eec195802500263d2c043819b23960754a45945b033a00bc4db853b009221847df907d1bc1004e01d8fc3038e03ac0d0839100263ef2012c0d90566035440f853b215a461a009c1771f6e00ec7e18063002601247d582bf0049012603e827f0ce20a047e38091058e1ec2021c10b1a2e154c0a3948b019a3d2c0d083911f7a0ffca8588610c863de433881ed1f5500560078e5300e605c47e0808d1f86071c0b18eaf0eb6042c0759067119a54044e28f4b0a763eec19581a100270f44004cf4b1f6e00ec03e8fc300c60e448c380091f79003e37b86f300e605c47e0808d1f86071c0b18eaf0eb6042c07580631a2e015400781db03aa3d2c00a9501138a004c2bc812e80270cac7dd853b00fe3edc02a80850002345c0ce81b3002607fc01b83ef086242b440f82b9058e3ebc7e3927505320f9c18340139f763eac0be95c5002642b4218401583aa3d2c03f81db1f6e036402a80851f86071c0858329062a0c5c4b78143025a0fbc0ce8603002a3eac15f8393004a2f442c68fbd07fe3eec195875c804b0e4c03f85c3072601fc0c081cb0f2e171a00acfb704fe0a0414c829d1f5e2b6409b400f80aa021437b86f3011a1d6c0858d17072a03541a58315062e0c2c29d85531f6e3a14096813307de3eec1958f4b0a5601fc2188009a15a571440f8fab058e103a000c0c3018e00243798f610002394c07b8dd9001e06740b183951d5e0154310400f8002394c07c8faf001e3f0c1008fbf0966005421587aa802b0004729802501f23ebc07b800f1f863d841008fbf0012031c51983df1f6e0d2c1ca4001801e3f0c7b082011f7e12cc070807d0182136441a883310721dc43d480431466024c0008045007600547bc8dd9224e3ebc17080968087010c7578f610092031c0ce81a1018903061008fbf090a03047dc404384023efc0078fc31ec212cc0708043034a04347dc80c1219a024a060c04904023efc065847d09023cfc7de4053a1a246fa024c58b00a601247a580c11ca606847b040c1801e00242c5804925de3d2c029819d1ec2067c757810f02690126029819d0012031c08c8195062a012472980f7072901260048053033a371c7db8119018e06541d182bf1f56003c7e181d304023efc25980e100923ebc07e8f611bb2018c20e95c5084e3eea024c00900a6067408c80c7032a0e8c7d580811b8e3edc15f800f1f86074c16f8285018237647b081a500923aba060c2011f7e003c7e184b300121bdc37986f901c2345c039806300765804074909715b23ef424289b11f71014e7b080c11ca608047df800f1f8612cc00480e1018e040c7db80531e0a04347dc875b02b60422086c485219a3d12081c00f1f8608047df80c11ca60024063810314660f7c7d780fd1bb21d6c0b88115028e3f042a984931f75040e0078fc3038e08047df807d096603843d287ab10b220f42e584d90e8e12047e38fbd0ce20afc20e886500d23eea060c2011f7e003c7e184b30012038406380f701f237647d78f6100c6071c01280531f6e0f7c15c8a330f4a21646eb85c9087a3d2a029c11524ed009607b875a801f00940298f610012031c07b8e53001e06840d28f4b1d5e3724024c04f0c15003e0248fb904023efc07b8e5300a600240078f6101823d143b7879102061b546e3940b1e0a386c7a5410381fa3ebc0298009001e3d8437b86f3018e345c7db83eb07be289406a83571e0a) (ReplayFast.packedGroup 6 0x4c491e80ad0e661cdc18b91e9029206fc083836f03ee04841b283a30caa30720fbca1513ee07dc51e43658242000c1d1808f0caa2c5218bc1bf20961a3c389923d0e6e04340988733062e222c0a581ff018e07bc03543178d1e1bbc46782ad224e02241f486af217e52b2133cb3516da2bc43178b6a815b1ccc086873722520c5c0568ff9046e476411c9307003e03241334317a096261c3778df708c21a3c98f95651f1e4daa056d1290e66043439b80ad05af220c9818316815b44a4399810d05ae02b41b2817b00aa1c2a1b2c10d0262222a056d1290e6e1bf40a4814b003a00cc06380db015a110434888e1093a126422c42d7a252043416b805910450b5e8948733021a1cdc16b83231c450cd60a481ff003a553a191c033062f052444542d7a7521012084c109142604944ff4267815a428405742659d163a940ad8e6e836b2cd40908a14821b06d49f2913b021a405c4a18b6d0e6e2ea418783631836099461a8125029a06fc62b414d8416103419187eb0fda21b40a64265836a08f637e8316840718ec0cf41b592860434825871906dd062e105836482db0b5c886410daa2e50540c5901706c61cdc82587330de21bcc381816d2252043458a874d162d04360da81f7021906d65d58c6504ce088c132833102720ebc1dc8bd3074e06bc445416d866a1ccc0b68737036a490c445416d866a36cc82586ef0de61bc43999517282a188c39b816d079a4c1c31d93b31016040449c8203047a16e446e83ba879b41dc32443bba68e388c81493fb1d96186a0b6c21923d205b492b43a39daa39fc0ad8e9c866b473487780ff2875099e08f8125280e30da038c223061e1c542f9820b1156219c43887f10f861fbc19a826702a201c21ccc72b2ae2388a1cbd129214a0ac217fc4fb05fe43a20c5c94303150e5698192568317188c39b839516de062c33f87c08317405c1ca8b6f0e6e2cd4111818b067e0e5c7e78f0b02b63d920c5c39516de2dcc39b8b350446062c5a083b91f920e5e32881bf16d5062e1ca8b6f20961bbc3798737166a088c48983a5074e490c0c583970ca22dac95884c512790e5e7e78f0b02b63ab21cac74d16e50d9e111836700010e464f78add116223144b0436f86de3182038c36700e10dee173806e86df1d3462e4107820e2dca1b4c74f17e90d961038b1086bf1d443a58af520490d662de88a1036e522c3c985832876114444543579b563c2422386291e410d3619b838c86971b0c04340c381863b9a1a4cf5b1b6e05ac74543479dda37040a88e96823b4ebc6f7406b8bee01ac50790bb0239039e72c80f501ce35f2198c30f06610cee2c1872c86570d24091812513b90c5e2de92368617047c7104307837e1d3404343038242277a070d55301c1031612980c482eb525c0ba41f786ce07da11ed40d04790bd64fd92b485c7476439a4165884205920fac0cf1359002e07d800a822b04540fa410f821e390a170c6011cd50b561af8f0e8583034c9b042b980e63b1a128c2db05e9021e4c88ae7010e1d2c572408784a20ae404342518b0a2afc53d82d501a60da45464087959209442dc87e3286650ec39b8363098e29ec16a8abf20ba388437886f3023e04ac5738531010e3ed42ef84f9031e260a043ca7b151a0c3c54c80870772236a128ca7b0efe0b04098892b151a0c3c15c8ac90e2e047c1b488af0fca094456885050dca1fc409d8335132a212c82e871915ce2b7c3a2862b0a8d09463bf82c1023e04c44958a8d06d222bc3f287f1061e0ae45648995075e16149d491cf04a22b9c02e83b912962a6216ac77f254e2a341878f3705722b22160c2c1254e2a32160c9eb0e6629ec564832911621fb44238931157e16d42c290010eb20afea8f888a85731ccc3bf42b38a0e22a42bb8901286640cc2b2419586f6065214dc4151b610a66abd919b023e05dc840424d8e962eda070c0e1049909fea1d92d310620fa212ec1711ad5094691c8585107508fe30d80928457038c92a8e00844b2bcc04e8a2e842f0b5488f421187121ce2100c0610361003e21085b52432160c02d800e83ff53f41f441fd8bea4ad40f6821683eb0cec0a441eda90a186a0f3c2431ae5074e7278e55048235fa0e5c5b50aee17ba0dfcf73037e44520e3ca4d048214fa0e0c179045506fe33692ff0d0e17dc33d82972055067e1e383e8832b523445341818f4e29ac52a820d151105fe6d28add1646081c5c0417d816e33fa0bac97d0749058637683aa82ab0e3c1ac4145811e01bc0d587a10fa904bea80903882232bcc7ef40f3a5b203cc088836906de29f208cd0011c59044696c80f301a62cec547410d8e9a2eb2084c12302422cca083c74d16dd040e0ef86c881ef3a6450d40f386c61ce2074c8510ff60e62070c5f702c2084c10a955508f200da06ac72701a606c41b240c581da492401f87c8818738146dc409794e60824578409381261d440498c05071e025a060c5b70b720e1204bce73012e1f2c10c8f9c812f3ad4049c303037e086405b8e73293902364f98a46810f157c19040859df2372c0ab8f5680d3268478e4049809201a46ff82531f5101a613082551ba501267ed8df104b63e5a021c3ed20a60f9a017cc4d0caa2b02016ced91e5e05547fa402581920b3ca9e40158cbe310a009cbf50ca22fca000c0011ec1003e098812d0222)) (q (ReplayFast.packedGroup 6 0x52a04fc737202e01c429d800700aa04341958363013e16dc47093eb13be24c442487ef064e3dcc0c0409f8e6e405c038853b000e0154086832b02620d8c98891c1107e1fc406189df13c204ec18789951cf60ebc04f40c380e21cdc80b853b000e0154086931110921fbc195813106c622bc1938a83040a04540618003011e295448e80870e9a2a4208ac0710a761cdc0a4833511490436195813113c6416c73d814902964a54083c8a50bd2007406385b7015d015680b8007065601c41b187370dfa15c44f18a8514e222bc18787eb0fca1f4c3f88995075e2b0c3a683b9010e2a5c0df904b15761bcc6cf83bf074a296c4278aaa800f01c429d80070b7250cca1d84f9281a041c9a389d5235e015481193fb08b9015602a864a820f1cdc038853b0b7204bc8e680c3a252222a003c5bd000e047429940078b7a27542de913d000e485c043874d15c5001e061873700e214ec2de812f000e1c4c90b8087020e193452b41079b5a05c477840c380e2001c89e87130b7a1cdc09d815f02b62a24545943b242e13e41ac808721de19346e2409fa48604541d340479e52540476a4007a30a22ec80b80710a760d8c39b800714de011c9ec833f2486540408a83a7280e2a548e08aaa808f22ec0038ab1020e011c0438f290c9a412c38c8ab2808f22ec0838007021a030c0238827013d04365588a6f043229641068efc813f29bc09994cd1555011e45d80072276030c0838a6f00e214ec010810d1556049473d950d2052388a003c007013e011c086c827025614e2023c09f000e030c45d810700421cdc038853b008e44ec82586ef05fe043402d950d00aa0eea086c88b22520bbc7168fa11e3e120c2ed8f24813f001c061873700e214ec45d8047013e08f49fd888b05fe0bba078d19315ad027e00380c30e6e01c429d88bb008e027c9858f74813f04cc04f888a818701c429d88bb227636cc018801d006625d44cd8e23013f0bfc80f404782924404086400780e214ec39b80070b7204ba003c139020e067480b807106c61cdc1ec8eef035e0ebc1f18f1101e206d40038efd03ee44a44458dab27e206cc14f8f0d0f8e083c01dc80909de1fca003c3d90e6e405c08383e31dde3c4407880070502067483590a51e1236ac9f882b7054e030a003c2811e220674064809f1c5a07dc77e88f71e120adc7af82ed000e011c01d87dd1e3e42d411383571e5107de7168f11040a43ac88782a8836b041c80b81af07c63c440ce873707b20864a1d8efd036a03ec71690e521d60ad478495151e1906d60d78107202e086477e8eef07c63c4407883d90b7250cc83c81df126e1f1478641af87d250ec08081f7020e0fa404381b50c7636cca1d800d1e5622ec9d9940d0202086477e888b27e206bc531869514d106be49c8dd51e1a06bc1438e2c836b0fa417c81b503ef44a487791cc836b041c1f482f9036a0a047778f19038a06741ec8dab01d64fc41528e2d012243b43ba41b58072407c6d5803f00763bf41508e2c8273041c39b80710a7622eca8b821903023bf40a4810d803a3862083cdb300e214ec39b81070432043406480c7019626942dc94330206466a086d017020e1cac9818219040a1cdc038813b14d604e46d983630dfa429444591e100b6495c0f985bd2372448c4ec82a302ee0fa41d790b3150241e44ad410780e21cdc0869517020d04362dc9079287650cc038853b0e6e032408080fb07d2040c0dc4107827604e40c092a11eb643bc0a780ac818724cc71640ad843239ec752813b030101c691e8071128602b45628307159902b64a18071202e2ab40618ab9081a29cc0928737150e0d8c0568ac922762b1c45787eb10da1e346cf8a5c818749040388087015b01c44a18824812f0e445714071a2761cdc086873303ee01c405682d7043201448938875246901c60fb923d015a1ccc086901706c61cdc0ff8071023e025c51d8b6d1752306c62b88af04161fb43d080c30cb6317448e82ff162643bc04794d50359030e80b83630e6e1ccc04b8ba916da01c408f810d115e1fac43681f718ae082c9d480ad03fe184c2058eb716ed025e038811f03ee1ccc80b83630e6e025c0618783174d030e04b901700e2047c1b187150446030c81683e9075e0cc2061c223202e1cdc0868071046608dc39980ad03ee07fc06181b51bba056c6ce40978e66405c056873706c607dc08681ff00e208cc11b8b350446025c48e8106836b3ec415c409796d6025c13392991efd01c639b9017021a1ccc05681f703fe01c451d8b6d18ae0484105826480e31cdc80b8363021a1ccc056923d03ee07fc445807300e22cd45018b5716d6099c111891d05c62dbc0da8b5f0246149c15f8e8c836b405c399810d00e2280c0568737166a088c1b181f703fe222c039826705c6228c48e8b6f16d6194491081b504d20b7c154826d07d106d639b8b350f7a21cc23a8b72831719443df40718e6e405c1b1810d0e6602b40fb81ff111601cc0c581b50242088c51c93050ca227dc038891d1479062e132818b04160b8c5d382231d1a3ac415fc15b1ce107fe19f92432a0205244678031003a00cc11b894b1ada287c5018a15147628e4520822304160ee47bd41f78e661cdc82586ef03ee4c7ca4082bf029618ec0ff42bfa0961bbc0fb861b0e7e043430e871302620afa0fbc10d0e26) (q (ReplayFast.packedGroup 6 0x5240ae874f00f601fc041807d12b204740a5415d8d0a04b403d874f267e25420a5c07b05d6254a0a4c74f12ad04e6096848726d904d603d9308825b01ec096411580f60454096c9630e9e275a095c491245104768f7840d10a504663a7890480f7043403d4115890e4fc2086c589000d042603e80810f7501ee48f8487021223fc086807b117a01fc041807d0e82300c2da89a3109a2612086c07d01021c0437f891f130a26cc08687d512d9042603d88bd00fa02041758685130a04343ff8115128e09dc0848c0302c232c448f8193026a049c6634109917a01fc041807d134647bc42b87a30211045698c891e821b01ec45e807f00fa1e84084d201123d01ee084811928a21ba448f8115075e16e403d92ab05f60d8c502811d128e043414c811f03ea2bbc06f411d8d0a09dc35641098212272a08cc8ed11fe46144d981150b720204104811907da0d8c08e89cb0e3a247a08ec07f010248dc48f821919f6415c67383a1128d04668c289b311fe082403e808105be0a3c3e8886b1e6a21547ea808100fa23fc10482df051e1f343fb904d0fa221ac08a82cd075e16e403d807f0106272c31d83050cb609bc07c860d1bc606e436f86e10b820e6c2ca8947031e268a08ac91f022a251c08c94510dda47ea08cc115128e0f9c1b183e905be01ec03f808300fa020447f88ed040e0a2c0e887cd0dc60c3482683a7074a4ffc0c382c9134609bca148594822b020403f83e706c6415c476820b230a26ca086d211263104263a689d6820f22dc05d40f180ea034c3988e3f0db22322067ccd319921afc66d40c3879226fa05dc0890116033c0688e3c815b43741584035806a1a143028275013d025e04b812c8013240400483190d0a22a48dc812c813f19dc5be867a801322a43918e2b013e17dc34285070e02002482288ee813f04a471b809782821c8c2be94eb0886072c0984073884a10544b786ff087e17d4170851080e328bc4f88209065501266658740805b07c46fe4007812e1cfc05d92270e6e01c429d90170092233c89480730b6a16e409885ad281a48f40038363005a17042f1940b05de407c01091af29e60424098809f0416030c76280ad0391030e5008b551e822cc204fc131145e3b145ce8a2b1e823052016c0970e7e02ec913873700e214ec80b8049119e01cc2da85b90262503400383630186036411c85ed09ee112c30f809f021203c451784ed02ba194401640f1a6a2090c758853d1499030e82586ef012e1cfc02485ad247a17b427b84e509f2407c00d8021120612ec5b340bb8092025c2d680710a76429406380cb09f21852024c097281a01c429d80bb0186025c2da85b90e7e503400390170e6e17b427b84e500920f8c3da4049826201c429d873700920c8c220404987d2403c39b9307026248f400380710a760124083922708ba0574078899b029103c672081c70a8614f473d40c380e214ec91e8097018603c41f485ad0a76463439f940d0bda13dc27281ef201e17b42728e90820f04c47e684ed1b263f4475940f1a02e025c2da85b9026201c429d833f1115030ea0680bb8bc642aa04bd40d247a01c429d811501e2025c1cc85e900e214ec2f78115012e08648b482a307d2077c87e940d0e6e476437e923d11fa03c4003821f239d025e0788115021a025c2f784f900e214ec39b90170186503491e80070dfa412c71186f1020e14cc211816d077a02ec1f1827f04ad02ee70f80bb03a604646b8824f1c8d046612d81e6820f1cdc038853b018648f4814888a81e3045404b85e90b8217bc27c8737202e01c429d80c3281a001c1b186fd00e644a44ea90a51c42473491681090f4e03c408389da822b17bc27c81152a3e429430e411580e214ec086940d0dfa388c98a92fe80930edc9838048821b17bc27c8021203e1cdc038853b0186043420993471115043601085ef09f2407c22e80978bde01c429d87370186025c2258443006600842008f871115025ea0680710a76025c93284408213390408484ed145e088c0c541079e8254d2078c20b13b61e9c7a089a881874a542f440ad8276042204fc86f1cf9025e268888480ab04c4023d1291435001e02a8d9500aa001c53f874d11a6021a003c737202e01c402a8047227a1c4c003853b06c6027c04b90010b6a0bac10c842f22121f9405689e713d22e644f240ad8fda1e843f2813b0242030c078808f156602b455840f194c202b453140c3800606b44ea825c815b17cc3fe93a314be38945574097813e015400391cf081644f438988d3010e1d3404b409f80aa405c89e8713000e0d8c39b8a8b06062a2417588d303021e24043404780aa0bac04f8055000e01c429d8737008e030c0788a6b02421c4c05640f18e6e01c429d800700aa027c02380c3027639ec777888b034a44a408c40c3a7b20524452853522d62632023c055000e01c439b80c3046621ec29d950102763bf4389913d008e03c453c40478a76540409d8233227a08dc78493a9023e011c31486271e42579c79540c38e6e405c03880550a76001c9d48713023e0d8c5358a551512060419387eb10da44f4545878d0f12102c0438e2305fe43ba04fc0710e6e001c4ef813b0a76027ca8080550e26220c77e82eb13b5027e7108055800e0cac09880710a761cdc02a810d013e29ac4ee813b1e8239ec2e08149020e) (ReplayFast.packedGroup 6 0x26ecace80a1032d07960988b751d5106ce0df80d306da0b72078c35f01a601d40d9874b0e621c245b980f104162b320e9c20d01e106ce0df874b0366316a0e4c75300ea034c3a5872700c2499c0e487010b6a47c40e981e383662fea0e9cb05037e302403a80d3115238dc0e8c11f08164afc5a941c980ea034c03081c921a61cc20e4c75300c21d2c3939267037e302439481c7a6924da407841b5824a37920d9c7090ae61cc203dc07b0c71052603d8d68822f01ec3c240ef80f61df203cc1491a7d01a648a841500d2008c212896f0e421bfc2fa807905c24bfc7c2924d0c2e3e3408b933902a501e639092ff1f0a10540348023084a25bc92680730bea1bfc222807903c63972034c1b300f601a406985f50dfe1c843118329087610fc31e8001113e019c340955325fe43ecab281ed05ea1b3c4d090891fce37d40fe902b1fae03bc2cd85a1057a3a547f5911b1ea101a62fa87210c864bdc1be8231087617d432193350dfe1a04aa9871b03da01a419c856880f3045c99c807883674bfc06985f5294600146fa823105c21bfc39086812aa624540f6829b00d224f408b93391e2e054476041af8fb6079428941ab8ab6154c2f441a99dea22e20d2c40d041603cc0a686e10dc6184499d8aa2832706c4740418b840e0dea0c3c74d02b905ee0708ad282e72de46298bd5238230f20b6c585000d05760ae8c7702da05ec003905d07121b1a0b6c15d18ee05ec0038c01187e05b40b98c6c82f72dec0b08bb102ba31dc2c0858727da31520b0c15d282e31da0aecb7b05a205ec58d8161148a0574636809d041a01d43a88c7502420c9c3f5886d133a3f54638416182c205ec58d82d1032618fc3a8888d18ea506c13888d30f5d05ee0bd8187031631b40c9c65d15a9062e1748ad50cbe195c63a83ad18e1061e0bd8075013a05820bdc16105e20b44393934f036205ec44682710aea15cc61f800918a905ee3f390c100c22f5a0b9c1bf281105b60b6940902f605cc2068c230b120db20bdc16d15aa1944a074173a81205b43998c550a0205ec28f884510da05cc9568c7082f705b4399857118a905ce38c8f2682db0f649a7416198da05760df91208297052c14382891a41052e67d828519f905263588cca82374f7409840a7a2ca495a027caf300ea089200ad54d0d0a44a41f682f9203e013c17781490296043495582af014e115408d815d138e0484092801502f637bc00c808c82bb3da40b38fe8802b0054885411b9d823a4c74f8ebf048608a40009515069e0f9a053d12907da0be480f804f003e0bbc0a4814b021a4aac14080a71d823a4c74f8eb900063af429482430c1246fc07284850c46000420887791d7620f4a5f811b1d85029e89483ed05f2407c027801b05de0524179814b021a057420d80a70946101c1f383cb08de57220aec10d003205747ce8fb316b6082c612415d821a4aac00c89c702420494885815d089a37bc046415d8b06115a0a5c10d255644a40a583ed05f2449c0a482ef203e013c4e3815d08aa0584090812502da00644f68def158105b68fa817b0655058674f8eb90c122b6c275801882bb057474f8eb900063af4304848502e62ac20aec121024a057400c89ed09c22b020aec6910836029c195414b8296188c1408f6902ba0be41f6415da252398c177901f1fc2013c76081671cd23fa43b98455089a42b47f382591fc5052e894828107b2052c7b48e6307da0be480f801d009e3b040b3814f102639a47f48f170eea115486f87a91fce28cc7f5414b821a4aac29483ed02930be489382ef235502ae8b182db0156416209ac2d5151d04b64e48a7c824731146358b7f1e722ed208ec3c7030e067c0db81b929ca49d41d4403baa5a470c6268125189a50cc2b6803b07ce0d8c0918bdf023a431459c8bbd0fca31cc3fb812d1526322a091cc4d0076048c63194330ada04d46399055108605244288bbd25aa41a40bb904082930f9c1b18f38826b063c096403b9bc636cc01d8bdf078e0f14481403ba3860ebc0918c630b7204745de80f3007504b68cb8262824750cc2b685b91c5e313407991c302460ebc0968bdf167242049ae8c72825b50cc8e1812d177a38bc62680f30ada23ec79c8c72825b048c8e1811d07862f7a091ce2f189a50cc2b6812317be23ec639905510921fbc03091c301e622bc5de412387ce470c1c6811da86615f406990c50fda211ca968c631276313208cc67f1e6a028c6f686a904d60a343694115871a0d9a070c65126b501f65ad8a0b011e2bda03dc07b0ea601f2040c0e1087101fe105808680fb047403e807b00fe020408c80d30e96249447981bf022a082c82b8201129904660df807b023201f208ec07b0e961d444e84115822a01ea08cc1b1022b1d2c4dc41098e4e06fc8e1408384ee0b4c035407d80f61d2c4b3407b80f6046409a895f025a046403d807d12a61614468811d11ea06fc89d895910aa04243eb8f3480fb046403d811500fe01f409181ab0f3a1e7c421812d010641348f78957126240c44aa4119823a04640a4874f11e5052603e808105ca052c0a482908297079408a4149822a1f543d0807f00fa06a209cc207010d045603d8115115a1d3c461411d8272045403d807f010601f408e89a71186259c175898b0a060794633411d80f604740df874f2612257a08ec13900f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc94589890431004602486e700f2004439e86e90356191a03cc04901ca01e400886e70dda0d741f1949882fb1bfc0be8c911926325485c802682fb1bfc0aa8cdd19d6054485c8cc282ab1bfc380816302ae32fc1ca8cde81ab0354670414399ca02f639e873b02ae053c655902d06e1012607280490686004437587248093004407280790e7a1bfc37486fd0e021cec6a0802300ea05041c082f9138e442c21f93c9024a0124098934711ca08ec00680bd00aa0f3a0a0c6ff0dfa08640be4101991e055c66140e581ca004437481011f164f12080c07905f20bccaa0810101b6158a080c07905f20bccaa086fd071a326c1f38cef2352055c67040ef8e7a1bfc37e87010e7604c408040e580f2039437f86fd043203bc05b821a81df1bfc0c940e58dfa0e3437f838104321bf40fe407980f203941c0873b209e022439e86e9291e15f476440e581121bf41c58e730dfe086467f88890302509c0bf83b51a6d01e603c80899db60c2203fc04f198501ee37f86fd0e0233940278cbe80f31b9c37686fd00f20b34165815480f3034c03c838127324de4a4895c90e7a1bf41c7820f1cb501e600886ff0dfa024c9978b4325ea0a0406986230a761bf4380843f071e396c65a8cef1a7a34ec2588de102ae10dc69c8ce1103a05043b893fb1cd24a3a033c6e90e76523a022c73d2769004603c86ff0dfa14a40a180f31a8233dc1f18d43038a1bf403f80a300f21ba439d811305020bcc03d80db201e00443d68d67251225e40448d1f197a343c033862d008a03946a883ff01de1a5c34e8c8a81df0b1c06d853b212e045c23e886308f6162c2ee85cf1ac901ee0a1807f02260bcc14080f31a8233dc1f18d43038a01e403d873d0dd21bb439d8989095a00448fd850f251225e40448d1f197a399c687806705860114072819901de33a43b881a10121044e37f86fd0225050e07980790dfe1bf4294953081ab53bc64d407f80f201fc93440898dfe0a5c10c407f8dfe01e474086e900f21ceca4780110a76193c03f8d670c3e1adc26984cf1ab612b46a88d5907ea022440e882908ce12044bc8cbc811353746a8407f8e0201e429d86fd269a022439d86e90d2619d432787070e7a1bfc380807f08fa239c20686b11a8e0dc41fc902880ff01fc44680a10dba0d1203fc64f0e761ba4a47801101aa0a5c68787510dfa01fc8e140d590d2193c04486fd01aa470c31f909c81ab1bfc34a817f1289022637e80d301aa06c434a837280f71ba439d8089011619ea03cc6e92ac601ec374873b028601e40f1948f2b91078e06e899703fe15aa05dc9b70ce901e6380807b01fa21e41c0873d0dfe1bf439d821900f21154229912921ae4fd418081e3016e06f4687804f198901e60a1807b01fa02ec29d86e70dda1bf4375897b089615844cb891b122208bc0aa838b00f1084605b8cc4828701ec39e86ff0dfa1c0439d8143219244a407980491436013c6a041438702050c84180bb0dce1bb437e83e306c20e320a1c6fd02860e3461d4101844a012203dc07b020107fe44084d3159d040637e8e7307021cf472d838f03fe0404107ccef02ae05c46708d3f0aa217aa0ffc6e90e76523c180407b8dfa03cc37f838104320bdc05d86b90e7a1b9c376870103fe083c05180b7192a33e467f806307c633ac1b08d0102c605c40a182c3198a342c09885510aa650846868d0500f618a42738d5a841f0e040ff86ff043201d468783810dfe03da0ffc6fd01e61bfc10c838d03fb33fc0fbc0f7016d02eeaff928705961c0411c823501a6007c01881330176326c1a18c91004e324a05dc1f700ea02ea0fbc0d307021bfc37e80b719fe33140b181510686337205dc0d31a820d0c575408384e6523c8a04029817600a404141f58176020a0f3c31b1c2507968e08bd883c70b5416e41d3a60600620e8d55f25161fe482241c798c20da408680a30e9631820cbcbed153e06fc5f4819704162d220cbc1b517de071c5c980a1111a21a40df8be9032e532c5f541c7836a2fbc07981bf17d2065c5f58377169106d61089382832f065c5f88bee832f17f4354913b265a112479e416981e6414207bc74b02fd01a607880a1111a1f9c069806925fe0814193811f243101a603485f525fe4cd4078872101ee0c54926906523d2146437f902b02d237ca07bc0d3014222343f3820521822f2c06980a1111a1f9c102884100ea47a418f92570dc64e7410290c1064e2cfc50e85b901ee06dca458aea80d303c406980a1111a1f9c2fa92ff040a430442094d12a32102c1af8069232a250481b893e80d31c8434782f50bea0a6c97f821306f2534403486ff13421abc19c8ed3293e1912078c1bf24f101ce0398db08143028403a80d301e21d4c3a581e281e303c405087530e96065c86981bf181201d40698009115238dc0e88b04832f1d4c3a580a101e206fc6048727038d03c660880a181421d4403a80d30e9603c403a80d30e961d44050819720f649e40f2873103a606d47408de7189d07963a88575189e379c8c482dc839322a40d9c901012e38da0cbc0a10ea201d4069872724f2065c004934d024a15d46f28730832f50fc1af873081e350fc51b87308143028445b835b09fa13a406191fe814306fc07881c900ea034c3a581b30aee0b740bf8219121613c40f28de30ba2175c2ec8ecd229e) (ReplayFast.packedGroup 6 0x3534044888f0c46038a00ac443001a00540248067009603ac6764067802e022422186ff0e0213ac4cd8049002a01e401f806702e233c203cc4430e0234147c180678dfe1bf4033888e8097005c044800d0dfe1bf46958cfd04b600fc03391da8093005400b800d009211f424684971a0e34b40258cb680930054024849502e233ca024c6ff0e02266c00a80170112003437e873b05620124ab6838500fe33f46598cc91dd201f403c80b880ff005c1c2873b001a0ac437f86fd00fe02dc657407f8112098400b83850dfa37aa027c6ff0dce1bf438080c5051202e465690f1198d0126024800d033a009c6838d2d196e09548b990d1225d009e39e86ff0e020fe481481bc802b005c0448443017a009c39e86ff0e02005465183f9092a123481481bd009d009e37486e705b2190401340158112003464c8017192a09540058443014e008c39e801501f6261c8a180df033a0a0464985e9026e077c64e4015802a110c6508017192a003464c80890dfe1bf4646804f033a44bc3b990ad00ce3b82027cc95001a326464682890e760ac437f870113361bf4ab683850172323a00ac44319420fd425b8017192a003464c847d092e323404a876f1022119a005c0890046005c00686ff0dd21b9c37686fd0e021cec3758449089e009405e85e501ae132416c80e30c46002c15882ab01f607e406f867104ee3a3c20480e509d650ac06a83e9009e066c00a838504ae06bc03f40158e7a00540db404f8e7600341588023009e07840528185006d0356079800d0e76005c05e808900460ac407d913901de0cf406a40ef801a1cec00b82ab2a2a02f203dcc950c12327a027c6ff0dfa1c0412b804f020201ea005c449017a002c24480d705b202240118017001a1ba437e873b1206067c11f40e5801a32a46a78d33111e355a005c449017a035c16c84c90112008c00b873d0e76462c07780e501f6002c09580df004211ac0c490f681df1bf484e40e5801a052c6598caf050632c2071c0270111035e2248089019b1bfc37486e70dfa190429440bd81121bfc37486e70dfa064a056c00d15b2000467f94ed1a4d02a612994d2814f1ba439d84c3099219d2044c0890e7a1cec6558cf702c605bc0ab83711a82436c6724089801a1b9c0448d4107ca08ba044c00d0dfa4382025c253043a0252024c00d01da038c6594025804a327c0258c94802f012400b4041801a093c1248c98804f1bfc37e8528802f009c00b8041001a1bfc37486e70dfa14a4323909521c1019e31185288083019c00b80270e0211246538d450082335492b810b19c6055c67a404180821bfc37e87010a52013c311843f011205446714089801a34c439e8091025e3474194802a80cf02240338c8f02ce324a044c6ff0e020e540b8816b1985005e006873d0dfe1c0439d801729b232ac69a804101da02241b890b91a3e091c15b96110ed61f84053828122622bb2044c017089235840b58caa802f009c006873d0e7632ac69a8d471aa201041f8808906e2054467280911a3e005c3b296108123003437f873b03e20d0ca8a808d9dba086200bc00d1a6a03b46a8873d0dfe1ba437386fd0e02191c68f8247058a359c0468d2522b2005c1948105119a4f74112408d89921e62044c00d1a6a03b437f87012172029c0988d1f24ae0a040ce9611020a1d9400b87711a4a024414e8cbc80cf1bfc38083948093017c00686ff0e021cec10c872b23aa10b424b80ac804f03cc64d80271a8100ae12382b72b865842013c00d1a4e09841a54025808200fc681401b8dfe004668780f70225003600680cd0056006c0088701121e40d40a381331986323c0ab8cbe802b1cf4380948b07ad00360068701002a1bf439e873b011200941c6807519ee009c0988371028607743a885eb09ee097a013c6fd071a01d467b873d0e02009c9ee81d50285009e37e838d00ea33dc09f8142804b1c04079873d0dfe35041f3807503be075c0778de327ba13ac0e94015801a1bf4079873d0dfe1c0400a83810432050405b8025192a449402a8a1b15e63312012cceb0dfa0e3439e870102c6055466281d5027e046a00ac00d00ce022402480f3004a009c00a83e703b60352013c6ff0dfa1c0488589c7024a14a404480110e7a1bb41c683e3011a52640138055026205f408e8181218a1fb442380a919ba324c12d815f017902a637e8125030243143f688470dfe02a4648825b02e202f656d8acb0c12148a054c6fd024a1c04375815b16720f840b940278dfe1bf4380910b138e049439e8cc3197e056c0138cd5224a407c1778455143604440548ccf19a6121405d408d8dfa0e3437f87012216271c092873d0dce1bac1a181d503ba04fc73a93dd0b4a440c098808d198205e40b940678dfa03cc39e87010e7633dc6a080bd071a33940ea813f27ba04c45798370801b012439e806701be039400685ea80931bf400886ff018e032c07e81a105f201240e280b719d632540aa816301ae33120e2c6ff01ee1bf40798d0f19fe06ae03a838c834303f406380f300221bf41c78cef1cb6058c06a80d7251d064e323852883031bfc37e8bd9168a082c54d408d8dfe1bf404640258dfe1ba437386fd0c764ecc1828113004a14a205dc6ff0dfa2012006c0db01960374374873b001a02ea072c6e90e7654e203cc20d2955004607980108093)) (q (ReplayFast.packedGroup 6 0x226c46780050376033c1a18cff056201c200ac001001a1cec36880170002003400a8d631a62358435e801b002e00546b0800100161bfc37486e70dfa0014798401580161bfc374873b08a6007ca8d80150431007e005845308aa0004011801f1acd008e000800b089a033200fc00b001a34d46ad86bf20ea343c6a38d5b001a34d439e873b09560ac465e848505122c1a00bc001001a1cec36880170dfa358437f85290002358c0068d311ac21af400586e90dce190c002801b9a1609540434017802e000400686ff0dfa1cec00d86d1272e17942948001001a359c6728d351ab6354467b806503860aec1aa80f5096220f408b401b889a002a00bc00b002e115400580170dce1bac67185651abe112c6b080011ac635349cb85430c4a071a00bc73d0bd5000600586ff0e760004028821923aa00560f982ac8003005408f80010dfa1c04579800b2252473200ac00b0e7a1c0402a873b001a005415880010dfe1bf410840018e0200043a5801b16e90006000873d0e76006c00b83710dfa06aa00dc70100161cf40234015a252002a000c0f31a820034693801b1a7a03d400a800b0dfe1bf4362801f089a114c69d8d3909620d4426e8001106e00148568cff04b21824311804918fd007e46b801b802a002c37f86e90dce1bf42258d410326002c6a0802308a234e422a8d3f001a349c00282d919fe240c12a8609008a1bfc37e87011eed005627b80148017002c0068f1309ee002a00bc701026100560068f1280231d2c490400b8022002c00680e30c46005400b801b1932348468a953f0f72423c3b1800d0dfe1c048b9807719fa00e401e93030266332200dc017002a038c31180110016003437f873b0036086498182811dba007c0f480252a7e00ac68d82b723ca42d484787dd0ec60bb41ec802680570034a9f873b0dfe086476e81e9003e0a0498180870c461cf438086c500560f640168077007a04cc1b8402d8ec61dac84787e123ca0bb415a8d1280571bf439d800d0dfe086476e81e9003e4c0c3118e73004e1d8c84791e5071e0002013c70100ee00f4099928e804b005c043800b0049005e00880270056005a013c00d002200b200ac011001a0054013802d9a2a010469a4027802a0044013802b84c2091c68f4027802a004400bcc97008232aa00ac01521b2002c0f991d500be016c01c86ff04320a040718011001a021c00b80e7004a188c37f86fd0e02009c68d8cb919a60adc03b802b04561dac194819d025a1f8404e82ed0e9e2482013c6c51a8e060c3b28771237e32f200bc00d1a5e32646598d2900a6060a00ac0e30c460044005800d0dfe1ba437387010e76005c00d8d2f193233f468a803f03d6191c00a8d3505020ac4415813d08761d8c304908f1a52089c02c80bf085a11f47aa401b8022005c043800b0036009665286c51955006e0088017010e002c00d8d1b0d8a347a00dc0e30022005c043801b007e188ca76908f0ec6584200dc00b1a121b146874017802e006c64a824719f1006e129806c802f003464c8cfd0482345200ac0e30c460044005800d0dd21b9c32186470c92021c00d80150d8a329468d8d092a7e0734a7640158dfa1bfc0438093001a1cf439d8cfd016e0b5416e86590ce2128401384451a61004600686ff0dfa1cec0088529251232ac69a80151a1e0aac129877b016d005600686ff0e7607c40464011802a005c01286ff0432004200bc017002a002c37f863d1956356c6b380630d7e021c07982531a82343c027802d212a02446a38cbd1a86012c6724025802a32ac00a80251aa1012e24281cf0291009600b80150c46002c006873b1ab6116c02782b11a1e125401f80a91ab2444c87a4017802a003469a40158016003439e86ff0e76005c697802503e2013c01682191a5212ac65980151db90096012800d002e326467e825b010d0096006801700161b0469740178c46002c00b80250d7a1b146ae863d1a96116c025804f80be55da025c261001a54fc37f86fd0e76342401f91db1aa6125465c82b105121f7c05b4025802e0984043401780163294362800d0e7a1bfc39d808704aa32540f89577005a086402f84ab191a3b7464f8015aa2a121403a80ba8017003400b80890016005422e80251932329c64a807b04aa009a012c00b0112005422e8017001a00946988cfd1a52096c30480278dfe1bf4380852915b62aec21f8f6a804b022400a8017004a1bfc37e870101da098403b8763211e009c02585290c4613ac0278adb22162ad42068d0329da3462027c6fd0e5e01d400c838b0159012e0138017002a0094076808904c201dc3b5885d0016117437f870101c6188ca74843f010e1af46888d490c1230cc33140498dd21cec03a83f31c05009e00b8015004a03b4044826100ee1dac42e87e10ec6423c0058d0b1a8a18240138d550092012c02786bd1ac619c40628d22809f1bfc37e8c7f044201d47fc8d228097188ca7486610d7a358a024c0170016342c04486ff0dfa3474294862329d9009e00b800b1a16022400a8d450c12098422e80230dd21cec2318afb197603ec01380d910ed009e011873d0bd2003437e827d1b5d00560058089002e110c00a8ca7004e01246aa4027801a34c468586ff0e021cec1fc8495091a009c81482b119760e14027404980160054653800d1a62005c685803f0886) (q (ReplayFast.packedGroup 6 0x2460068a52811b00345654081801a2bda03dc00d14f901d60068aa680e7003451f4071801a2862034c00d1581015e0068a3480571424005401b80b2499a00cc5b700cd00460df9244801b1d44008800d00321d2c0328c8080234614006c011037e0044aa98071001a1a1400d80f30e4e05940fa87510e964d345f08a5100da07040054011802201c40068685003603cc00c874b14923d0ca938c47207a457a008c0191ee201d4006801901e6004403881d100d2015c5c680730fca1fc400d8bb300561d2c63e8e3902d1004600c800d05d6004203ac00d00e203cc00c80a1001222343f38075070a0814517832680eb008c0064071803203c49ba400d803201c4006937480e31d44084800d8056003410c807100ea081c07980190e4e04c451783271d3e1fbc1c68895014101d6038800d003600ac0798019163a27e45858657138101c600682191b2a0e12006d2ff001e06fc97f800d005601c4103875101e61e3c03a87ef0fd2225405083b300f61d2c9bf8a51189e3f4c617407b8bee1d4400d872711d6002c3a5934d17c20dac0744075a1822884193400d837e304403a800d0cda40aa03ac01b016a1fd401587510e4e1d2c5df8115190d010606e804080e70064126401b9faa006c034c0191d01006eaa98681003601cc034401b80ea1c9c933801b0bfa1a0414d9335256a1c9c036809f052e2d8a00dc5fd0d024ad499a829b1b6201ec036801a80f71a040f6955312ba0204844806d013d01d634085fd278e37b40f68195211101c60df907a8057006484c81bf0ef50066038801901a600aa00cc01905d601c200cc071003200ae016809c803300ac050888d10d201d403d8071003215bc102802d0709006600c807b068900ae30c801980321c9c8ee807501422234434802b040a00642b7875300f62f9a015c07100f600ac1c2401980f60064050888d0fce0814046874b0402514a046c20500e201ec03a80a1111a52e420687e710d2080428e899d178e43045ac407b804601c63a580710362028444687e701a6181c03d820115fe05fc8608af880f701c40d8807501a60284446863f00f61f3c4348607043205fc16e80c1133a184c2788b8508164fd45978dec80f701ec83d40898b46002a03dc071036201d406980a1111a18fc93c4079a5de002a038c0710b72016460840718e961d4c58283830e4e027403a80a1111a18fc9a4403580f62dfc01a8bd91906291c0388c45024e022400581790a0603cc03c874517fd022664183fb0112179c62c408981e62dfc0388c45006a0792038c08900e2002a044cb7f01e600d45ec8a47024243143f687a10fca413485b8c07190605e484081a70e8a410462c407f8afa1f8a01ac071006a2dfc03d8a47216e301c5908c4118fe016c6128061176a22c43f587d300fe0b7c1e9806e80ff2dfc03d8a4702422c8485b8c07188231fc02d8c25011e01fc0308bb511621fb43d081ad0fca1fc41878c830e2203cc4da83e9033e0ebc1e2833302b6048c7178929039501fe85b8c07190631640308bb50e9a01c463f907100b219fca9385b9188a3d045234071990601c41fd405780ae013a03dc5b91882016463f403599061d3c603874d18fe013c2d6868b05f6008c13b80351db901e6093908080ef0834193401380ee2a845a58079281a004a03cd54517f1004e5f9820b01e6071c0098bf90aae0c3c5ca80a1111a21a4070401380262fcc10580f300f2002c03d811f247204940cb407997e601e40cb830b17e6004c10580f300f71e040e34079838e140c2a29417172901de0df8bf70e9a2fea000c0010af501c60008e3a80db00046014067800244d2032c00111e1018e0008e0e80bf000480c405b80020efa02cc001246d0156000860e80a70004474405180024b4a027c00123e1012e000887c80930004366404780021bea022c0012459010613d8174807f0e34122401b8d0217dc00d403d8b62002a01cc0010e8100b60009450802f06fc9334015aaa602ac0ef906d133e037a005c00b0b12001c00b815d282a0052015c00125cd009e0009006804b24bc19d401b813e085c13c926c8017002c00080170b7205743a6923718e5005e00d80170369006e9a78017802e002c00d40238002400a00bd2a7002d006e569801b05d60004a0f81bf18d62de400b80d3004a2f545218121062230f40a68022804b005c0b0801b002e504c1e191fe8037005c030801b18e62f5401281bf18d5009601280a316322de400b80d3041a43043f5886d02f5009600d8c73002e01844fe401b802e1d340b04017830e043400b801b18e60274634401b802e006c08688d3001631ac0868baf061e00045218c3d024e367c58c820d064a1fac3f6886d108e007c011c3bf1841007e2068ffb1545005e086800b002d006e086800b16f100563a68014802f06fc63940158e9e2ff2006c5f70f65002e3a5815c800b19fc88b400180161cf438080550002230400a4001800a0054000800b001a1cf437f86fd0e76112c36893970a523544672957306e10016000800b001a1bfc37e873b0da203cc00280ff08960e5c9cb80930a5235048cf83e8800b1cf4005870100aa0004006873b0da2005437f86fd000a14a46b38d351ab60dc435f825f2292226a002c73d00161c0402a912901e60004006873b0da2005437f86e90dce1bf49e486432916) (ReplayFast.packedGroup 6 0xe40168015003a00be2dc81b92452378a00ec5b908d500561d5866903ce525c008802d1f6a16e40dc81b708d636ec5b280cb237611a42a78046802316e409a80150022525c1d5801d0cd6002c09793dc802304d40f385b900221be418e800b011611ac01b4029a0f246ea00ec135005624d42de81350022079c73081b6802b04b401c40118266051c00540038f1e00ec001400f807603fa000c043005a3dcc000800f1fca554c2fb808300e6240a007d2ff00850006021868f006600447b9802d000201c4353871b082a3872000c0430052010c0088f73005a003c00a800f00020072007c0070086045410280f3005a0c9c3f68847001e028c2f585ed024e15b40339055005d00060218011000100ce0938038800300b47b98071042a1a3c022810700d6044c38d812724de38741f683e900660d0419b8000802b1a3c194806b002a49bc1f4401180861a3c2fb861b00861a3c2fb807909ca032c008407981b6032c06884ca8023010c1758011040a028c00380f300ce2454781802f08164822039c0c7008600b47b9868f0bee01ac98f81ef07d20f2c5b140718d1e1e640354067808648ac7b9868f005a028c00382eb008a4bfc7c4802900d6049c93780670f3219c406d84d502aa04c47678ed70b1a3a22033c045024e24541758f73005a001c38d83f91c3a032c09882ef1db23624033404380e2008c021407181ee010c175800d0a52010c0388127008901c605185f3000e0cbc9a64043800e003405185f30a5207dc0798043241a17cc3c48043816e010c8e14067810e1a5405d4049a48a0ee43a68313213a3e4c08088db273500ee01d837e807f012401a803e8093012431d8b628093049c09f85eb0bd2115401a80f3000e06fc1c6821903ee385c0428e9f239601e40984035824e018401a819f027e0124101403580ce03cc003838d006a08640fb8e9f20fe3be40388027026a0fb404280fd023101c60388131027601cc09b8e2e806b019c0df837f024e04d401a81b880cf001c030812700ce016401c8681033a03cc1c6821903ee3a7c9c3803b1c95026604c939100f602048e182e70289026619387ed0076068a024c0490bd502469a687ed108e237a044c1bf0019010e10688c900ed00ee84e808f01ed007604a874d0149001e08680070112100a003c10d0b72001c2f5811f239a00b4028849b1d0e03ec05880652252010c8a181b7011200eca458aeb003a003419680a30caa00bc092807a808715f4a1940358b720e34021401d803a00d40a78dc10c1236da01acd9b0c12369a00ec11f02c605441a386091dc9001e08f85b9036e4734003801d0192032c07c83e907da00d42bf8387020500d608f91cd003a03e41f6838d023e16e40db91cd003a03e41f483ed000e026406581d91b6601841a083370b3a000401a857d2375007608f85b9036e001c8e6810d049644a40a9802d03b202440a0838d00c2053400e80270161024608f85b9036e001c8e68091021a092c89481531b66030c1c64091821a019401683e9060a047c2dc81b703b24ecc16782cb239a25e400383e70496264c2be91bb027a0244377867c8123047c0db81d907d24ecc8dd813d12f200fc1b086f70cf901361038f92800f02441f491cd287616e40db81d920f20144418804d003a03ec3f180071326222c0a68137291502468e6943b01f616e483c8db301861f8c003838c8113234c044404387da00e407c82a50085022608f87930b06045c0b680e50e9a02740908090807b0034105811503ed00c60a5803d2162002c0448031295103a60df800d11a603a2084c00d010201ec0fb810882ab162c0cc414d8b164182005c5a90015052e239800a82930644005414788f2002a0a1c599001505062e9800a827f1754005413d8b3e002a09bc5d1001504d60c7800a82671454005412f8a2e002a096c5b3001504ae2d7800a824f16b4005408582b20212014c6810051048e0698134812f03cc0a6405d80ba025a08dc16d2041020e3428082823300b48be4117805a3f72020c0c90081041e3428106822b49146cf9348820b4e4408288ae82271bd48c1410ba6ca5294078c61110921b849b840e7a4ce15f4078934902160db446980e68217047c454812523b9039e8ee80e7081a4d943088fd50be6028a078d267021603c4088c2090351042e102868b208a1a2c27b857d0bda18d42ec82fd121102861c5815280eb02ec053809d034a0282036c20b00e9013e085806d0d160144027825100464d9c0fd86d68217042c036c0db03ae2464345806d00a2008c0df847b0e561b6a085c2fd0d16014402782511b3e0f548ca831512e611b201ac18d00150036006803480fb003403e403b801a00ea084c00d0231041600685fa820300342ff402f801a00ba07fc00d0221028e00680a281ef003450b40f5801a37aa078c00d283903be006894e81db003446a40eb801a3332074c00d2a85039e006935e81cb003411640e3801a0ec206fc00d144d037600689cc81b3003463140d7801a2f0a06ac00d182d033e0068b9e819b00345f240c5801a30b2060c00d13d902fe0068a4e817b00345d140bb801a2ba205cc00d161902de0068b28816b003458140ad801a2cb2055c00d182502a60068c8a814f003461840a5801a2f02050c00d18a1027e0068bde813b00345c54095801a2ef2049c00d1535)))) (q (q (ReplayFast.packedGroup 5 0x3a00ac0b7238604e48e18011002a0c44187809f00c2025200ac0c5269a02dc8e180130022001c05483250fca1fb43d0801501b2000c007c00f013e200c8c2837e802b140438786e4801f049c2be813728664424007401380220314003800d269a3e4c0d291c28023499c00b801f032e02ac5a8801101ae00ec07685010e1e06fc0068015107e21243fb897f0fde17cc0518ded04d645bc00980e2802b00ec44e80ec802706fc006801101ae2d44069806d218100460cb80150006004c28080b516a2007c0df800d0022083406f936501e2149200fc017032e2d4401d80ed0a0206fc006840d024a033401180b502220db42b685211ce64b0a00bd1dd002e4d240df81f700760dd40764017a3ba005408a931d06220b0401d8f3701d90056933804f2772005c016827711961e1ca6191fb07521aac37c86f3063a008400f801503aa052401b847100a6028201bc72b1c390056a6186ab27720d4c49680151bf1007e3558277229a0e741e082fd00aa007c0a14021a4ce013c46591fb005a00841ce8dbc804335e4087401f815e008470e401584ee0e9418e83a90f0e031c04d8db5028e2572001c0150006016c001803b000606fc0068041006e00240038035003e033c06a81050a061f94a5790cf0145007e00381bf001a002400f80b9034a41ba00fc007001a0024106801f061e02f4206810a803f003410680070012006c19280570fd61f4c03782df16c5006e206832526ca1fb4423801e8007499c004801b269a00d42818041012a00dc00c80f7061e02fc9a680eb0202021c8ab809708160034353877700050106030803b24cd006e02086b90035010602086b924cd010601b80070e9a02b407986b90e9a02941bf88af0fd61f4c35c801901ee062c3ab403b81ce022201bc00901024df48eb9349248a06fc003805b006a4e4407494a5108a21b43e9882d0916135c084400991a622cc6f380090086499a004c8a90af20024283871e805f03cc1934009801238dc454805d025236cc20c40098b6a22cc45481c9025200bc39180091c6e15dc4fa82b3287604dc8a1814d037100be45480110365002e188831f20ae1fac0bb81790fa600ac09582930016023c0a580c4805300ac02587210bfa04ac340853700c6051c78d401b80c2499a00ad1850023004400d8061071a01fa008c01b00a21a0c00885b900b204740308043003a17f400a86f3063631e40148de3097a46ea014c5b9005a1794863839f08d600ba00ac02d00a21a0c03085b900b2010c2fe8011023a36cc00a80410052378c1378b62805316e402c91bb207613549d989690cf9007601485e8803716e400d40158b72) (ReplayFast.packedGroup 4 0x2dc062808f017d003e0078001001210842da85832432142c532400f80860016469800080070bac000c001241a000a000c0030e9a000400c80a6800303cc00186b90e9a000484e800506fe004400380bb001b081c9f1818a8003000c3a68011000e1ae4000802300ea4d3400680f30d1e0052002c01100061d3400385b900721a0400c80750019000e0018065001d000e0988003001e004400381bf1b3e07dc10c805b000a03fc03e801301e900167528e991b0e05c41a44003801e06fc0088d9f000608640fb8007001a016c03a800507c63a843a287431d4e3aac2f08054800b001400740038022003c6cf8003043206fc0074003800603cc00781bf007a00440038e9f0cfe01440984013837e00340798011000e0c9c3f5886d01c23f540514003801e06fc008800f1b3e004c03480070afa01ec0018093062200340fb801b06da373a009c011001e367c034808d037e001c0fb80650ae2140403d80c10a422364424830f0fde048c193400f801e3dcc00791c30b6e0044003934d001a221c01380bf0026027c02f80b701e6226c01a809100ed004e06c91c302024702007c0130022001c9a691c3001e00043478101002b00cc28192b51b6208142059326801f470c0098011000e4d3406280b7002a1b840798f37064203643f680030f42)) (q (ReplayFast.packedGroup 3 0x1c00480d30e42011c7ea80b701ba470c04f8015010e00a401880b3017e081c10c80110132002c7258393069a3932004c0010b6a016400680030002002405480d9013e012404a400d8d72491400785fd00060004009802b000e005401880f30d7242747c9837f001a03da00ac00f00060004009802b1b6600fc0258024802700041758013000a4272009c005002603dc6ca80008027004c00a811b000100560799245000e11f400a8f9306fe023c23e8007040e00bc04c87eb02ee1f4c149829504d60b7c1d483ab069a0fb200ad245009a03bc1bf81790131004e009863b07960fa2009c0010b6a00242c1801c8023) (q (ReplayFast.packedGroup 1 0x4002838880034e0c00040078b120002002c10d0001000e80b8001800a499c00085b50026000c01c86850069000e00785fd001a000c00080130056) (ReplayFast.packedGroup 0 0x400380028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32435 : (runProg 6 (evenMask 217) (s32435,get4 s32435 0) p32435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h94 h100 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z4941 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R Z5631 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5088 u84 84),Z1076,Z1076⟩,⟨Z1928,(R Z5861 u127 127),Z1928,Z1928⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7054,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),Z5241,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),Z6366,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7213 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z623,Z4579,Z623,Z623⟩,⟨Z1412,(R (R Z5407 u90 90) u127 127),Z1412,Z1412⟩,⟨(R u100 Z2276 100),Z6731,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3386,Z7498,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4976,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1752 100),Z5730,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2612 u116 116),Z6900,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z288,(R Z4052 u84 84),Z288,Z288⟩,⟨Z1114,(R Z5118 u84 84),Z1114,Z1114⟩,⟨Z1971,Z6002,Z1971,Z1971⟩,⟨(R Z2848 u53 53),Z7086,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4308 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5301,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6450,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7274,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,Z4642,Z654,Z654⟩,⟨Z1487,(R Z5463 u127 127),Z1487,Z1487⟩,⟨Z2339,Z6753,Z2339,Z2339⟩,⟨Z3456,(R Z7537 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R Z5028 u127 127),Z973,Z973⟩,⟨Z1817,Z5774,Z1817,Z1817⟩,⟨(R Z2660 u116 116),(R Z6934 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4118 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5155 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6106,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z2895 64),(R Z7135 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z535,Z4388,Z535,Z535⟩,⟨Z1374,(R Z5331 u90 90),Z1374,Z1374⟩,⟨Z2198,(R Z6562 u116 116),Z2198,Z2198⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7308,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4703,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1579,(R Z5508 u127 127),Z1579,Z1579⟩,⟨Z2401,(R Z6785 u80 80),Z2401,Z2401⟩,⟨Z3512,Z7593,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z989,(R Z5067 u84 84),Z989,Z989⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5810 u127 127),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2689 u36 36),Z6996,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z334,(R Z4170 u84 84),Z334,Z334⟩,⟨Z1184,(R Z5185 u84 84),Z1184,Z1184⟩,⟨(R u100 Z2057 100),Z6194,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2946 57),Z7184,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z556 12),Z4462,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1393,(R Z5376 u90 90),Z1393,Z1393⟩,⟨Z2236,(R Z6694 u116 116),Z2236,Z2236⟩,⟨Z3337,(R Z7413 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z754 u80 80),(R Z4907 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1623,(R Z5585 u127 127),Z1623,Z1623⟩,⟨(R u112 Z2481 112),Z6817,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3550,(R Z7746 u116 116),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R Z4949 u90 90),Z877,Z877⟩,⟨Z1706,(R Z5642 u127 127),Z1706,Z1706⟩,⟨Z2576,Z6888,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5096 u84 84),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5868 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R Z7066 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),Z5266,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2115 121),Z6382,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7223,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,(R Z4586 u127 127),Z629,Z629⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5416 u90 90) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6735,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3425,Z7503,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R Z4990 u127 127),Z941,Z941⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨Z2623,Z6911,Z2623,Z2623⟩⟩,⟨⟨Z292,Z4064,Z292,Z292⟩,⟨(R Z1123 u94 94),(R (R Z5126 u84 84) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z6018,Z1975,Z1975⟩,⟨(R u117 Z2852 117),(R Z7093 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z473,Z4330,Z473,Z473⟩,⟨Z1341,Z5310,Z1341,Z1341⟩,⟨Z2164,Z6502,Z2164,Z2164⟩,⟨(R u64 Z3077 64),(R Z7288 u116 116),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4674,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5476,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6757,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,(R Z7566 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R Z5046 u127 127),Z977,Z977⟩,⟨(R u100 Z1849 100),Z5781,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2664 u116 116),Z6947,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4128 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5162 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z6126,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2908,Z7155,Z2908,Z2908⟩⟩,⟨⟨(R Z543 u76 76),Z4416,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1378,(R Z5342 u90 90),Z1378,Z1378⟩,⟨Z2216,Z6626,Z2216,Z2216⟩,⟨(R Z3237 u61 61),Z7320,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z716 7),Z4722,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,(R Z5541 u127 127),Z1584,Z1584⟩,⟨(R Z2423 u48 48),Z6795,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3521,(R Z7603 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,(R (R Z5072 u84 84) u127 127),Z995,Z995⟩,⟨(R Z1895 u53 53),Z5825,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2752 117),Z7026,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4179 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,(R (R Z5192 u84 84) u127 127),Z1197,Z1197⟩,⟨(R u112 Z2064 112),(R Z6286 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2951 121),(R Z7191 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z560 12),Z4531,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1397 12),(R (R Z5381 u90 90) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2240,Z6713,Z2240,Z2240⟩,⟨Z3355,(R (R Z7451 u80 80) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z811,(R Z4916 u84 84),Z811,Z811⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5611,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6829,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3566,(R Z7764 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z4953,Z887,Z887⟩,⟨(R Z1735 u36 36),(R Z5651 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6892,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5101 u84 84) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1954,Z5962,Z1954,Z1954⟩,⟨(R u126 Z2818 126),(R Z7071 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4278 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5279,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6398,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),Z7244,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z641,Z4602,Z641,Z641⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),Z6744,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,Z7515,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5016,Z961,Z961⟩,⟨(R Z1787 u36 36),(R Z5752 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2637,Z6918,Z2637,Z2637⟩⟩,⟨⟨Z296,Z4088,Z296,Z296⟩,⟨(R Z1128 u94 94),(R Z5142 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z6054,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,Z7103,Z2858,Z2858⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4340,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1363,(R Z5316 u90 90),Z1363,Z1363⟩,⟨Z2183,Z6518,Z2183,Z2183⟩,⟨(R Z3095 u58 58),(R Z7293 u80 80),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z687,Z4686,Z687,Z687⟩,⟨Z1554,(R Z5487 u127 127),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6765,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,Z7581,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z981,(R Z5055 u127 127),Z981,Z981⟩,⟨(R u100 Z1857 100),(R Z5788 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2670,Z6960,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z326 71),(R Z4139 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5169 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6146,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7165 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z4427,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1385,(R Z5350 u90 90),Z1385,Z1385⟩,⟨Z2222,(R Z6646 u116 116),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7360 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4727 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,Z5551,Z1600,Z1600⟩,⟨(R u112 Z2428 112),(R Z6804 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3530,(R Z7630 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5078 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1903 117),(R Z5831 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2761 117),Z7040,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4186 u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,(R Z5199 u90 90),Z1207,Z1207⟩,⟨(R u112 Z2070 112),(R Z6322 u80 80),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2956 121),(R (R Z7200 u80 80) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4547,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1404 12),(R Z5388 u90 90),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2246 12),Z6717,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,(R (R Z7484 u80 80) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R Z4921 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5616 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6838,Z2507,Z2507⟩,⟨Z3572,Z7831,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4964,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1746,(R Z5716 u127 127),Z1746,Z1746⟩,⟨(R Z2607 u116 116),Z6896,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨Z1105,(R Z5112 u84 84),Z1105,Z1105⟩,⟨Z1965,Z5986,Z1965,Z1965⟩,⟨Z2832,(R Z7078 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z430 65),(R Z4296 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z6418,Z2131,Z2131⟩,⟨(R u121 Z3046 121),Z7261,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z649,(R Z4619 u127 127),Z649,Z649⟩,⟨(R (R Z1472 u30 30) u61 61),Z5441,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2330,(R Z6749 u80 80),Z2330,Z2330⟩,⟨Z3447,Z7523,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3692,Z35,Z35⟩,⟨(R Z968 u84 84),Z5023,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,Z5759,Z1791,Z1791⟩,⟨Z2656,Z6926,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),Z4112,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5148 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6082,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z7129,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4362,Z493,Z493⟩,⟨Z1369,(R Z5324 u90 90),Z1369,Z1369⟩,⟨Z2188,Z6538,Z2188,Z2188⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7298 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4691 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1566,Z5501,Z1566,Z1566⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6780 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3505,Z7589,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,(R Z5062 u84 84),Z985,Z985⟩,⟨(R u100 Z1866 100),Z5805,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2677,Z6987,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z330 71),(R Z4154 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5180 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6162 u116 116),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u57 Z2939 57),(R Z7172 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z552 12),Z4447,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1389,(R Z5368 u90 90),Z1389,Z1389⟩,⟨Z2228,(R Z6666 u116 116),Z2228,Z2228⟩,⟨Z3319,(R Z7402 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),(R Z4732 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5575,Z1606,Z1606⟩,⟨(R u112 Z2434 112),Z6808,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3545,(R Z7695 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3800,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1062 117),(R (R Z5083 u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z5854,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7044,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4235,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5207 u90 90) u127 127),Z1222,Z1222⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6350,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R u121 Z2963 121),Z7205,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z609,Z4566,Z609,Z609⟩,⟨(R u12 Z1408 12),(R Z5395 u90 90),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u100 Z2270 100),Z6723,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3380,Z7491,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),Z4931,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5623,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6858,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3606,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z4943 u90 90),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5638,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6885,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5091 u84 84),Z1077,Z1077⟩,⟨Z1931,(R Z5862 u127 127),Z1931,Z1931⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7055,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4250 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1230 u84 84),Z5245,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7216,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4582,Z625,Z625⟩,⟨(R u12 Z1413 12),(R Z5410 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6732,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3388,(R Z7499 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z4978 u127 127),Z926,Z926⟩,⟨(R u100 Z1753 100),(R Z5731 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2613,Z6901,Z2613,Z2613⟩⟩,⟨⟨Z289,Z4054,Z289,Z289⟩,⟨Z1115,(R Z5121 u84 84),Z1115,Z1115⟩,⟨Z1972,Z6006,Z1972,Z1972⟩,⟨(R Z2849 u53 53),Z7088,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4310 u90 90) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1312 u58 58),(R Z5302 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2160 u58 58),Z6478,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3060 121),Z7278,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,Z4643,Z657,Z657⟩,⟨Z1490,Z5471,Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z6754,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3458,Z7549,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,Z5034,Z974,Z974⟩,⟨(R u100 Z1845 100),Z5776,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2661 u116 116),(R Z6942 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4119 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z6110 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2896 64),Z7136,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z538,Z4392,Z538,Z538⟩,⟨Z1375,(R Z5337 u90 90),Z1375,Z1375⟩,⟨Z2207,(R Z6594 u116 116),Z2207,Z2207⟩,⟨(R u64 Z3220 64),Z7311,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4704,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,Z5519,Z1580,Z1580⟩,⟨Z2412,(R Z6789 u80 80),Z2412,Z2412⟩,⟨Z3515,Z7594,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,(R Z5068 u84 84),Z990,Z990⟩,⟨Z1871,Z5814,Z1871,Z1871⟩,⟨(R Z2690 u36 36),(R Z6999 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4172 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1191,(R (R Z5186 u84 84) u127 127),Z1191,Z1191⟩,⟨Z2059,Z6218,Z2059,Z2059⟩,⟨(R u57 Z2947 57),(R Z7186 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4463,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1394,(R Z5377 u90 90),Z1394,Z1394⟩,⟨Z2237,Z6698,Z2237,Z2237⟩,⟨Z3351,(R Z7419 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z769 12),(R Z4911 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1637,(R Z5586 u127 127),Z1637,Z1637⟩,⟨(R u112 Z2482 112),Z6818,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3551,(R Z7752 u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R Z4950 u90 90),Z879,Z879⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),Z6889,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5097 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5872 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R Z7068 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4256 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),Z5271,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2117 121),Z6386,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7225 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z631,(R Z4587 u127 127),Z631,Z631⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5417 u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,Z6737,Z2295,Z2295⟩,⟨Z3427,Z7506,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,Z5006,Z942,Z942⟩,⟨Z1758,(R Z5746 u127 127),Z1758,Z1758⟩,⟨Z2629,Z6912,Z2629,Z2629⟩⟩,⟨⟨Z293,Z4068,Z293,Z293⟩,⟨(R Z1124 u94 94),(R Z5138 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z6022 u116 116),Z1976,Z1976⟩,⟨(R u117 Z2854 117),Z7094,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z484,Z4332,Z484,Z484⟩,⟨Z1346,(R Z5311 u127 127),Z1346,Z1346⟩,⟨Z2166,Z6506,Z2166,Z2166⟩,⟨(R u64 Z3088 64),Z7289,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4676,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5478,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6760,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3475,Z7568,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,Z5049,Z978,Z978⟩,⟨(R u100 Z1851 100),(R Z5782 u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2665,Z6949,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),(R Z4130 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5163 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6130,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2914,(R Z7156 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z544 u76 76),(R Z4418 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1379,(R Z5343 u90 90),Z1379,Z1379⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7322,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4723,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,Z5542,Z1585,Z1585⟩,⟨(R Z2425 u48 48),Z6796,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3524,Z7614,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z5073 u84 84) u90 90),Z1023,Z1023⟩,⟨(R Z1897 u53 53),Z5826,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2755 117),Z7037,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4182 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1200,(R Z5193 u90 90),Z1200,Z1200⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6294 u80 80),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R u121 Z2952 121),(R Z7192 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4535,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1398,(R Z5384 u90 90),Z1398,Z1398⟩,⟨Z2241,Z6714,Z2241,Z2241⟩,⟨Z3357,(R (R Z7459 u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R Z4918 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5612,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6832,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3568,(R Z7766 u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z4956,Z897,Z897⟩,⟨(R u100 Z1740 100),(R Z5652 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6893,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5102 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1956,(R Z5970 u80 80),Z1956,Z1956⟩,⟨Z2825,(R Z7072 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R Z4280 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5280,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6402,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R Z7246 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z644,Z4614,Z644,Z644⟩,⟨Z1461,Z5433,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6745,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z7518,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5018,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1788 u36 36),Z5755,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2651,Z6919,Z2651,Z2651⟩⟩,⟨⟨Z297,Z4100,Z297,Z297⟩,⟨Z1129,(R Z5143 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6058,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),Z7104,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4348,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1364,(R Z5317 u90 90),Z1364,Z1364⟩,⟨Z2185,Z6522,Z2185,Z2185⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7294 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z696,Z4687,Z696,Z696⟩,⟨Z1557,Z5494,Z1557,Z1557⟩,⟨(R u126 Z2384 126),Z6770,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R Z5056 u127 127),Z982,Z982⟩,⟨(R u100 Z1859 100),Z5794,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2671,Z6961,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z327 71),(R Z4148 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5170 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6150,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2928 u128 128),Z7167,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 Z549 12),Z4431,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1386,(R (R Z5351 u90 90) u127 127),Z1386,Z1386⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7398 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4728 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),Z5556,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u112 Z2429 112),Z6805,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3531,Z7631,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨(R u117 Z1053 117),(R (R Z5079 u84 84) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z5835,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2764 117),Z7041,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4187 u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z5200 u90 90),Z1210,Z1210⟩,⟨(R u112 Z2071 112),(R Z6326 u80 80),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2957 121),Z7202,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4550 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1405,(R (R Z5389 u90 90) u127 127),Z1405,Z1405⟩,⟨(R u12 Z2252 12),Z6718,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3375,(R (R Z7488 u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),Z4922,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5619,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6844,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7844 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z4965 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1749 100),Z5720,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2608 u116 116),Z6897,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1106,(R Z5113 u84 84),Z1106,Z1106⟩,⟨Z1966,Z5990,Z1966,Z1966⟩,⟨Z2834,(R Z7079 u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z431 65),(R Z4302 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5291 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z7266,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z651,(R Z4620 u127 127),Z651,Z651⟩,⟨(R Z1473 u61 61),(R Z5442 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2332,Z6750,Z2332,Z2332⟩,⟨Z3449,Z7527,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5024,Z969,Z969⟩,⟨(R u100 Z1794 100),(R Z5760 u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2657,Z6928,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z4114,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z5151 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6086,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z7130,Z2884,Z2884⟩⟩,⟨⟨(R u12 Z503 12),Z4364,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1370,(R Z5325 u90 90),Z1370,Z1370⟩,⟨Z2189,Z6542,Z2189,Z2189⟩,⟨(R u126 Z3204 126),(R Z7303 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4698,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1574,(R Z5502 u127 127),Z1574,Z1574⟩,⟨(R u126 Z2391 126),(R Z6781 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,Z7590,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z5063 u84 84),Z986,Z986⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5806 u127 127),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2679,(R Z6990 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z331 71),(R Z4160 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5181 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u36 36),Z6166,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2940 57),Z7174,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4451,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1390,(R Z5371 u90 90),Z1390,Z1390⟩,⟨Z2233,(R Z6682 u116 116),Z2233,Z2233⟩,⟨Z3322,(R Z7407 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R Z4904 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1611,Z5579,Z1611,Z1611⟩,⟨Z2438,Z6811,Z2438,Z2438⟩,⟨Z3546,(R Z7732 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z194,Z3818,Z194,Z194⟩,⟨(R u117 Z1064 117),(R (R Z5085 u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z5855,Z1919,Z1919⟩,⟨(R (R u117 Z2770 117) u125 125),Z7049,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4243,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,Z5216,Z1223,Z1223⟩,⟨(R u100 Z2075 100),Z6354,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7206,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z615,Z4568,Z615,Z615⟩,⟨Z1409,(R (R Z5396 u90 90) u127 127),Z1409,Z1409⟩,⟨Z2271,Z6725,Z2271,Z2271⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5624 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z4946 u90 90),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5640,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6886 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5092 u84 84),Z1079,Z1079⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7056,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z387,(R Z4251 u127 127),Z387,Z387⟩,⟨(R Z1231 u84 84),(R Z5246 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2095 57),Z6374,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z7217,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z626,Z4583,Z626,Z626⟩,⟨(R u12 Z1414 12),(R (R Z5411 u90 90) u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u112 Z2280 112),(R Z6733 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3390,Z7500,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z4982,Z938,Z938⟩,⟨(R u100 Z1754 100),Z5741,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2619,Z6903,Z2619,Z2619⟩⟩,⟨⟨Z290,Z4056,Z290,Z290⟩,⟨Z1118,(R Z5124 u84 84),Z1118,Z1118⟩,⟨Z1973,Z6010,Z1973,Z1973⟩,⟨Z2850,Z7091,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4311 u90 90) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5305,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6486 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z7279,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,Z4644,Z663,Z663⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5472 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z6755,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,Z7556,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z975,(R Z5035 u127 127),Z975,Z975⟩,⟨(R u100 Z1846 100),Z5777,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2662 u116 116),(R (R Z6944 u80 80) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4120 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5159 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z6114,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2897,Z7146,Z2897,Z2897⟩⟩,⟨⟨(R Z540 u76 76),Z4411,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1376,(R Z5338 u90 90),Z1376,Z1376⟩,⟨Z2212,Z6614,Z2212,Z2212⟩,⟨(R u64 Z3221 64),Z7314,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4706 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,(R Z5520 u127 127),Z1581,Z1581⟩,⟨Z2413,(R (R Z6791 u80 80) u116 116),Z2413,Z2413⟩,⟨Z3517,(R Z7595 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,(R Z5070 u84 84),Z992,Z992⟩,⟨Z1893,(R Z5815 u127 127),Z1893,Z1893⟩,⟨(R Z2691 u36 36),Z7003,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4177 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,(R Z5190 u84 84),Z1193,Z1193⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6226 u116 116),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7188 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4466 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1395,(R Z5379 u90 90),Z1395,Z1395⟩,⟨Z2238,(R Z6702 u116 116),Z2238,Z2238⟩,⟨Z3352,(R (R Z7421 u80 80) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z770 12),(R Z4913 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5606,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u112 Z2485 112),Z6820,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3563,Z7754,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3612,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R Z4951 u90 90) u127 127),Z882,Z882⟩,⟨Z1729,(R Z5646 u127 127),Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6890,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5099 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1951,Z5954,Z1951,Z1951⟩,⟨(R u126 Z2815 126),(R Z7069 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4260 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5275,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6390,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z7234,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z632,Z4592,Z632,Z632⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5425,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z6738,Z2310,Z2310⟩,⟨Z3428,(R Z7510 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5011 u127 127),Z943,Z943⟩,⟨Z1763,Z5750,Z1763,Z1763⟩,⟨Z2632,Z6913,Z2632,Z2632⟩⟩,⟨⟨Z294,Z4071,Z294,Z294⟩,⟨(R Z1126 u94 94),(R Z5139 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u117 Z2855 117),Z7096,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4334,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1349,(R Z5312 u127 127),Z1349,Z1349⟩,⟨Z2171,Z6510,Z2171,Z2171⟩,⟨(R u64 Z3089 64),(R Z7290 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4682,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5480 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6762 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3489,(R Z7576 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R Z5050 u127 127),Z979,Z979⟩,⟨(R u100 Z1853 100),Z5786,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2667,Z6950,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z324 71),(R Z4131 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5164 u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6134,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2920,Z7158,Z2920,Z2920⟩⟩,⟨⟨Z545,(R Z4419 u127 127),Z545,Z545⟩,⟨Z1381,(R Z5346 u90 90),Z1381,Z1381⟩,⟨Z2220,Z6638,Z2220,Z2220⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7337,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4724,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,Z5548,Z1590,Z1590⟩,⟨(R Z2426 u48 48),Z6799,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3527,Z7615,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R Z5075 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1899,(R Z5827 u127 127),Z1899,Z1899⟩,⟨(R u117 Z2757 117),(R Z7038 u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4183 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R Z5195 u90 90),Z1203,Z1203⟩,⟨(R u100 Z2068 100),(R Z6306 u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2953 121),(R Z7194 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z562 12),Z4543,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1401,(R Z5385 u90 90),Z1401,Z1401⟩,⟨Z2242,Z6715,Z2242,Z2242⟩,⟨Z3359,(R (R Z7472 u80 80) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),(R Z4919 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5614,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6835,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3569,(R Z7828 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,Z4957,Z909,Z909⟩,⟨(R u100 Z1741 100),Z5711,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2596,Z6894,Z2596,Z2596⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5104 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨Z2830,(R Z7073 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),(R Z4284 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5282,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6406,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7253,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z646,Z4616,Z646,Z646⟩,⟨(R (R Z1469 u30 30) u61 61),Z5434,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z6746 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,(R Z7520 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z5019,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1789 u36 36),Z5756,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,Z6920,Z2652,Z2652⟩⟩,⟨⟨Z298,Z4103,Z298,Z298⟩,⟨(R u7 Z1132 7),(R Z5146 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6062,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),(R Z7105 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z491 u90 90),Z4350,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1365,(R Z5318 u90 90),Z1365,Z1365⟩,⟨Z2186,(R Z6526 u116 116),Z2186,Z2186⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7295 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4688,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1560,Z5497,Z1560,Z1560⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6775,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3501,(R Z7586 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,(R Z5058 u84 84),Z983,Z983⟩,⟨(R u100 Z1862 100),(R Z5795 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2673,(R Z6969 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z328 71),(R Z4150 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5171 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6154,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7168 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),Z4435,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1387,(R Z5363 u90 90),Z1387,Z1387⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7399 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4730 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),Z5564,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u112 Z2431 112),Z6806,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3533,(R Z7632 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3795,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u117 Z1056 117),(R (R Z5080 u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1908,(R Z5836 u127 127),Z1908,Z1908⟩,⟨(R (R u117 Z2766 117) u125 125),Z7042,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R Z5205 u90 90),Z1212,Z1212⟩,⟨Z2072,(R Z6334 u80 80),Z2072,Z2072⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z566 12),Z4554,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1406 12),(R Z5391 u90 90),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2258 12),Z6719,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3376,Z7489,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),Z4927,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z5620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6846 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R Z7851 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4969,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1750 100),Z5722,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2610 u116 116),Z6898,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨Z1108,(R (R Z5114 u84 84) u127 127),Z1108,Z1108⟩,⟨Z1968,Z5994,Z1968,Z1968⟩,⟨Z2842,(R (R Z7080 u80 80) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z436,(R Z4303 u90 90),Z436,Z436⟩,⟨(R u121 Z1280 121),Z5298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z7267,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,Z4631,Z652,Z652⟩,⟨Z1484,Z5458,Z1484,Z1484⟩,⟨Z2334,Z6751,Z2334,Z2334⟩,⟨Z3451,(R Z7529 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,Z5026,Z971,Z971⟩,⟨(R u100 Z1797 100),Z5766,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2658,(R Z6932 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5152 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z6094 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,Z7132,Z2885,Z2885⟩⟩,⟨⟨Z519,(R Z4366 u127 127),Z519,Z519⟩,⟨Z1372,(R (R Z5326 u90 90) u127 127),Z1372,Z1372⟩,⟨Z2194,Z6550,Z2194,Z2194⟩,⟨(R u126 Z3205 126),(R (R Z7305 u80 80) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4699,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1575,Z5506,Z1575,Z1575⟩,⟨(R u126 Z2393 126),(R Z6782 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3508,Z7591,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z987,(R Z5064 u84 84),Z987,Z987⟩,⟨(R (R u100 Z1868 100) u116 116),Z5808,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2681,Z6993,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z332 71),(R Z4166 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R (R Z5182 u84 84) u127 127),Z1177,Z1177⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6174 u80 80),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u57 Z2941 57),Z7175,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z554 12),Z4458,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1391,(R (R Z5372 u90 90) u127 127),Z1391,Z1391⟩,⟨Z2234,Z6686,Z2234,Z2234⟩,⟨Z3326,(R (R Z7409 u80 80) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4905 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1612,(R Z5580 u127 127),Z1612,Z1612⟩,⟨Z2440,Z6814,Z2440,Z2440⟩,⟨Z3547,Z7742,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5086 u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5856 u127 127),Z1924,Z1924⟩,⟨(R (R u117 Z2771 117) u125 125),Z7050,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4246,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R Z5221 u127 127),Z1224,Z1224⟩,⟨(R u112 Z2076 112),Z6358,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7211,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z620,Z4570,Z620,Z620⟩,⟨(R u12 Z1410 12),(R Z5405 u90 90),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6726,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z853 65),(R Z4936 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5629,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6869,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R Z4947 u90 90),Z875,Z875⟩,⟨(R u65 Z1704 65),Z5641,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5093 u84 84),Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5867 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z7064,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4252 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,Z5265,Z1232,Z1232⟩,⟨(R u121 Z2112 121),Z6378,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z7220,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,Z4584,Z628,Z628⟩,⟨Z1427,(R Z5415 u90 90),Z1427,Z1427⟩,⟨(R u100 Z2282 100),Z6734,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3424,Z7501,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨Z1755,(R Z5742 u127 127),Z1755,Z1755⟩,⟨Z2620,Z6909,Z2620,Z2620⟩⟩,⟨⟨Z291,(R Z4060 u90 90),Z291,Z291⟩,⟨Z1121,(R Z5125 u84 84),Z1121,Z1121⟩,⟨Z1974,Z6014,Z1974,Z1974⟩,⟨(R Z2851 u53 53),Z7092,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5306 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6494,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3071,(R Z7281 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4647 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5475,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z6756,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3470,Z7558,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,Z5045,Z976,Z976⟩,⟨(R u100 Z1848 100),(R Z5778 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2663 u116 116),Z6946,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4126 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5160 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z6122,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2907,Z7147,Z2907,Z2907⟩⟩,⟨⟨(R Z541 u76 76),Z4415,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1377,(R (R Z5339 u90 90) u127 127),Z1377,Z1377⟩,⟨Z2215,(R Z6622 u116 116),Z2215,Z2215⟩,⟨Z3231,(R Z7318 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),(R Z4707 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,Z5537,Z1582,Z1582⟩,⟨Z2418,Z6793,Z2418,Z2418⟩,⟨Z3519,Z7596,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,(R Z5071 u84 84),Z994,Z994⟩,⟨(R Z1894 u53 53),(R Z5816 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2749 117),(R Z7007 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4178 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1195,(R (R Z5191 u84 84) u127 127),Z1195,Z1195⟩,⟨(R u100 Z2062 100),Z6238,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2949 121),(R Z7189 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4467 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1396,(R Z5380 u90 90),Z1396,Z1396⟩,⟨Z2239,(R Z6710 u116 116),Z2239,Z2239⟩,⟨Z3353,(R (R Z7442 u80 80) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z782 u48 48),(R Z4915 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5607 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6825,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3564,(R Z7761 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z885,Z4952,Z885,Z885⟩,⟨(R Z1734 u36 36),Z5650,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2584 u58 58),Z6891,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨(R Z1099 u54 54),(R Z5100 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1952,Z5958,Z1952,Z1952⟩,⟨(R u126 Z2816 126),(R Z7070 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4276 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5276 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z6394 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R Z7236 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z635,Z4598,Z635,Z635⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5428,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6739,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,Z7512,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z5015,Z958,Z958⟩,⟨Z1765,(R Z5751 u127 127),Z1765,Z1765⟩,⟨Z2635,(R Z6915 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z295,Z4084,Z295,Z295⟩,⟨(R Z1127 u94 94),(R Z5140 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),Z6046,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,Z7097,Z2857,Z2857⟩⟩,⟨⟨(R Z488 u76 76),Z4336,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,(R Z5314 u90 90),Z1358,Z1358⟩,⟨Z2177,Z6514,Z2177,Z2177⟩,⟨Z3091,(R Z7292 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z683,Z4683,Z683,Z683⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R Z6764 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3495,Z7578,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z5054,Z980,Z980⟩,⟨(R u100 Z1855 100),(R Z5787 u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2668,(R Z6957 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),(R Z4132 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5167 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6138,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7161 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4420 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1384,(R Z5349 u90 90),Z1384,Z1384⟩,⟨Z2221,Z6642,Z2221,Z2221⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7341 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4726 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R Z5550 u127 127),Z1591,Z1591⟩,⟨Z2427,Z6802,Z2427,Z2427⟩,⟨Z3528,(R Z7628 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5077 u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1900 117),Z5830,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2758 117),Z7039,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4184 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,(R Z5198 u90 90),Z1205,Z1205⟩,⟨(R u100 Z2069 100),(R Z6310 u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2955 121),(R Z7198 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z563 12),Z4546,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u12 Z1402 12),(R Z5387 u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2245,(R Z6716 u80 80),Z2245,Z2245⟩,⟨Z3372,(R (R Z7481 u80 80) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4920 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z6837 u116 116),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨Z3570,(R Z7830 u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4958,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨Z2605,Z6895,Z2605,Z2605⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨Z1103,(R Z5105 u84 84),Z1103,Z1103⟩,⟨Z1963,Z5978,Z1963,Z1963⟩,⟨Z2831,(R Z7074 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5284 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6410,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7255 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z647,(R Z4618 u127 127),Z647,Z647⟩,⟨(R (R Z1470 u30 30) u61 61),Z5440,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,Z6748,Z2325,Z2325⟩,⟨Z3446,Z7521,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5020 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1790 u36 36),Z5758,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,Z6923,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6078,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),(R Z7126 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4358,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1368,(R Z5321 u90 90),Z1368,Z1368⟩,⟨Z2187,Z6534,Z2187,Z2187⟩,⟨(R Z3120 u128 128),(R Z7296 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4690 u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1563,(R Z5498 u127 127),Z1563,Z1563⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6779 u80 80),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3503,Z7588,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z984,(R Z5060 u84 84),Z984,Z984⟩,⟨(R (R u100 Z1865 100) u116 116),Z5802,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2675,Z6976,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z329 71),(R Z4152 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5178 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6158,Z2030,Z2030⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7170 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z4439,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1388,(R Z5364 u90 90),Z1388,Z1388⟩,⟨Z2226,Z6662,Z2226,Z2226⟩,⟨Z3318,(R Z7401 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R Z4731 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),(R Z5565 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u112 Z2432 112),Z6807,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3534,(R Z7650 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u117 Z1058 117),(R (R Z5082 u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z5837 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7043,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4211,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,(R Z5206 u90 90),Z1217,Z1217⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z6342 u80 80) u116 116),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4556,Z599,Z599⟩,⟨Z1407,(R Z5392 u90 90),Z1407,Z1407⟩,⟨(R u112 Z2269 112),Z6720,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),Z4928,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5622,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6857,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R Z7852 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4970,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1751 100),Z5723,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2611,(R Z6899 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨Z1112,(R Z5117 u84 84),Z1112,Z1112⟩,⟨Z1969,Z5998,Z1969,Z1969⟩,⟨Z2843,Z7085,Z2843,Z2843⟩⟩,⟨⟨Z440,(R Z4307 u90 90),Z440,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),Z5300,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6442 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7268,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,Z4639,Z653,Z653⟩,⟨Z1485,Z5462,Z1485,Z1485⟩,⟨Z2336,Z6752,Z2336,Z2336⟩,⟨Z3454,Z7533,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z5027,Z972,Z972⟩,⟨(R u100 Z1799 100),(R Z5767 u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2659,(R Z6933 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5154 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6102,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z7133,Z2888,Z2888⟩⟩,⟨⟨Z531,Z4384,Z531,Z531⟩,⟨Z1373,(R Z5330 u90 90),Z1373,Z1373⟩,⟨Z2196,Z6554,Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z7307,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨Z1578,(R Z5507 u127 127),Z1578,Z1578⟩,⟨(R u126 Z2394 126),(R Z6783 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3509,Z7592,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3755,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,(R Z5065 u84 84),Z988,Z988⟩,⟨(R (R u100 Z1869 100) u116 116),Z5809,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2684,Z6995,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z333 71),(R Z4168 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5184 u84 84),Z1182,Z1182⟩,⟨(R (R Z2056 u36 36) u48 48),Z6178,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u57 Z2945 57),Z7179,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4459,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1392,(R Z5373 u90 90),Z1392,Z1392⟩,⟨Z2235,Z6690,Z2235,Z2235⟩,⟨Z3328,(R Z7412 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z751 71),(R Z4906 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z5584,Z1614,Z1614⟩,⟨(R Z2453 u127 127),(R Z6816 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3548,Z7743,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1070,Z1070⟩,⟨Z1925,Z5860,Z1925,Z1925⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7051 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4247,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,(R Z5234 u127 127),Z1228,Z1228⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7212,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z621,Z4571,Z621,Z621⟩,⟨(R u12 Z1411 12),(R Z5406 u90 90),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u112 Z2274 112),(R Z6729 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3385,Z7497,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z854 65),(R Z4937 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5630,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6883 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32435 ok32435)
