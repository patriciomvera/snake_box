import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s35464 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 96764405612580) (lf 155653)) (node (lf 129204227498147) (lf 1053967664244621352) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 8265060184905422045248) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792527921200) (lf 137997836992520) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 253969) (lf 7822194192156302082076) (lf 127555697754216) (lf 253969)) (node (lf 12550824099) (lf 7896161321232462676012) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 8634031099575349706824) (lf 16711885013) (lf 16711885013)) (node (lf 2056379) (lf 138000118136868) (lf 2056379) (lf 2056379))) (node (node (lf 14564139159) (lf 9150503880653881835548) (lf 14564139159) (lf 14564139159)) (node (lf 12886466746) (lf 109963377180726) (lf 12886466746) (lf 12886466746)) (node (lf 7181475939) (lf 8634112166567665778764) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 16845094982) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 12214255656) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 8634103167064992415834) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 8560145011103226118156) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106663500726404) (lf 864785690750451719) (lf 792724798580326438) (lf 106663500726404)) (node (lf 59926403915789) (lf 7527091331768779194412) (lf 59926403915789) (lf 59926403915789)) (node (lf 990910679573217476) (lf 8043744292016778559552) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811091) (lf 1130507969470382092) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 8264961085922410414108) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 9150566939844758159404) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820241050) (lf 8634085142770878251080) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249018081) (lf 1130507971215212582) (lf 17249018081) (lf 17249018081))) (node (node (lf 972878685320413320) (lf 8855401011470265925660) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1153027620231119024) (lf 9150539923744552026166) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930430971973) (lf 117661971955796) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244331) (lf 74771488604168) (lf 3244331) (lf 3244331))) (node (node (lf 15100813469) (lf 1026926274868150312) (lf 15100813469) (lf 15100813469)) (node (lf 128106595131529) (lf 8634031091878768312378) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 8634112177562782056544) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178845) (lf 972859988789985302) (lf 3178845) (lf 3178845)))) (node (node (node (lf 882786900221427845) (lf 13422362635) (lf 1044926380397887526) (lf 882786900221427845)) (node (lf 7449485359) (lf 8855274919476792344620) (lf 7449485359) (lf 7449485359)) (node (lf 1108004270019068054) (lf 8855446067257749012544) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958565) (lf 1130496975025029142) (lf 958565) (lf 958565))) (node (node (lf 1220755) (lf 8855274910680699322396) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 8855491092258906521644) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 136352864600136) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 138001058758704) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 8634103132980131954716) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 8634085132875273601078) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 8855473099850629562452) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 972878683709308936) (lf 3522875) (lf 3522875))) (node (node (lf 55528357437477) (lf 1053954470104891432) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285601103884) (lf 8634085135074296856634) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584194667) (lf 131956697071716) (lf 7584194667) (lf 7584194667)) (node (lf 3539301) (lf 855785094605422618) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155085) (lf 864776894657396764) (lf 96764405792816) (lf 1155085)) (node (lf 91882494649641645491159056) (lf 7822320301741961707564) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12691900403601495457864) (lf 131954281152576) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1693419988264583272) (lf 137999044624410) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256632915856606773254) (lf 7822320292945868685340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126002723126591642) (lf 7527136373262611120182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018337) (lf 8265123241897275113548) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 118759604789336) (lf 3326223) (lf 3326223))) (node (node (lf 85837127663781805736230924) (lf 1008900880973791272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377247941) (lf 7822284280641524072506) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 9150593984532266614870) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 693631313395269644) (lf 3342663) (lf 3342663))) (node (node (lf 26940786663433) (lf 1053959967663112232) (lf 26940786663433) (lf 26940786663433)) (node (lf 16175079625) (lf 131953878499386) (lf 16175079625) (lf 16175079625)) (node (lf 16175177901) (lf 1130480481410842632) (lf 16175177901) (lf 16175177901)) (node (lf 3457393) (lf 8560172043696106668064) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 127555697704996) (lf 286731)) (node (lf 128654404575394) (lf 1053968763756265512) (lf 128654404575394) (lf 128654404575394)) (node (lf 51133264076869) (lf 8855355995265201438784) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419314353) (lf 1130491476795719692) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 385055) (lf 8486276978811053899804) (lf 972881979022819390) (lf 385055)) (node (lf 12349489300) (lf 8634031084182186917932) (lf 12349489300) (lf 12349489300)) (node (lf 9150593986187843240136) (lf 8265105225299742343240) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 893021) (lf 104461859536932) (lf 893021) (lf 893021))) (node (node (lf 12416360585) (lf 8265096193911231774748) (lf 12416360585) (lf 12416360585)) (node (lf 35738356260913) (lf 8265060179407863906358) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772459235) (lf 8855491109851092566092) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 16845094986) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 954865381221548072) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 8265060181606887161914) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404901) (lf 9150621008329054142554) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359063) (lf 76972122783756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 855785095410728998) (lf 4630585349)) (node (lf 97318390292621) (lf 8855256905078282829868) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573102740) (lf 8634040102376557953088) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056439) (lf 137998105296908) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 9150404801462079504412) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8634085127377715462188) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 8634103157169387765832) (lf 6241869909) (lf 6241869909)) (node (lf 17248821441) (lf 137999850127398) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738724379) (lf 8412697168098940895260) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8412679167994082541622) (lf 4765294659) (lf 4765294659)) (node (lf 107598678058756990325784612) (lf 119860995244116) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3457325) (lf 828753600028393480) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 12885426216) (lf 1335331) (lf 1335331)) (node (lf 1044953874296242312) (lf 8265105217603160948794) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1925227) (lf 9150639026026098540640) (lf 1925227) (lf 1925227)) (node (lf 3342687) (lf 101165136986134) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 14630469643) (lf 93465870909482) (lf 581639)) (node (lf 4228243495) (lf 7527136367765052981292) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 8634103152771341254720) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 137998776188950) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 7527136358968959959068) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 131952938975276) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 8412670172889455689804) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 138000521052208) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521691) (lf 9150620974244193681436) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042021381) (lf 8855464076158700388406) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 9150639019429028773972) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 855758700689211400) (lf 3408193) (lf 3408193))) (node (node (lf 56628540153895) (lf 963886874261880872) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906480269) (lf 8486529196882861523002) (lf 15906480269) (lf 15906480269)) (node (lf 7584194661) (lf 128658296356966) (lf 7584194661) (lf 7584194661)) (node (lf 3228009) (lf 882790194326568986) (lf 3228009) (lf 3228009)))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084880736284) (lf 104465953243198) (lf 81000833945388945089052676)) (node (lf 16107700401) (lf 8855337969871575646252) (lf 16107700401) (lf 16107700401)) (node (lf 136903762043093) (lf 8043699260418551283784) (lf 136903762043093) (lf 136903762043093)) (node (lf 136904835801273) (lf 1130494776672829472) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429905047) (lf 8412616103305648078876) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 8412580088802280210486) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348640) (lf 9150566957436944203852) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162391) (lf 16845832302) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 1116987273641295912) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167502018) (lf 8412580091001303466042) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243913) (lf 9150611998930776129622) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490121) (lf 76970780295180) (lf 3490121) (lf 3490121))) (node (node (lf 57727649128485) (lf 1008926169741606952) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107603027) (lf 7896107289032050409536) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 1130491476527284232) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424627) (lf 8560262115688654241824) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 1044939574134423588) (lf 548899)) (node (lf 1417261) (lf 1080992560946429992) (lf 1417261) (lf 1417261)) (node (lf 102762974708232082422267924) (lf 8043735284817523802176) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974965) (lf 1130494775330652172) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 94568469331996) (lf 972881979425620030) (lf 3288473613)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 117661166649416) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105595) (lf 16845094948) (lf 2105595) (lf 2105595))) (node (node (lf 14563942537) (lf 8855392004271011168284) (lf 14563942537) (lf 14563942537)) (node (lf 1441187619047702560) (lf 9150503894947532996662) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504007363) (lf 131955086458956) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 630578719588712456) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777233) (lf 1053944574500093992) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101532535098123534404) (lf 8855355991966666555450) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789404873) (lf 128657491050586) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277145) (lf 7010456383720266088468) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 900825483422728199) (lf 972878685722574886) (lf 4630683653)) (node (lf 96768634470540) (lf 7379535393577343860780) (lf 96768634470540) (lf 96768634470540)) (node (lf 48934106488855) (lf 8265123235300205346880) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 1130494775867523092) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 7527109337371195686940) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8634103141776224976940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 8855473093253559795784) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 138001058709546) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 119857237147676) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 117659958689846) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 8855446078252865290324) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 747672312316477448) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 1035937872303685672) (lf 6644097059) (lf 6644097059)) (node (lf 12175328511995280900106) (lf 9150548933142830039098) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 61030076604459) (lf 136354475212896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473761) (lf 8560145016600784257046) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205138888510980100) (lf 1117021358502264839) (lf 972878686393663536) (lf 9740205138888510980100)) (node (lf 35737416622121) (lf 8265006130714777223212) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348809) (lf 8634112159970596012096) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 137998776516630) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220741) (lf 8265006121918684200988) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550665770) (lf 7527109351664846848054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 9150539935839179931724) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 138000521216048) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 9150666010240467468316) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 126456051843126) (lf 117111747289283) (lf 117111747289283)) (node (lf 135255501365474) (lf 136353669906516) (lf 135255501365474) (lf 135255501365474)) (node (lf 3522881) (lf 74773099495432) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952419553286) (lf 1035944469373550632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679561) (lf 8634112156672061128762) (lf 1679561) (lf 1679561)) (node (lf 7315693613) (lf 9150666053121420951658) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 747685503771656224) (lf 3457387) (lf 3457387)))) (node (node (node (lf 112711552966797) (lf 1080949679992406044) (lf 1044939579503476798) (lf 112711552966797)) (node (lf 3691405331) (lf 7896125292435443646508) (lf 3691405331) (lf 3691405331)) (node (lf 15101272279) (lf 8855355999663247949896) (lf 15101272279) (lf 15101272279)) (node (lf 1121531562716496056) (lf 1130507970812559392) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10134659209) (lf 7822338307344378200092) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244535) (lf 7527172402059630149686) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304993) (lf 8634085144969901506636) (lf 15101304993) (lf 15101304993)) (node (lf 3293463) (lf 1130522266477199422) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084564) (lf 954863182198259752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 9150449853951027707962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273269289) (lf 126458199326806) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293515) (lf 747674508923813900) (lf 3293515) (lf 3293515))) (node (node (lf 1400875) (lf 14630469672) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 8486403099391829803072) (lf 14430150867) (lf 14430150867)) (node (lf 1648379043718709294) (lf 1130500272620437512) (lf 1648379043718709294) (lf 1648379043718709294)) (node (lf 3252619) (lf 972868784883023908) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 10469212171) (lf 7382548516) (lf 1597573)) (node (lf 24741897609229) (lf 16107044904) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 8634031095177303195712) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 1130500272888872972) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 7527091322972686172188) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 9150548925446248644652) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357895706) (lf 9150566955237920948296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105565) (lf 1130500274633703462) (lf 2105565) (lf 2105565))) (node (node (lf 972865490509791368) (lf 8265105201110486532124) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691323553) (lf 8265096208204882935862) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 8486466160781729382484) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 747672307484622856) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884652048) (lf 918839882200645672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564270277) (lf 8043735281518988918842) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 8634103170363527299168) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440987) (lf 828753600833699860) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 954868679756480519) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 129754184654988) (lf 8264979109117012951084) (lf 129754184654988) (lf 129754184654988)) (node (lf 103367511432038939215151174) (lf 119859653066816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 137998642003988) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 8264979100320919928860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 8634112148975479734316) (lf 1515703) (lf 1515703)) (node (lf 6241755165) (lf 9150639012831959007304) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 1130522265135022122) (lf 3326211) (lf 3326211))) (node (node (lf 119857237680274) (lf 8855446047466539712540) (lf 119857237680274) (lf 119857237680274)) (node (lf 55530236715075) (lf 9150566945342316298294) (lf 55530236715075) (lf 55530236715075)) (node (lf 129757741859012) (lf 8634103163766457532500) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359035) (lf 792708305905909768) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 954875276826345512) (lf 12013887651) (lf 12013887651)) (node (lf 59928551661581) (lf 8855419042361449857082) (lf 59928551661581) (lf 59928551661581)) (node (lf 137454793089250) (lf 8855491123045232099428) (lf 137454793089250) (lf 137454793089250)) (node (lf 3391845) (lf 720660607472500762) (lf 3391845) (lf 3391845)))) (node (node (node (lf 106507) (lf 16643981323) (lf 7969876242132420296752) (lf 106507)) (node (lf 35737416572945) (lf 8855301941074556616748) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769429) (lf 8855491103254022799424) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 1130496975293464602) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 8855301932278463594524) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 8412553067204515938358) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312652513886238) (lf 8412679180088710447180) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3211535) (lf 104465953677374) (lf 3211535) (lf 3211535))) (node (node (lf 33537050976269) (lf 864785690750451752) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 131953610063926) (lf 125907840344261) (lf 125907840344261)) (node (lf 135255501365414) (lf 8412724221582542372950) (lf 135255501365414) (lf 135255501365414)) (node (lf 3211591) (lf 828743704692031500) (lf 3211591) (lf 3211591))) (node (node (lf 15436529831) (lf 14227767336) (lf 15436529831) (lf 15436529831)) (node (lf 1974473) (lf 8855491099955487916090) (lf 1974473) (lf 1974473)) (node (lf 15906726093) (lf 138000118751274) (lf 15906726093) (lf 15906726093)) (node (lf 3342703) (lf 855785095008075808) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112161730035853) (lf 6862963500321660567580) (lf 127555697705030) (lf 112161730035853)) (node (lf 1466515) (lf 8633995055385167888428) (lf 1466515) (lf 1466515)) (node (lf 123709622493385) (lf 8043735289215570313288) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007707) (lf 137999447310368) (lf 1007707) (lf 1007707))) (node (node (lf 12416458903) (lf 8412634117704157593628) (lf 12416458903) (lf 12416458903)) (node (lf 35738356211743) (lf 8265042165009354391606) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248821409) (lf 8634103159368411021388) (lf 17248821409) (lf 17248821409)) (node (lf 3244315) (lf 1130531062570352702) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 1035927976698888232) (lf 2214846491) (lf 2214846491)) (node (lf 12027736542807803314182) (lf 8265042167208377647162) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 136353804124246) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457357) (lf 7969786150348663422988) (lf 3457357) (lf 3457357))) (node (node (lf 90068884478223274941366282) (lf 1080987063388209192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 109964048269376) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913457) (lf 137997836697608) (lf 62129856913457) (lf 62129856913457)) (node (lf 3449251) (lf 101166881308708) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 104465953177636) (lf 286725)) (node (lf 129205167038635) (lf 1080989262411497512) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 8412634137495366893632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177961) (lf 1130484879725854732) (lf 16175177961) (lf 16175177961))) (node (node (lf 385041) (lf 7895981168451274506268) (lf 882809985267433534) (lf 385041)) (node (lf 12550824083) (lf 8043735273822407524396) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 9150539933640156676168) (lf 15101272265) (lf 15101272265)) (node (lf 1007725) (lf 96765278027812) (lf 1007725) (lf 1007725))) (node (node (lf 10805747849) (lf 112160655638556) (lf 10805747849) (lf 10805747849)) (node (lf 12886466742) (lf 7822338321638029361206) (lf 12886466742) (lf 12886466742)) (node (lf 6778806339) (lf 8855473095452583051340) (lf 6778806339) (lf 6778806339)) (node (lf 3440925) (lf 138004279394374) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 864793387331960872) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 109963645616186) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 125358956118106) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 8560172032700990390284) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 864785690750451723) (lf 7969786164642314584102) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 7822239236948668891180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990910679573217428) (lf 8265105220901695832128) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 811059) (lf 882782501033508876) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 8412535038512355262492) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 119858310889516) (lf 101717107957927) (lf 101717107957927)) (node (lf 137453652033690) (lf 9150593976835685220424) (lf 137453652033690) (lf 137453652033690)) (node (lf 17249018049) (lf 137999849930790) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 9150548916650155622428) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 116560447045686) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 59930162274341) (lf 8265123246295321624660) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260715) (lf 1044909887320260616) (lf 3260715) (lf 3260715))) (node (node (lf 123708011454621) (lf 1035933474257109032) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638143177) (lf 8855392020763685584954) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129425608) (lf 8855473106447699329120) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211615) (lf 6494001593950499291158) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 13690830859) (lf 792726997603581994) (lf 73735)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 1108004270019068054) (lf 9150593972437638709312) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958549) (lf 1130500273559961622) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 9150422815860589019164) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 9150638997438796218412) (lf 1581241) (lf 1581241)) (node (lf 14832853149) (lf 7896161338824648720460) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 855780694075883568) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 8855464061865049227292) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 8855446061760190873654) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 9150621005030519259220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 1044936277747367944) (lf 3277119) (lf 3277119))) (node (node (lf 55528088969221) (lf 1080976068271767592) (lf 55528088969221) (lf 55528088969221)) (node (lf 14832738501) (lf 8855446063959214129210) (lf 14832738501) (lf 14832738501)) (node (lf 7315742821) (lf 136354743648356) (lf 7315742821) (lf 7315742821)) (node (lf 3359079) (lf 972878684917268506) (lf 3359079) (lf 3359079)))) (node (node (node (lf 42333143965709) (lf 918820090991149084) (lf 8560262124484747264048) (lf 42333143965709)) (node (lf 132504104607917) (lf 8265042159511796252716) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900407449987498056) (lf 136352327729216) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1693419988264583256) (lf 137999044657178) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777031044682629126) (lf 7896107269240841109532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575931) (lf 7822284278442500816950) (lf 4362575931) (lf 4362575931)) (node (lf 53332555800609) (lf 8412697194487219961932) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178773) (lf 138003206307928) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397525) (lf 1035922479140667432) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 7896071256936496496698) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 123159664394326) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408201) (lf 828750301761896460) (lf 3408201) (lf 3408201))) (node (node (lf 57727649128487) (lf 1080981565829988392) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429390024) (lf 136351925076026) (lf 131956429390024) (lf 131956429390024)) (node (lf 15906676941) (lf 1130484879457419272) (lf 15906676941) (lf 15906676941)) (node (lf 3482023) (lf 87965896851488) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 12348932132) (lf 548875)) (node (lf 128655344107691) (lf 1080990361923141672) (lf 128655344107691) (lf 128655344107691)) (node (lf 48933972254741) (lf 9150503900445091135552) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175145137) (lf 76974068629516) (lf 16175145137) (lf 16175145137))) (node (node (lf 9961448981879765155846) (lf 8633850931400998748188) (lf 104459913445438) (lf 9961448981879765155846)) (node (lf 12349489300) (lf 8855392013067104190508) (lf 12349489300) (lf 12349489300)) (node (lf 1794139) (lf 8412679177889687191624) (lf 1794139) (lf 1794139)) (node (lf 892989) (lf 138001460477988) (lf 892989) (lf 892989))) (node (node (lf 14563844233) (lf 8412670146501176623132) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 8412634131997808754742) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 9150639015030982262860) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 138004279394378) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 963872580610506792) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 8412634134196832010298) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835916005) (lf 126458467762266) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408215) (lf 76973196525580) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 12214255627) (lf 882806693175001126) (lf 1409392645)) (node (lf 130304007577771) (lf 9150404810258172526636) (lf 130304007577771) (lf 130304007577771)) (node (lf 1761367) (lf 8855401031261475225664) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 137998105427980) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 8855446056262632734764) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869901) (lf 8855464086054305038408) (lf 6241869901) (lf 6241869901)) (node (lf 1157561459784024256) (lf 1130531060959739942) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85231410240267290920763402) (lf 8634058096983858167836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 8486466144289054965814) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 8412724220483030745172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522861) (lf 747672309632122888) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 918844280247222312) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 8412679170193105797178) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084363) (lf 128657893703776) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375457) (lf 855766397270605846) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 15033171979) (lf 855785096081817648) (lf 1122313)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 8855464081656258527296) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 137998776221718) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 7822284264148849655836) (lf 10537312389) (lf 10537312389)) (node (lf 34638710399003) (lf 136350985551916) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832804045) (lf 8486457149184428113996) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 972874284387729456) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 126454307012636) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 125356540198966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 128657088397396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440961) (lf 8560145008904202862600) (lf 3440961) (lf 3440961))) (node (node (lf 56628540137507) (lf 981901273039798312) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793800333) (lf 8634103149472806371386) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 9150666050922397696102) (lf 7584194637) (lf 7584194637)) (node (lf 3359083) (lf 8560172040397571784730) (lf 3359083) (lf 3359083)))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483658653724) (lf 104465953275966) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 9150485875051465343020) (lf 131954281685164) (lf 131954281685164)) (node (lf 14564384981) (lf 8265060189303468556360) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315186392) (lf 1130496975696117792) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 118209782145171) (lf 8855337961075482624028) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 8486367065097252634678) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098144) (lf 119860458373196) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211543) (lf 1130511271360757822) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 11543085096) (lf 121506840682637) (lf 121506840682637)) (node (lf 7822338331541218279556) (lf 8486367067296275890234) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243881) (lf 125358687682646) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162443) (lf 972854491231846412) (lf 3162443) (lf 3162443))) (node (node (lf 57727112224777) (lf 1035947767908483112) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704933395) (lf 8043681241621995257920) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929839) (lf 137997836386312) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473779) (lf 792724797103849508) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 1044942872669356068) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1117021358502264872) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 8265096213702441074752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 1130496974353940492) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 6863008536317934354460) (lf 8560262132181328658494) (lf 2214731785)) (node (lf 34638307680295) (lf 8412679162496524402732) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 8412697192288196706376) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056429) (lf 16845226020) (lf 2056429) (lf 2056429))) (node (node (lf 14564139169) (lf 9150539909450900865052) (lf 14564139169) (lf 14564139169)) (node (lf 1441187618913386528) (lf 112162400469046) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504007331) (lf 136353133035596) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 693629114103578632) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 1080966172666970152) (lf 53330676293661) (lf 53330676293661)) (node (lf 99135754527523827993837576) (lf 9150503897146556252218) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915977) (lf 131956025983066) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342681) (lf 693635711441780756) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 900825483422728203) (lf 101166210596902) (lf 4630814725)) (node (lf 129754184655018) (lf 7527109346167288709164) (lf 129754184655018) (lf 129754184655018)) (node (lf 52232641470535) (lf 8412697187890150195264) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 1130496974890811412) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 7822257242551085383708) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8855464070661142249516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 9150620998433449492552) (lf 6510321693) (lf 6510321693)) (node (lf 3252619) (lf 1130507971483648042) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 8412724189696705167388) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 8265123229802647207990) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040516) (lf 9150593983432754987092) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408183) (lf 765686708141637640) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 1080973869248479272) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519691862294538) (lf 117660227125306) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 109412288176133265261609034) (lf 8855473108646722584676) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490145) (lf 8560262110191096102934) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205152082650513412) (lf 15704342539) (lf 1044936280431722544) (lf 9740205152082650513412)) (node (lf 35737416605737) (lf 8412580083304722071596) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 8855473088855513284672) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 1130491477735243802) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 8412580074508629049372) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 7822257256844736544822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 116561923440716) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195149) (lf 1044931878828441648) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 131951865233436) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907840311491) (lf 9150639002936354357302) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108013067185963174) (lf 8634058128869695373398) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3547567) (lf 74774173237256) (lf 3547567) (lf 3547567))) (node (node (lf 12215181474) (lf 1053958868151468072) (lf 12215181474) (lf 12215181474)) (node (lf 1843405) (lf 8855473085556978401338) (lf 1843405) (lf 1843405)) (node (lf 7315497005) (lf 131957099724906) (lf 7315497005) (lf 7315497005)) (node (lf 3211631) (lf 765699902281170976) (lf 3211631) (lf 3211631)))) (node (node (node (lf 94568470126724) (lf 1116978477548240924) (lf 104465953570878) (lf 94568470126724)) (node (lf 1499315) (lf 8265060173910305767468) (lf 1499315) (lf 1499315)) (node (lf 136903762043081) (lf 9150503904843137646664) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058409375531192) (lf 882793496149786656) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12416376981) (lf 7896125283639350624284) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244527) (lf 7822320307239519846454) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821465) (lf 8855446073854818779212) (lf 17248821465) (lf 17248821465)) (node (lf 3326231) (lf 104461457145918) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489084556) (lf 963870381587218472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 105565599039546) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 9150639020528540401750) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375437) (lf 765688907433328652) (lf 3375437) (lf 3375437))) (node (node (lf 58827831877675) (lf 1026943867054456872) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 8633977051981774651456) (lf 14698586323) (lf 14698586323)) (node (lf 1648379043718676526) (lf 138001058430984) (lf 1648379043718676526) (lf 1648379043718676526)) (node (lf 3375481) (lf 1044926379994693668) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335443) (lf 136347495235595) (lf 127550731649060) (lf 1335443)) (node (lf 26941055082509) (lf 16643981352) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 8855392024062220468288) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 101164466003980) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 7822239228152575868956) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 117659287601196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584816600607743361050) (lf 119860189937736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1941725) (lf 101166210785318) (lf 1941725) (lf 1941725))) (node (node (lf 972878685320429716) (lf 8412679153700431380508) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 141300197744817) (lf 8412670160794827784246) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430972003) (lf 8634040113371674230868) (lf 59930430972003) (lf 59930430972003)) (node (lf 3309863) (lf 792708304429416456) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 954868679756480552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15638012101) (lf 8265096210403906191418) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 8855464099248444571744) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473755) (lf 855785094202769428) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 954868679756480523) (lf 91264431734822) (lf 10000375941)) (node (lf 3288719403) (lf 8412553061706957799468) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 8412724209487914467392) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 1130488178931875862) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 8412553052910864777244) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 8855473077860397006892) (lf 16711622839) (lf 16711622839)) (node (lf 105180088500219139439820828) (lf 128656283091016) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3449251) (lf 138000118562858) (lf 3449251) (lf 3449251))) (node (node (lf 119859250954395) (lf 9150593952646429409308) (lf 119859250954395) (lf 119859250954395)) (node (lf 55530505150531) (lf 119858981978166) (lf 55530505150531) (lf 55530505150531)) (node (lf 129757943210180) (lf 8855464092651374805076) (lf 129757943210180) (lf 129757943210180)) (node (lf 3391803) (lf 8560081958509419560968) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 963882476215304232) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601153092) (lf 9150566947541339553850) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 137454793089194) (lf 9150639028225121796196) (lf 137454793089194) (lf 137454793089194)) (node (lf 3424613) (lf 828753601236353050) (lf 3424613) (lf 3424613)))) (node (node (node (lf 221195) (lf 774704900767809564) (lf 96761989873712) (lf 221195)) (node (lf 62126769446953) (lf 9150449846254446313516) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 9150639008433912496192) (lf 66526426865737) (lf 66526426865737)) (node (lf 1117028512710705334) (lf 1130500273828397082) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295474325) (lf 9150449837458353291292) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 9150422830154240180278) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576312652513853470) (lf 8855401037858544992332) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3244303) (lf 138001461477438) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 918828887084204072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377215173) (lf 136351656640566) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255434215590) (lf 8486511197877514797142) (lf 135255434215590) (lf 135255434215590)) (node (lf 3227975) (lf 7010429357724455305228) (lf 3227975) (lf 3227975))) (node (node (lf 26940786663461) (lf 1008923970718318632) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101173961) (lf 9150639005135377612858) (lf 15101173961) (lf 15101173961)) (node (lf 15906726061) (lf 138001460928574) (lf 15906726061) (lf 15906726061)) (node (lf 3375473) (lf 972878685319921696) (lf 3375473) (lf 3375473)))) (node (node (node (lf 918828892453707908) (lf 7084324429206577840156) (lf 12348932166) (lf 918828892453707908)) (node (lf 12550856883) (lf 8855355984270085161004) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930389) (lf 8265096218100487585864) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007675) (lf 1130522264463933472) (lf 1007675) (lf 1007675))) (node (node (lf 14563942551) (lf 8486421093999130017820) (lf 14563942551) (lf 14563942551)) (node (lf 11732417495893935505438) (lf 8412616117599299239990) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1153045214430691488) (lf 8855464088253328293964) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277083) (lf 138001460871230) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 1053942375476805672) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504384708614) (lf 8412616119798322495546) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500738601) (lf 8634085152666482901082) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490125) (lf 855785093665898508) (lf 3490125) (lf 3490125))) (node (node (lf 90068884532267570048622602) (lf 1117015860944044072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 7822338327135587500096) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662171752) (lf 1130522262853320712) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473785) (lf 96761721258020) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286727) (lf 3375485) (lf 12348604452) (lf 286727)) (node (lf 129205167022243) (lf 1117018059967332392) (lf 129205167022243) (lf 129205167022243)) (node (lf 1744981) (lf 8486421113790339317824) (lf 1744981) (lf 1744981)) (node (lf 16175177905) (lf 1130488178260787212) (lf 16175177905) (lf 16175177905))) (node (node (lf 253963) (lf 8264916049926136627228) (lf 7969876249829001691198) (lf 253963)) (node (lf 12416606357) (lf 8265096202707324796972) (lf 12416606357) (lf 12416606357)) (node (lf 16711950553) (lf 116561655005256) (lf 16711950553) (lf 16711950553)) (node (lf 1007709) (lf 138000520839204) (lf 1007709) (lf 1007709))) (node (node (lf 12416458901) (lf 7896161312436369653788) (lf 12416458901) (lf 12416458901)) (node (lf 12819316918) (lf 7896125297933001785398) (lf 12819316918) (lf 12819316918)) (node (lf 7181492323) (lf 9150621000632472748108) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 16845226054) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 900822184887795752) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 7822338323837052616762) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 8634112174264247173210) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473749) (lf 76970780573708) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 792724800190939174) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 8264961094718503436332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972894631594852500) (lf 8412679173491640680512) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 679987) (lf 137998105133068) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 8486322014807327686684) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 123158724870216) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 137999849963558) (lf 17248952545) (lf 17248952545))) (node (node (lf 32437539397651) (lf 117658213859356) (lf 32437539397651) (lf 32437539397651)) (node (lf 1153027620231053472) (lf 8043744286519220420662) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 107598678076773038304280644) (lf 8634058127770183745620) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 74774172958728) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 1053947873035026472) (lf 15101075617) (lf 15101075617)) (node (lf 14564270217) (lf 9150539925943575281722) (lf 14564270217) (lf 14564270217)) (node (lf 1117024664621465800) (lf 126458870415456) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277151) (lf 828753600967917590) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 14227767307) (lf 7969786166841337839658) (lf 188423)) (node (lf 4228243499) (lf 102266124582956) (lf 4228243499) (lf 4228243499)) (node (lf 135254427492502) (lf 123158187999296) (lf 135254427492502) (lf 135254427492502)) (node (lf 8121147495) (lf 138001058545686) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 102265050841116) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 128654404042796) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 8043735291414593568844) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 1130507971886301232) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 125354795368476) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 9150593966940080570422) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 126458065109076) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 101164197462024) (lf 3350935) (lf 3350935))) (node (node (lf 10773096719422698307588) (lf 1117004865827602472) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906480325) (lf 9150593969139103825978) (lf 15906480325) (lf 15906480325)) (node (lf 7315742797) (lf 8855491124144743727206) (lf 7315742797) (lf 7315742797)) (node (lf 3408231) (lf 101165405290522) (lf 3408231) (lf 3408231)))) (node (node (node (lf 42334217805837) (lf 954848888546983964) (lf 1044931877956026416) (lf 42334217805837)) (node (lf 12886352044) (lf 8412616112101741101100) (lf 12886352044) (lf 12886352044)) (node (lf 123709622509781) (lf 7822338331533634011208) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988130267224) (lf 137999044821018) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10256777044239291965446) (lf 8043681221830785957916) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124077) (lf 7896071254737473241142) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457348696) (lf 8634058123372137234508) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195157) (lf 16845832286) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 1053936877918584872) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 8043645209526441345082) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498665) (lf 8634103164865969160278) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424585) (lf 7010483400919983849484) (lf 3424585) (lf 3424585))) (node (node (lf 57727112241161) (lf 1117010363385823272) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 7527172407557188288576) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 1130485978969063432) (lf 15906676909) (lf 15906676909)) (node (lf 3359091) (lf 87967239028768) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 882809985133166628) (lf 286739)) (node (lf 1053944578930204834) (lf 1117019159478976552) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 102762974726248130400632900) (lf 112163071557696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952497) (lf 137998104821772) (lf 17248952497) (lf 17248952497))) (node (node (lf 1140957193) (lf 8855211860285916020764) (lf 1044939574134489150) (lf 1140957193)) (node (lf 1458324) (lf 9150539918246993887276) (lf 1458324) (lf 1458324)) (node (lf 51133398278171) (lf 8634040106774604464200) (lf 51133398278171) (lf 51133398278171)) (node (lf 761917) (lf 16844898340) (lf 761917) (lf 761917))) (node (node (lf 14564139157) (lf 8486457122796149047324) (lf 14564139157) (lf 14564139157)) (node (lf 35738221944865) (lf 8486421108292781178934) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 128656551526476) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 16845226058) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1026922976333217832) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 8486421110491804434490) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608659657) (lf 8855491117547673960538) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424599) (lf 8560262104693537964044) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 1053944574500093959) (lf 101166210400294) (lf 2483134469)) (node (lf 130303739125901) (lf 100067101294636) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 9150548936441364922432) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 1130488178797658132) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 7084387479601361141788) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 9150611991234194735176) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 137999850258470) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 8855419025868775440412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570601027) (lf 8855401025763917086774) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304034852) (lf 8486511196778003169364) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178801) (lf 7969741112153366380552) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 954873077803057192) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 8634040099078023069754) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930565173291) (lf 9150666047623862812768) (lf 59930565173291) (lf 59930565173291)) (node (lf 3408225) (lf 7969849206241004863510) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926016521) (lf 15301640203) (lf 882806693846089776) (lf 40134926016521)) (node (lf 7449600047) (lf 7896071249239915102252) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 9150611986836148224064) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798647) (lf 1130522263792844822) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286293) (lf 7896071240443822080028) (lf 1286293) (lf 1286293)) (node (lf 34638576115739) (lf 7084387493895012302902) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 8634031101774372962380) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 972874284790382640) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025429) (lf 9150638988642703196188) (lf 33537051025429) (lf 33537051025429)) (node (lf 117111478853827) (lf 8855473083357955145782) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 9150666041026793046100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 8560172030501967134728) (lf 3473729) (lf 3473729))) (node (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 8855464078357723643962) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 131956831289446) (lf 7584194605) (lf 7584194605)) (node (lf 3391851) (lf 972862187813552154) (lf 3391851) (lf 3391851)))) (node (node (node (lf 95118293049477) (lf 1035913683047612444) (lf 972881985465417790) (lf 95118293049477)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 8412634141893413404744) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315186360) (lf 1130500274231050272) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117659959222418) (lf 9150485866255372320796) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094009373) (lf 9150449851752004452406) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 8412724216084984234060) (lf 15101305049) (lf 15101305049)) (node (lf 3227927) (lf 138001460543550) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 864791188308672552) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 8633941019886220738618) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 8855473100950141190230) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195211) (lf 828753600296828940) (lf 3195211) (lf 3195211))) (node (node (lf 57727649128457) (lf 1053962166686400552) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107619411) (lf 8265042170506912530496) (lf 6107619411) (lf 6107619411)) (node (lf 62129856897071) (lf 1130494775062216712) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506547) (lf 101166210138148) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 918820090991050763) (lf 4966629412) (lf 1204357)) (node (lf 26941055131661) (lf 15704342568) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400518164) (lf 8412670166292385923136) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 792710508083281932) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 7084369465202851627036) (lf 6308839494) (lf 3288473609)) (node (lf 30239992635415) (lf 8634040091381441675308) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 8634058121173113978952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056413) (lf 1130496976098770982) (lf 2056413) (lf 2056413))) (node (node (lf 14564139145) (lf 116558702215196) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 7896161326730020814902) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 8265105231896812109908) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 693629114372014088) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293649) (lf 1116994970222805032) (lf 53330676293649) (lf 53330676293649)) (node (lf 12101532535098123534344) (lf 112162668904506) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803301) (lf 136354072559706) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359067) (lf 828750302298767380) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 918839882200645639) (lf 1044936279760633894) (lf 9463472261)) (node (lf 1062946280693907596) (lf 7822257251347178405932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65427317907527) (lf 8634058116775067467840) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056371) (lf 792714906532446228) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 7896044218846057807900) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 126457259802696) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 138000118366250) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 8486511165991677591580) (lf 120409073885339) (lf 120409073885339)) (node (lf 124258908405955) (lf 8412697182392592056374) (lf 124258908405955) (lf 124258908405955)) (node (lf 129757943210210) (lf 123159530176596) (lf 129757943210210) (lf 129757943210210)) (node (lf 3424567) (lf 828759097586614280) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 1117002666804314152) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 8265123232001670463546) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609002) (lf 9150621013826612281444) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004101) (lf 16107044875) (lf 855780693606121520) (lf 13490004101)) (node (lf 62125695672361) (lf 8486367059599694495788) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 9150620994035402981440) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 137999044345882) (lf 16712130743) (lf 16712130743))) (node (node (lf 1745045) (lf 8486367050803601473564) (lf 1745045) (lf 1745045)) (node (lf 94905178115550791936065562) (lf 8043618185729653817398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001951) (lf 8043744298613848326220) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 138000521347120) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477261) (lf 136349911810076) (lf 33537319477261) (lf 33537319477261)) (node (lf 125908377182403) (lf 128655075131446) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558852821158) (lf 9150566962934502342742) (lf 127558852821158) (lf 127558852821158)) (node (lf 3195205) (lf 8560262102494514708488) (lf 3195205) (lf 3195205))) (node (node (lf 15436406946) (lf 1080980466318344232) (lf 15436406946) (lf 15436406946)) (node (lf 1974477) (lf 9150620990736868098106) (lf 1974477) (lf 1974477)) (node (lf 16175177963) (lf 136355146301546) (lf 16175177963) (lf 16175177963)) (node (lf 3285391) (lf 792721500045443104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112160656171140) (lf 10469310492) (lf 972885284000301124) (lf 112160656171140)) (node (lf 1532083) (lf 8412634126500250615852) (lf 1532083) (lf 1532083)) (node (lf 14564384969) (lf 112163608428616) (lf 14564384969) (lf 14564384969)) (node (lf 2056315) (lf 1130511269347491872) (lf 2056315) (lf 2056315))) (node (node (lf 14563860629) (lf 8043699236229295472668) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244511) (lf 7896107283534492270646) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272225) (lf 9150593979034708475980) (lf 15101272225) (lf 15101272225)) (node (lf 3162395) (lf 138001460740158) (lf 3162395) (lf 3162395))) (node (node (lf 990878240020267148) (lf 1008906378532012072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 7527172404258653405242) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 128657222615126) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391821) (lf 7969759128750899150860) (lf 3391821) (lf 3391821))) (node (node (lf 58827831861283) (lf 1035951066443415592) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 8855337980866691924032) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 1130507969201946632) (lf 1974385) (lf 1974385)) (node (lf 3408249) (lf 91266847391780) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597587) (lf 327687) (lf 828755801064947750) (lf 1597587)) (node (lf 59926672416805) (lf 6863008545114027376684) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307415701) (lf 9150539929242110165056) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007715) (lf 138001058463756) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 7896026204447548293148) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 8265123224305089069100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 137453719216338) (lf 8412724213885960978504) (lf 137453719216338) (lf 137453719216338)) (node (lf 140754267504860) (lf 101166210834470) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 972878684649324680) (lf 8486466129995403804700) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115288670369) (lf 8486457137089800208438) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139264581) (lf 8855401042256591503444) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522857) (lf 101164196855816) (lf 3522857) (lf 3522857))) (node (node (lf 10625756967207516225552) (lf 963875879145439272) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490495625) (lf 8412670162993851039802) (lf 13490495625) (lf 13490495625)) (node (lf 9150666052579048063176) (lf 9150612004428334268512) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490139) (lf 8560145015501272629268) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 963875879145439243) (lf 1044926379994955814) (lf 13221601413)) (node (lf 3288719399) (lf 8486340038001930223660) (lf 3288719399) (lf 3288719399)) (node (lf 135254427492562) (lf 8486511185782886891584) (lf 135254427492562) (lf 135254427492562)) (node (lf 1126035161941164210) (lf 1130491477466808342) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1243008891726479364) (lf 8486340029205837201436) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 9150620983040286703660) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 9150666034429723279432) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 138000118693930) (lf 3482023) (lf 3482023))) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042021443) (lf 8412724203990356328502) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 9150611997831264501844) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 792708308590264328) (lf 3440955) (lf 3440955))) (node (node (lf 1017911383730471075) (lf 1008918473160097832) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12249124504285601153036) (lf 119859250413626) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1126029664987136170) (lf 128658162139236) (lf 1126029664987136170) (lf 1126029664987136170)) (node (lf 3457381) (lf 765696604014723098) (lf 3457381) (lf 3457381)))) (node (node (node (lf 352267) (lf 819740897712603164) (lf 972874282441424944) (lf 352267)) (node (lf 91880723694654925561987088) (lf 105564659515436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769417) (lf 128655746220096) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 138001058578458) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 105563585773596) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 102266795671606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1576312102422495262) (lf 9150548943038434689100) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3260687) (lf 16845832262) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663781805736280076) (lf 954857684640038952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 7379562422871689527354) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 8634085150467459645526) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 828747003226963980) (lf 3260743) (lf 3260743))) (node (node (lf 22542605918217) (lf 1026938369496236072) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174915785) (lf 128655343566906) (lf 16174915785) (lf 16174915785)) (node (lf 16175177957) (lf 16845283422) (lf 16175177957) (lf 16175177957)) (node (lf 3408241) (lf 101165808074784) (lf 3408241) (lf 3408241)))) (node (node (node (lf 139275) (lf 7379472334386467536924) (lf 1044953873154637912) (lf 139275)) (node (lf 12282388643) (lf 9150503889449974857772) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 8412670170690432434248) (lf 15101272277) (lf 15101272277)) (node (lf 2056427) (lf 137999447474208) (lf 2056427) (lf 2056427))) (node (node (lf 12416376969) (lf 8633995046589074866204) (lf 12416376969) (lf 12416376969)) (node (lf 11732412989545260630046) (lf 8855337975369133785142) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 9150611993433217990732) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 972885279906660420) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 1080963973643681832) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 8633977048683239768122) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 9150593986731289870426) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342675) (lf 101164465897484) (lf 3342675) (lf 3342675))) (node (node (lf 90068884532267569981440010) (lf 15033172008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 137997836861448) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3506553) (lf 972874282441244708) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 118759604551716) (lf 155659)) (node (lf 102266125508770) (lf 15301640232) (lf 102266125508770) (lf 102266125508770)) (node (lf 51132995625029) (lf 8633995066380284166208) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952553) (lf 720652914447876108) (lf 17248952553) (lf 17248952553))) (node (node (lf 385035) (lf 8412490002516081475612) (lf 8560172060188781084734) (lf 385035)) (node (lf 1507506) (lf 8412670155297269645356) (lf 1507506) (lf 1507506)) (node (lf 16711885001) (lf 8043744296414825070664) (lf 16711885001) (lf 16711885001)) (node (lf 1007677) (lf 16845832228) (lf 1007677) (lf 1007677))) (node (node (lf 14563942549) (lf 8043735265026314502172) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 8043699250522946633782) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 126457528238156) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 138003205521482) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 918836583665713192) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 7896125300132025040954) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751456828358694338600) (lf 8855473103149164445786) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490133) (lf 972854491232157708) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 1008906378532012043) (lf 8560081975002093977638) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 8412535047308448284716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990909030104334484) (lf 8486466149786613104704) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111830139851395718072385586) (lf 972854493581082636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 8855256896282189807644) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 8486511174787770613804) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321755) (lf 8486529204579442917448) (lf 6510321755) (lf 6510321755)) (node (lf 17248952513) (lf 1130522264866586662) (lf 17248952513) (lf 17248952513))) (node (node (lf 50029725442067) (lf 8265123215508996046876) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027619828400288) (lf 8265105215404137693238) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 107598678076773038304280612) (lf 9150566961834990714964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 6494001586253917896712) (lf 3391789) (lf 3391789))) (node (node (lf 123158188531868) (lf 1116998268757737512) (lf 123158188531868) (lf 123158188531868)) (node (lf 15638012041) (lf 116560715481146) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621449416) (lf 8855491120846208843872) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3318163) (lf 828759098526138390) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 14362001419) (lf 93463454990378) (lf 319495)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 7449468971) (lf 7449468971)) (node (lf 135254360342678) (lf 8486529200181396406336) (lf 135254360342678) (lf 135254360342678)) (node (lf 8121147479) (lf 1130507970141470742) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 7379562406379015110684) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 9150666019036560490540) (lf 2039993) (lf 2039993)) (node (lf 15101305037) (lf 8265096220299510841420) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 138000521019440) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477275) (lf 8855473069064303984668) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505150469) (lf 123157516910646) (lf 55530505150469) (lf 55530505150469)) (node (lf 65428391780391) (lf 8855491114249139077204) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375425) (lf 7231979435594699227144) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 13690830888) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 123157785346106) (lf 13758931085) (lf 13758931085)) (node (lf 7315742765) (lf 9150639029324633423974) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 8560145018799807512602) (lf 3457383) (lf 3457383)))) (node (node (node (lf 80999653353768227677749252) (lf 963856087935942684) (lf 882809992917844030) (lf 80999653353768227677749252)) (node (lf 16107577516) (lf 8633977040986658373676) (lf 16107577516) (lf 16107577516)) (node (lf 119311441764553) (lf 7896125307828606435400) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956185305) (lf 137999044952090) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642899) (lf 8265042150715703230492) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 8265006136212335362102) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600517664) (lf 8855419052257054507084) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227925) (lf 127555697860712) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 1080958476085461032) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 8265006138411358617658) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 8855464093750886432854) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457353) (lf 855760899175383052) (lf 3457353) (lf 3457353))) (node (node (lf 26940786647049) (lf 14362001448) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 7822320312737077985344) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 1130488177992351752) (lf 15906480301) (lf 15906480301)) (node (lf 3391859) (lf 87968312770592) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 972881979022753828) (lf 548883)) (node (lf 128655344099490) (lf 15435874344) (lf 128655344099490) (lf 128655344099490)) (node (lf 102762974726248130400632852) (lf 7896161332227578953792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011597586608) (lf 747674512212148236) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214731789) (lf 9150359765465805717532) (lf 972881979022852158) (lf 2214731789)) (node (lf 1507476) (lf 116559775957036) (lf 1507476) (lf 1507476)) (node (lf 51133398212635) (lf 9150548940839411433544) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020074998952721350716) (lf 16844931108) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12416458889) (lf 8634031075386093895708) (lf 12416458889) (lf 12416458889)) (node (lf 1441187619047702576) (lf 8855355989767643299894) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15772475619) (lf 9150666036628746534988) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 16845226078) (lf 3277089) (lf 3277089))) (node (node (lf 53328528793629) (lf 1035930175722176552) (lf 53328528793629) (lf 53328528793629)) (node (lf 57730333745161) (lf 8633995063081749282874) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 9150639022727563657306) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178841) (lf 828747003763834900) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 101166210433062) (lf 4630618117)) (node (lf 130304007577741) (lf 7084387488397454164012) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 117660629778496) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 1130491477332590612) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 7379535384781250838556) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 125357748158536) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 1130500274902138922) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 9150566931048665137180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 9150548930943806783542) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 8634085149367948017748) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211569) (lf 8560036922513145774088) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 1026930672914726952) (lf 2886000675) (lf 2886000675)) (node (lf 12175256454401242972170) (lf 8855401027962940342330) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 61030076801099) (lf 131956428636256) (lf 61030076801099) (lf 61030076801099)) (node (lf 3440993) (lf 855766398881218582) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061023700435124228) (lf 15435874315) (lf 101166881488944) (lf 9740061023700435124228)) (node (lf 1450033) (lf 8043645201829859950636) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 125357211287616) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 137998776385558) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 8043645193033766928412) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 7379535399074901999670) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 8855392030659290234956) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 1130522265537675312) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 128653330300956) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907571876035) (lf 9150620988537844842550) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214755541699262988326) (lf 131955623329876) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506497) (lf 74771757318152) (lf 3506497) (lf 3506497))) (node (node (lf 88859811084653856798556166) (lf 1026937269984591912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097415308) (lf 125356808634426) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315693645) (lf 136354877866086) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 828753601639006240) (lf 3441003) (lf 3441003)))) (node (node (node (lf 112711552835717) (lf 1053928081825529884) (lf 104465953439806) (lf 112711552835717)) (node (lf 3959873587) (lf 7822338316140471222316) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 8633995070778330677320) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315055288) (lf 138001058627616) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805764245) (lf 109961632350236) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 8486511192379956658252) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 138001460576318) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 918834384642424872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670170696942895236) (lf 8855301948771138011194) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 9150621006130030886998) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244363) (lf 7010510422517748121612) (lf 3244363) (lf 3244363))) (node (node (lf 10920940892388331929636) (lf 1117012562409111592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 102157552558725185994768402) (lf 8412616123096857378880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 61030076833839) (lf 1130496974085505032) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539315) (lf 91264163037220) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335429) (lf 954848888546885639) (lf 6308806692) (lf 1335429)) (node (lf 59926672416811) (lf 1117024657037197352) (lf 59926672416811) (lf 59926672416811)) (node (lf 117112149942421) (lf 8486457142587358347328) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007735) (lf 792710508485935116) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 7379517370382741323804) (lf 7382581318) (lf 3288604689)) (node (lf 34638307581975) (lf 8855401020266358947884) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 8855419050058031251528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105581) (lf 792724802137096230) (lf 2105581) (lf 2105581))) (node (node (lf 828750302433935496) (lf 8043744272225569259548) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389089) (lf 8043735279319965663286) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 8412679184486756958292) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 720650711867850760) (lf 3227943) (lf 3227943))) (node (node (lf 10625612834976808796176) (lf 12482723880) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12101532535098123517960) (lf 7896161328929044070458) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789388489) (lf 8486529217773582450784) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391835) (lf 7010483405318030360596) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 918839882200645643) (lf 101166210727974) (lf 10000343173)) (node (lf 129753983303820) (lf 7896044227642150830124) (lf 129753983303820) (lf 129753983303820)) (node (lf 52232641372183) (lf 9150566950839874437184) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 1130507970007253012) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 8043618171436002656284) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 125355869110316) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 8855491107652069310536) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 138000118399018) (lf 3318163) (lf 3318163))) (node (node (lf 102265051635858) (lf 8634085118581622439964) (lf 102265051635858) (lf 102265051635858)) (node (lf 1613893) (lf 8486484158687564480566) (lf 1613893) (lf 1613893)) (node (lf 127558718603460) (lf 8486529211176512684116) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522871) (lf 7010555456314998652936) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 13422362664) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 8634058113476532584506) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 126459138850916) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375461) (lf 7010483408616565243930) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13422895236) (lf 16643981319) (lf 882802288686039088) (lf 13422895236)) (node (lf 62126769446957) (lf 8633941012189639344172) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332425) (lf 126456722931776) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 1130494776270176282) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 8633941003393546321948) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 8264979114614571089974) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756520478) (lf 8265105227498765598796) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3162383) (lf 104465953628222) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521677) (lf 837764092583575592) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111747322053) (lf 9150666024534118629430) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108013067185963174) (lf 119861129461846) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162439) (lf 1044909887723470856) (lf 3162439) (lf 3162439))) (node (node (lf 126456052375714) (lf 1117009263874179112) (lf 126456052375714) (lf 126456052375714)) (node (lf 1843401) (lf 126456320278586) (lf 1843401) (lf 1843401)) (node (lf 15906726117) (lf 136355548954736) (lf 15906726117) (lf 15906726117)) (node (lf 3309935) (lf 7969786161343779700768) (lf 3309935) (lf 3309935)))) (node (node (node (lf 112161729912964) (lf 6715389547731715719196) (lf 1044942878038360132) (lf 112161729912964)) (node (lf 1466531) (lf 8486421102795223040044) (lf 1466531) (lf 1466531)) (node (lf 16711885015) (lf 7896161336625625464904) (lf 16711885015) (lf 16711885015)) (node (lf 1007723) (lf 137999447277600) (lf 1007723) (lf 1007723))) (node (node (lf 10805764233) (lf 8265060165114212745244) (lf 10805764233) (lf 10805764233)) (node (lf 35738356211759) (lf 8043681236124437119030) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345441441) (lf 123158993305676) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195163) (lf 1044939575409836094) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489035404) (lf 1026920777309929512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027664485213765386246) (lf 7822320309438543102010) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227497) (lf 9150666042126304673878) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440973) (lf 792710505197600780) (lf 3440973) (lf 3440973))) (node (node (lf 90067113590792198824411146) (lf 1053965465221333032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 9150485886046581620800) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 137997836664840) (lf 62129856946225) (lf 62129856946225)) (node (lf 3424633) (lf 972870983906312228) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597603) (lf 327691) (lf 828759099599880230) (lf 1597603)) (node (lf 33538393350157) (lf 7084369473998944649260) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510330671253) (lf 116561118134336) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007699) (lf 855760903269236748) (lf 1007699) (lf 1007699))) (node (node (lf 5570207763) (lf 8043600157037493141532) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 8634058105779951190060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 137453719216282) (lf 8486511190180933402696) (lf 137453719216282) (lf 137453719216282)) (node (lf 17249018097) (lf 138001058676774) (lf 17249018097) (lf 17249018097))) (node (node (lf 972878685320429704) (lf 8634040082585348653084) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 141300197630113) (lf 8855392018564662329398) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930162520133) (lf 9150548947436481200212) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195179) (lf 855758700152127496) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 1008911876090232872) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 8486457139288823463994) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465828) (lf 125359358771296) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3539291) (lf 720658408449245206) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 4228259887) (lf 8633913990591875072044) (lf 4228259887) (lf 4228259887)) (node (lf 118761685926038) (lf 8634085138372831739968) (lf 118761685926038) (lf 118761685926038)) (node (lf 991349) (lf 1130494776001740822) (lf 991349) (lf 991349))) (node (node (lf 10182981046450943836164) (lf 8633913981795782049820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 126455380754476) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 131954818023496) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 101166881873968) (lf 3514795) (lf 3514795))) (node (node (lf 119859250946194) (lf 8486529180390187106332) (lf 119859250946194) (lf 119859250946194)) (node (lf 46734412161093) (lf 8486511180285328752694) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 125358553464916) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 855785093397463048) (lf 3506491) (lf 3506491))) (node (node (lf 55528088969251) (lf 1026932871938015272) (lf 55528088969251) (lf 55528088969251)) (node (lf 100344827939107644646129676) (lf 8412724206189379584058) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 9150666049822886068324) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 792718201510559770) (lf 3506533) (lf 3506533)))) (node (node (node (lf 614411) (lf 837755296490520604) (lf 96763332050992) (lf 614411)) (node (lf 91882494582086001678942224) (lf 7527172396562072010796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691792317210438565960) (lf 9150666030031676768320) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13872496543863466164312) (lf 1130507970409906202) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 7527172387765978988572) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 7379562420672666271798) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 117661435084876) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 16845832266) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663780156267462668) (lf 963864884028997672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 7527136375461634375738) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 8855446079352376918102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293511) (lf 7010456379322219577356) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241189) (lf 1035945568885194792) (lf 57727112241189) (lf 57727112241189)) (node (lf 16175079629) (lf 9150666026733141884986) (lf 16175079629) (lf 16175079629)) (node (lf 16175177933) (lf 630578722877046792) (lf 16175177933) (lf 16175177933)) (node (lf 3441009) (lf 8560145022098342395936) (lf 3441009) (lf 3441009)))) (node (node (node (lf 139271) (lf 7527046286976412385308) (lf 118759604731992) (lf 139271)) (node (lf 12282388627) (lf 112161729380396) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 8486457146985404858440) (lf 14564368585) (lf 14564368585)) (node (lf 2056411) (lf 137999447605280) (lf 2056411) (lf 2056411))) (node (node (lf 14563860617) (lf 8855355975473992138780) (lf 14563860617) (lf 14563860617)) (node (lf 105565935583414) (lf 9150485880549023481910) (lf 105565935583414) (lf 105565935583414)) (node (lf 6913040483) (lf 125358016593996) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 16844931142) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 1116992771199516712) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 8855337977568157040698) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 123159932829786) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375445) (lf 7969849200743446724620) (lf 3375445) (lf 3375445))) (node (node (lf 102815948431523) (lf 1035953265466703912) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 8043699256020504772672) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792662171696) (lf 1130531058946473992) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3539321) (lf 1044931877552914468) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p35464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3848b9870ca37f1f543914ddb8d2a18a4348867d0c66376a8dec739057239728ddc3191cb546e63fb874aa36f19848d9c68f0fea202440347398e7246c631a828ca35b18a4319844701f610f28d0c015006a05dc09e47399c121ce48ce91a1058639728d1c6910206042419146bf8d7e1e1a8c7c7af09cd1ce639c90cc9bb71384217844109f63572153c2a71d311e5e16182868e8f20243cb47398e7219f462e82c30c6a468a39cd1ad0cea1a0418382e305fe376c76d918f04de0b4c39c873d10261fe43a387f30e6a46c416391b2a36b096c18751b38cfa37528d8c6490cc20a6c0f1830ea35f45cc39051ad8cfa2852891c7391026448a3fbc7f90fed46ae36f808aa353397c89f8e46a34f44fc72e478190121e028d2c0cd0511468e1448e091cb94676183919d2199468633e8681233a2db28cfc3151cb9467633e918f05e23172361c30f0d861ce28cdc5612181466633f86810156059c09e46e58dca200c36350cba19625aa8cace590b62398a865d1671c263a7c0ed8e869c5f432c6f34e2d847608f474a4e09815644aa701ce091c5a380c0a18e049c5b05440a28e2c9c1338bc729814b1c11455e73c817b1c951cbe3978e3b02f238f28a4ce6b02f205ec72c913f1c8139a604591570e3d384e34082b9229138367348e0d1c254576340867d0416083c10881a922b946363f88716a2ef0384720513d812a02446f04e8183b607846f54e69843608547404e318e1a1b263f886c88d67011c0f0918c854f451412091670d0246548bb86b3227e0a9c89e8e5705fe39a4183817901fa03cc6f68e310086050c89846b3a2ce45dc8ca8e3f0d66062475451778d0219f402d805d1cae45dc74a5195812e466473446b3a2ce38fc02291450482022c36d86b30dda465402280e31d5210dc7515199812a043c6f65195813202848ca519790261ce2781c5410a923c0a8cad12b1cad464e29f8dc4a323025c04a8de88e5f05ec0c08e5284bf1c7c397825e9c1b084c706518f8cfa2d528c6c025009d453e34086350c52453c1598304a3173a942a48efe8da7200c3695133a266097a861c6270d1e430c3f2517b80ba011c0d7917b03f21c548c4c8030e3d45be8b78716a30f011c8bd51858dae20043685183806a01ca8c0c695006a00dc0ba517f8db6022a8bec7f10eb545ee0d781cea2f30cbc21b837aa2ef44ac8bac01b041d39b68ad8e6c8003013c00080e08e5f200c39751738fe21bb28b8c6ed22df1fc436d516d809239228b5c05b00ba3962374c8010dd145a63ea86faa2cf18d48b282a5050d45963408304a2c71a0433e91618366083a8afc7570e114396148830721c9457611e80470d02022c89a86db060e1acc17f8717052207328adc16522a1439612e90e503991bde40186f6a2b31a4c11c475790021d5a8abc8030db10c663408319060145563848198a2a7025c898c197011644c438451518d0219fc09d46ad8d5a1b14027514f8d020c5c18047198dde1f5438c514d81c2013c8a5c6e910021b128a4c2c305fd451e40186e4a28b45141618ee8a28b1a0417f82b91dd1450e340867d04151ade35b871a8f9b20243e651418e36022c35b86dea27f1a0433f9136a27b1a04153831705fd44ee36a86e78d661b9c05e5139835e073289bc0af027d44d612e913381161cb4898c8010dad1f8615d866c8d7b1af43f0512f8d2618c401c8538a25b00e4864512b8d0244a633f813ea24f11742bf90ec8e6f0d5c26584208d831b0439b512588d219ba0dbc1b5036e18f235fc6bf0ff9448e3a38310a24319142b6865ea23f04a40ad50f1a1e21ce235dc7f70d761d2c187511d849e0c3a885c273051113a634784e92216201a88dc65522330aec33750ef8d3e43ba361c6c30e8d44061f884692201445e066910ea22b0fc4881511386220a74888c7470e63204c398510f84ea44361638288a21720243d6510983260c42883c0cf02e144161f8846b22071334880c0cf084543fe1fc846b097e035421150fd84ea0b0c06a82888cc718fc33150fb89821a7287cc65308ee1a8c162866e8fd31fa431347838ff21e0a3cac79510261bfa87bc79d0f6a1cfa87ac77f21e7204c3ca50f190261fca877c58f0cd51e264098788a1db197c875c4e50f5f1fdc3fc87aea1d3190c22683e70819439e00a801d06d5439638988010e590b8634082e0a1c71d74870c7d50ddd437e13a8286a1bb190429690db8d1e1eec3fc880aa1b318ac31b8440a1af1a8c33950d58ca219c2869c68117c543461d38056a19f179c34e50cd8cfa1a045ee43a18742015a222c31d04d110fe222862d087d13e627c84f10d39432e6fc84911bf943261ce8056a18f1a3c187880710121d22862c4cf0d39430e4098804a18318fc3308527217f1fd43dcc8090f7142f611190bb8d1e1ca43f1880ca173179c85bc4c70d3942d633c84ab075a126a859c6a10582357e242866e9a3b3474698844f1abd347622984591a3942c631f86490cc542be85782e305d62302857c8d905ce2dba856cc1b05d22a2a855c2eb05da2962854c8d905d22232853c3f507ee0082852c5cd04ae1802851c67b04de0bc417182d0a143129c33c84d107da125284fd09f08a611545f6509f97d21174611509da13a2bd422e8b26a13b114c22a8af8a137095c2e6822283df07240f7465f8c7e197a84cc3750721) (ReplayFast.packedGroup 6 0x6c612591630d0206c4737830505220ab402d80431d6a3c14123808b0db61fc43768e109cdf06c41259163024e392675a81fda4423bb20d8c1fd04961a0418282ad22c6049c8a28e6f036218a431984471c9139be0fe824b0d020c141569163024e016c0218e41048e392c0458ddd0a8e1b62724c67f242507f6125916300b6010c0fe921701161b64401876d0496458c71441fd8496458c093805b0086485c04586d910061db40fe8eb3086b3bec6ee8eee83fb016c021808b024e19fc340921f0dba1f543d286d910061db41259163024e016c33f86750cfa1a040fe8dd9086713745de8d9109b210d42198eb7059a0b2c2d785ab065e0ebc25890c29c53049c02d8f0f1d7637747844e11a3ae39226eec32f241106c60d88eba8e8719fc6ab472f8cfe1a045de471b886e038a38bc183030a3bd2356c1272441092e24783190d5a123c3408301062a092c76e47138d020c0418a83191cdd092e24791450d020c0418a8e9f091e1a04182829106020c5402d80430496152438981dd1d0d1c4e8b7808a8d5b06140bc8e7c891f1ab475081270cfe18c4314848f1dd91b7e14b8b3a8da3051490346ada3f215140c1805b0086022c36e87d50f4a049c33f86310c52156c3568ea91d5a13746c5842d06ea14fc7538c9b07463aaa356c1270cfe0eac0c1805b0086022c093867f0d02487c0fe45f78eb2151e401876c8a8b049c33f8ea31d1a07744f844939d2a478c708448f9df6156c1d5c5491b150c2671091e31d650bf6045917101c50bee091868102f21cbc73882ad06090a660f08a0e852739e48e08e4a84c33af48f18e2a84bb38c40ce421d808615240ee914083fb1b5c40086c51d7a458c75691eb1d25074611f82491d3106c6787821d048e016c02181af03a215248a081e11da1049e3568f0f1e12049c0498095011a39f47688e2906323bd48f181b0839b3aa478786310c5219f43408f010ab615245e841278d5a3c3c78481271dea073475d85b103fa08768b38ea883fb1ab433e81d11da2078450a41d18d0248a418041cd80b6010c33e868122c6450c754820f060a0c04108824b03520a441838e9103ba073438d87130f4e200436f872d011609740bc8ed1063239f2093c6ad1e1e049c8b181b1a40a3aea093c6ad1e1e016c0c18043049a022c36c88030e3e3aa40938ebb0b620b3c0d781fc824f1ab47548f0f00b6060c021824d01161b743ea8743091e124c6ee8675024e3b440f081d10bee06c417e82fb219a0a6414983090b5e430a0d8c5f700b6060c12682cd059606c42a3854521850746126808b0db61fc438b86d710021cb46ee86750cfa1a0413091330612084410681a92282073474885470a8a0a4c10e90c2824f1b6440186af0dae200436886ad00b6010c33e868123c6082c1078e29042206a401181d100ce0eac0938012854f0a9c74f4efba28a3bea0e8c02300d506c604586df0f4e1f5c36d87f10e2e45040e885f303620a642fb90c28d5b124478686ad1d6e091c0c2805b008644e40458093012a39e476483191dde0b3c7858269063a3b7a785ceff0d02182c8e68f0b0a7e2f5a89cc4911e1a1ab475b8247030a010c34086db0fe21bb438b920f1dde0c1418082912272489c752520f8dbe1e9c3eb86dd0faa1d0c77f8f0d048e061416782fb241e0c1c9178ec9061648ac73c522f9dfe3c3413485f50c1617cc29f8f0aa45b3c3431886290d0248b2356c4910d5a02540468ec923c63892916c55b23162f5a89cc0432272078476f83151d9148ae07c8ede8d5b1244786818500b6010c8b18ea504963a3c04581dd004e1ab2914c3151dc9489e15691d72435386604a808d1c31489610990caa4473c3c21b8e509aa718cc31484470cfe19f477a8e471df610dc90c8d52a42b18cc31484470cfe4852907d20f1e1104be7248eb51dda0284167812ea44319fc340921f859e2ef290ec6e101154816167867d0d02481290dce4f0922392a90bc6cd242d48662d88eeea42f3acc1238efaa42b390475d9213886e355a908c04301c5483e3198629088e19fc3408bbd1766124421b8e4aa41b4714905d1951ccd48262d883b2a40f19fc24889308d9b091436652058b622f72901c2cf16e548061a98538a3ff095412b89a8a3fb1b5c04551fb9d0a08fc75946ad8d5a1b5a8fcd1f90496093475051f99d5a092477d51f7861630e28fac491187147ce33f8eb70922362a8a0d141039d47c606d84268fcf20243f38626a3df1fc437691d6a3d319fc34091e905e22ef28f6c67f187147ae02181dd004e013a000c09303c208f4000514d80ba017c75b4e85848a08ec76246cd849a3af2006c30b04c1000e0ee8e848003010c00087a70e36073400680032299000602186cd0de200028b7d16f03a147a633f8b3aa3cf182c13451e5a2e61be28ced19d16d91d863a28760a3c719f43408229041546168c2808aa3c31b6404551df8dca02f28eeceaf059e3b128edd1b90625476671881968dab1b2436a51d7814203820fbc2cf03ed475625383ed09a2125a8e9c68106014746895801b227e18d43148319056a47340ea51cf80ba07da8e6c6310c5215428e5c2e904a60c4a8e2d1bd0e7219fc31a8681238a04ec0b182b905114726349867d0d02471e1078236a38b1ce48de804b0572470e89f8e09022d1cee404873aa383010c049817b032e)) (q (ReplayFast.packedGroup 6 0x467214cc0030cfe37b46f28e2f0dbd092e00186951c5e37f46f492211bde478c0b986d11bc106c60848170824f049c7338e571cbe18d431886290ab639842a481b1056a10cc71d41b1824e000c6f380fd1cb9049e09381f104960c24745802d1d42011c77d8eef00b61a0433e820f03523bb419785490362391c05080130d5e200c3ac91791de906c60018df5024e1a0433e81b1041d0a4e2a08dcc849718d43148319056a18c42ad824b1d4a392c786918b0865092e34081270cfa083c8f182990c5218c42ad824b0c660c642238635056a005c34a867f0cea1a441d58293054e015c86491a307ae0f441d2842102ea1cbc33582cd059636446c58d571afe33ac6ca89311a52191428284b30b8a18fc1f390c2875718a4318855b0cfe0eac7568ea31d523aac248853f166d0eae3198629088e19fc1d58b37164a3c0c9118f04875712447878f0316a10c6634081270cfa083c0d882998c5218c42ad80030cfe37b47008df71c5e0eaa0d8c01b0c6a18a431980fd055e06c4076406ba30a01aa149c49124360a5c7544127824e073690591bc824f049c0e68eef059e48b20e6c2931dea3c3c16785b103990a4e2489221053210d2125c60b074e16848978056836303fc21e41279cb218c43148eb509263aec2ad91f281133b7c040c4911dc9000e09383190cfe19f43408089027e006c1078089227e06c40938003238a4514356844522b6456486580810b62085471240818cfe1a0409f809922a2050470481b1049602047198293004a477a222c24b000647148a485b122ad02260d8824b010202240938003008619f43408e571cb607842479143041e0844180830503524392125c12704960c663408305054a0c048b18691091e454418c819f064d0c66247812700960c648e1424b824e18d4314824b0a8a44fc22291d322ca0c541594545812a024c09380032376394a125c1270cfe18d4314867d0d021b6c1808305060e0a44389913f22a204fc8a782b30282006c04c8315041e092c2a247138d02049c18080031cae08f48cf8e5a8db71c4c33f8681027e026400d9151028244fc09380430cfa0c04182914f041e0c1c148854500ba022c36b86db10021fc438486ed032e038471e47138362000c72d8e5703c2000c731805f024e457424741b1824e000c31a86290d020c041828315234e0aca093c1b11dde000c0d891c5024e3a848b186b39d660a662d88efa824f000c0d891a9024e062477a4127824e06c476280031cbe19fc340813f015638dc22286b30d8a200436b823d00be010c04541b185323bfc0d88299000647148b18f050b623ad20d8c003009a47e409382990362000c7304299824e000c8e2829922c6123c89f84450eb61b34247867f0d0204fc04c913f00064714021876d00be022c36d87f10dda1c4c38d85b12446038a38dc0430e363aea389c7131ca11db60218eb71c963c2402e843705f91ab67648eaf0b623b5214cc003009a049c8fc8299036319fc340813f0132006c89f84450cfa1a0410781b0853318a4318855b0006399c72b854900060a6472d4445812602547368e18852719fc340813f01563abc71986b31d29087674291fb1d5d049e00191c5043a3bec90c8127043b08748b1848f227e19fc340813f0036075404c9151028218d431886290aa2074c14882b100064714305844504d20c1c2a286ad0b620a4a356ce51238239fa2a2ce41238239aa247c0032419087600191c50cfe19f4340821d1e0a398409f801b041e3ad42d88efe843b000c02691f9238a19fc31a86290cfa1a0410e913f027e0ad400d8099041e06c4049808d091e15142d88e7922b63892247c6290c62156c249848e843b000c8e2867d0d02399c72b8e63232a017c8f1820f1caa38140d4808d043906c600191c5008606c402e808b0db61fc4376876d0b623a943568e4a8edb010c72886ad1d5906c602181b11d2a390402f8297011645c48bb475b830e394472587138b623902356c29701c1151673f915b1c55124e75e85491d29123e74a8e4108670a5c5a842618eae1b12093c0030cfe19f43408e5f024e3aca0d8c0030cfe19f43408e631d6e049e8ba813e809b061c0c58e4f227e3992001c12703620254026826100063b1a130c04d0362024c389404d84c2049c33f867d08663bec77785b113da016c09381b104c210cc77d8eed1dde37743b787f10eb6024c6a9832f1dea39c4021804d06ee03ec2168ef0886b3a8477d867f0c6218a433e855b1dda15246c244338d5a098217dc0f90569098609381b1012a098475791631c223b1a130c1270362024c13091631cd6392490a8ebb0cfe46b407d8d57085a3ae2130c1b1011a124c13081270cfe18c4314855b07561512153d1e923d907f618591ec836306c409382fb03fa459c153867f13e107f6093843303fa10cc38b805b00860bec0d8848f22c647ec04586d910061db409384350d5a10ce2479163024e392424791631bb23acc75e871700b6010c17d81b123f6022c36e87d50f4a1b64401876d024e19fc33a867d0d0210cc71442fb83620bec7098ec08007459c74c8ed50cfe18c431485490ab6000c4f542fb83623b1c0d881271c22458c17d42a783c20a9a708c6290c62156c33f8e9907563b5217dc67f0d0247745de42ad8ec20dda125ce2d04863a620d8c24b0362060c17d83190e2d) (ReplayFast.packedGroup 6 0xdf47758eed01160cac21882ad0dc105f603f800d000605f46fc8ec91cf2042404b830b022a3c1c89f8e4b1c72026c0228e7922ae45440a081970e1a1fc437680e3085e3c220bec07f025e458c10e800d039a0454006807f22c608740e6817d030e01140d8867f0d0204fc04c805706fa07f412280e30dde1f543ae90c91cea39dc1958376848b39ec2178e7c83fb00348a8814100fe458c10e817d030e011402f81fd012e0c2c89841fd801a01fc8b1913f1d9e1ab46ed8ed082fb017c03f9163043a003489f916d02f9073689f80031be246446f28de9030e0c2c001913f1bca011402f9151028244c2097c00d227e048c001812f235237d40d88109022a1a5431984231de238dc75080031bea18c4314805721920e9c7758ef91dda155c221840b0a8610c468c412f801a01fc89f86350c520ad43488325039a04ba0bed13f1c7a390c0be80970616022c36b88010e12067472684e11c9d04be89f80031bda37c46f28de9052e0c2c740896c80ff01fc006913f0cfe18d43148681025e04fc00d81d305620c748f391d0825f01fc8b1800d227e048c31a86290d221a4c0fe83230562099439c81d3046e04bc00b91990237015c1d2811a83fb01fc00682b903f7074c0dec01b225504be03f9163025d01fe006867f0d0204fc00d807f0cfa1a04107407f801a01fc89f86350c520ad48a8816302461ce431a81bd0511049e09382a68113022472241f7800637ca0dec10f025f000c6fc8def0b62380203fc00d00fe3bbc0018df50d2a19fc33e8681025e478c107801b027a05dc0848eda825f048c89f86350c520ad4359873880ff003489f86350c520ad403f81b102461ce434a867f0cfa1a0402b81bd23c6083c00d813d02ee468c08482a704d20f7409741bd801a44fc31a8629056a01fc0d880570c6218cc0fb81bd21920e9408d8335015600820d8c037036107de03f8635039b042414641b18d2a19fc34091a0825f3b7c1d68e4501122c4a093c3ad1625022614b8e9e810301140238e3e80ff048c39c913f000619fc6f68df91bd23794023824900be05f414b8e010b6237bc8a191e3042237ac6f0808f005a01ac1d68b3a801b00348b181cd01023b6c040829300fd020603f81270102043c07b86350c520ac404482a6810301fc09380810865049e00691630631020603f86350c52049c0fb80f7021e0ac4774808105323b7a040c07f024e07dc0878edf001a01fc8b1812703ee18d43148693025e08dc01a80f7021e0ac40e981a9033e01d41da8080825f18d4314826704ca04bc18e80170362074a0fbc0031bf24814700412f863a18d431480f70562076424791cc810301fc0878245030600348b1916b033e460c10881f70e4a1e9c37e8771010204bc19783ae836303dc1584127801a01fc00191631bde043c758407f801a458c00186930cfa01fc0938df51dde3b147598efb0b6206c402b8037006a46041198e0d1c06222a0d8cefb1d8a000c6fa86310c521a44349867d074e183c77c85511dda17e48c941278d2201fc192800d22c61a040938ec91cf23adc1859202824f003403f8691064a049c8b182cf0612433435685b1061639fa093c691064a458c7578e6b06163aec33f91f480ff00348b180030c5218cc03f8df51dde3acc77a84911dda354c07f8ef1087a10b43a1407f801a458c03f8eb7059e3c340938f0b04d1049e00691631d6e39e40018df90d2a1a443498323024e38940b982371d1e051410c889080ff1c5c006916322d61b3412581b104ca084415e82af00fe07f47878ebb0b620b3c14c81fb05220aa439091ef1c9d07f68b181fd057b3b9424892211d610abe8b186cd0e2e45ac33e868103fa3c3c75d85b1059e20b473481fa83fb124415382a92442458c90a8e488363458c31886290d221a4c1918127046e099c3058551057a0762093c6310c5200d402b82bd074e15440ec400d801a06c472e8003021e379a006c1b11cae011c731805f024e397c0e88e5b237a19f43408e5302fa0c2c04b81cd1cce022c36b88010e5a07f489a800d042217a410681a9228107f60ed8e54836307f416681b08527000c0878df4836307f40938eef00b639c40bc82931db63b1473880971d42011c11e808b0db2200c38f8efb000637d40d882af1d650a4e77d8ec51d4218c431486910d26183c2a98ef90bf20a4a0d8c23d000637d434a81af0b6207e410882151c4206c48c142af8d2619f434083a700ae005c01a823904190a6633e8681059e0b2a0fec1fd0532000c2224299853207f40938003055e10d46fe42af8c6a18a424882af05f60a9a18cc0031bde38bc91042998d22049c19081fd021e0adc07c8298861319fc33e868116ca2db424885b11e1d07f63488127064a07440fe8ea51d9239e4023830b012e39e40c1805b0cfe1a040458c3916e61b5c09488010e12065a0fec12706321a4409383250a8a0c240fe84931d510c2634883250c6a18a41848e7c83fb1a4419281fd0d220c94249830b0c6218a42ad8f010a92315a0fecf0f092207f22a2c0030cfe37a471791f686331a441928003063237c2249c6350c520c22222c4451bf1123e2c88056888b043c76f4435821e3b92219c691021e0c821d5c6dd01150c6631a86291da20c2624882af054e03f415a42af8c6a18a434882af06420a9a166c0031bea043c76d42cb8b62))) (q (q (ReplayFast.packedGroup 6 0x1a721b4c36900320dca714c4930d7a1802145c28b1c4b18e429c4e218dae128270ec6a10d39386625384e69c2712fc1f98422900b170c4024e118f021ee429286210819383625a8345077d38261f984269c0b165c2994e0384ea0a32700c2c3051d37fe26080711bfb04d40ba4dfb86b637e61f884249bef0d6c2144df589261ad42db4df387e2108a6f8c3610a7137be10182e09bdb1a9434e4deb8a120aba6f4c4c10569379e2618de09bcb1ae42504de38f5a13926f0c1350579377628680209bb71b5c3fe86629bb31e0c2074d858d4e1a726a9c5cb07792cde286850b00412006259880093db116420780bb02ee063427549eb87e60ad235bc4a90d6d20b68dc83109027036c146481184060b32407d1b30cbd2036358879a9017080c404c2750559201e02f80590779201602f805d0ebd200e3fb87ce9003016c02c87f985d61fc60c9815c8fdf0bec3f6c7990fd71fdc331475f8a0216da35bc3e909350026023875f22fa1adc8bf8009039d1fa602f86fa8fcb130415e44338a9a1acc2194775832e1dd403347e3807a01d23ecc6d30eb11f5e28782ae8fab02441db802f00d51f4626481768f9700a41c1837904c201423e4c7c920ba0e2c82b47c987060e1c82c47c79f1615247c247c3806a01d23dec3f905691eee05781368dcf179c1e7431b84ca099c18d86e68f6b02d413a8136874300e41d047b387f212f415a413b8bae1db205bc137027602dc15a412f8a2e04ba3d4c4cd0d391d16199836a8c1b05ac306831f863e1a72306c16b0d3a1834134422f845e1d123d3c4d103311e9613982868f43014436ac6d500d11e76304869c8f2717641664791a2220c3a3c6c5090a651e1e30686050d391b9e2ef869c825704ac37386f88efb177c862473788ce0fc439b477b86520dda3bcc0a901d91dd6369870a8ee30ccc1b7417d804605140be476f896a128a3b6c50905991d962ea82cc817b1d9405e476b813a02f23b4c023009d181e0718319a1c20c62301c6070c061a723b3d19709391d9637486e28eb71bec8aa4755881602fa3a9c0e323ca04b23a8c5b90be1046e03a811b034d1d161e480768e871724395425f8476097c0fc47418b92127a39cc5d90d391cd686d852a8e5f43cc24a472d878e01da395c4a30dde0c42199c333066218f2035c05900d51ca602391408e4f05ec908400182f60002392c24322f5000e0018e2e809f010c02740538086014a028c04300a116de33b85b68b6b19dc2da45b38cee16ca24cc6790931125633c84948a531904294452b8c8214aa095c05b025507e602e81f8825b016c096437980920de2033c05900cd0ec602f83b086ef01241bb437b80920dea0e7c047039d038e02280e281cb011407243af80be0eba034c05900d110463218410882b190c20a44138c86104a207c643081d0ece02f83b28cc318fc33042d18cf60b4224dc6790935125e33c849685ab19ec16a42d38cf60b4a332c63f0cc91036321840c8e3f42ac854471d85d2426a296c6410a59149632085248a4f1904293471b8ff21fa238bc7f90f191c4e3fc87648e231fe439a470f8ff21eea24fc809093d1c1e40487748e0b2024393470190121c02184c7f106111bf63f887c88df720048fe46f590021daa377c7530ea11bb63a987408dc31d4c39546df8ea61c7236ec7530e0d1b6e3da87b28db31ed43ce46d78f6a1e1a368c7b50ef51b363da87688d731ed438246b58fc61f42359c7e30f8d1ac63f187788d5f1f8c3b346ad8fc61ef21f7c81307dd1a3e40987ca8c4f204c3e1431d8e8a0c722fcc7450fb116f63a287a88b771d143c945b98f4e1f5a2a2c7d50f4913e63ea879089ef1f54387430190060c02277c8030ea912ee40187108947204434744a1901e1a3a24fc8070d1d1276402868e89272034347448f90161a3a222c7ef0c4d10d63f6862688671fac31343ef8fca189a192c7a109750c763be83ee80271ae400943198d6a004a184c6b100250c06357801282fb024c021817c85f719e48ea42df899a440216ec65322490b3e34082de859b19f42de42cb8cfe127a15ec67f09410ad633f849c856319f42dd42af8cfa16e2156c68105b90aa633f84a2854f19448774299800637ea149c0031bf1092e0018df68493000c6f84245800637ba10ec0031bd507f60018de883f7000c6f241d18006379a0e6c0031be906c60018dfe82fb4764027412f8a2a0082093c7e30e51046e1e484f881c31aa485b40998bce08ca045c6530cd5022627784f70d3902068df86fa80ff01fc8b2800c80ff0204314863500fe0acc31a80f1051102060fb807f801a1a0418a8300809b200437a400d825e3b7c006812f1db50036006913f025e18d431482b103f6003409186350c5244fc09782b10e721a4403f8321023605f433f8681027e02648a8915b00be1a543498633010202240e88127079e04441ce804d0cde11040d08e4501c21bbc3ea86dd011606c40488e1c83633b44767842f213a2cba08dc12f03ee00340d8812f227e19fc340813f0156046a097c07f001a000c097810f1bf237d40bec05f22a2058c0a0915b227e000c6f88de5227a37846f1823f008a061c015817d230a019a0bec003042208548a18dee825f000c097817d1bea0454778800d024646a4738807f1d8a025c777805f000637d40d8817b008a458c10e80572192) (ReplayFast.packedGroup 6 0x1eae87987aaa44b43cc35b52239bb61052910c4590829470e8e1811e8f5f13ac3d786648a970dd42a547cf8e361f3c2db521f868643a290dc3590a71486622b844b1919485e0c99215905a42c2909c3650a7137d633b8df4a4231cec851520f8326392a906c5c90945482e2e08dbea4131fd432f51f78c8247da903c19302b548162288d1aa40717244a04c8f88ae11642258c8ea3fb17042e18942a3f717042e18d9aa3f317042e18d3aa3ef19dc2e185011be947d66e885c91b7547ce22987ea9dff12e477f51778ac245da8f8c093033103a623580e8a37b170c8de443b8c8e10ea88fc2e7223d3c362e18f0c9963158465848078b96201a8f4c4c323d1453e015914ea1971a9c8654e558b86395277dc5c11df538f62578e3c9bc3130c6f04e6380b6017c7314deb8bae37aa237c6a108dd47be0668f08a3db00d402b51eb8c42126a8f4c1350595479609a82bd0c760b828f1c6791091477e3fb8660a3bb42ec11247ed8c8e1fb485051d988ea10fa71fc5650382174471f51d78b9214928eac5090bae14d28e8c6010d9e19928e6c09b004a1c9c8a58050a38b09d416751c38ef20482720ce4105c60b9c46551c185c60b9c46651bf924a0b9c5d948f5895223d25e4c5730ace2f228dec3451ca946ee8dd91bd0b96172467c51bda37636e42e78d08a37717042e285c319f546b654485cd1a8d10ee22783e7087523d625b84b511e946a62628422a34f192c3238dcea33b15d48ce51a38aea15a42bf8db4a34332d42f48cbaa33f46746568581135d46762c1857f140926ae1a28343135546666a183451a0946562af85750ae632ca72dccad1cb6329a8c9c87f110e0d14440511f895a447a8c5c51300413fee0d982089fdf3fbc0f08ffaa30f1a7c8c2c2c70cd94606264917b8d4a44928bcc5cf0a4945de32284ff1ebe19828bac4cb084d45ce0b28074a2e312a41f4840ca2d71fd425483e922d545be35d86649c97392c2754775811e1dd28b6c05900be3dc28b5c7810819459e201863ca2cb0c4c27586db0e9d458e8b980e2a2bb13cc276869ca2b7062421b80e2a2af1824134515584ae0ba41894ffb83ba3fea8a7c151011e01a28a4c3b700d1451631b8426a283044c0bb5139a272487289fc1f3214544f635f86648d9b1b341c851398b7a136a89ac6470cc544ce0c984eaa25f090c8c340e98cb203a2892c5e10d39091691282449d0b12a474251138d7e197a79dc5010b86149a797cf3b1e5d1b3636687fca203169c2d285070a71408e27f85249fe33fc40ee81e70c16408a7f8cff103c2182c7fe45598d4e3d6a2aac5590c561552877c4cb1be5439626691f0875f0cbc1d750cd897e1a7275cc5d11d71432e1318326857f195415f8ed0a193179434e50ab87ce1032810c25b06251f2e19487ca9fdf3fbc0f390209e77076c79d50a9898604d40b8509b89861a727fcc1e103ba3fe282ec5e520b3389414350578a0e155a0c1c1810306444a7dbc27b059d3e9e26181769f2f0ca41bf83769f2b246c22989329f2306dc0e947bd89821ef27c7c1810142050c3a94f8b905a19927b2c6b50f353d7e3fa87b90a491e563ca815c9eb71a0434e4f598cb218f2783c5cf1e0d3c3e1fa836c9e1b0d0c785c5010a493c2615c910a9e0f0d042bc85249e0b172425784570aea3c0e1a18e109dff0bb477f4ebd8a0e3af2780c3bb0da21efa77fc5d300ca124c35883c0819309e4064828c9df717a428285b2846b179c03882349deb0d3c1af80209ddf174417481c104a6089a776c47d1c253bae01e807a9dcb3ca4815838320593b7e80e902f0b6240da76ec70f0fbd3b563288ed18d4619b2767c24f0c013b2619b84249d8f3e9c80f829720953b1631f845d09661faa760c4c70d521ce275ec58d0a653aee326850521853ab675685349d730704296417d82f205f275ac6510cd911be2378e6e9d6706941934eb1834a0c8a757c621051e02ec2094ead8c720a1a21ac4351d571b5c2064ea9896a1faa753c5dd0d393a961d690a09d47141c29a4ea18dda3a6609482d29d2b3e547c781451eb13a4e32b84429d2313142328df29d1f17cc2dc91aa8fd71fac2474e8b8c7e3a2a746c5010a4d3a2e8d98e878b021982742c3e9081d3a0624986ad0a4916d635a85b49cff0a7473b86609cd318e41464e679cce39a273cc6491cf1399e7338f9702963d9273ec73b0e6539a67348fb69cf7172c2504e79853a198c73bc6c10ffd39d636b87fd21611d9e094876705a539c635f840e9cdf194c3374dd99bb2123a736ce21081939ae3dc849f0c3a149a734cf9102a23d7a733c143028a3d6a732c1b303a926b601e80768883273c4dc8341135903a607483f1088106e60dc81bb0c793986068828e9cbf08a403b4e5d85b604da658c5790ae632c272dc5670ada15846554e59a17e198272bc2e9062137861fc8de09cab14042954e538c7e42c417491b29ca30ba412b90c69007200c2da4e4f8bfa1b3e35e87fa8b77118c2dd86ce9c9b190c8634e4b8db612823aac0310ea91b962d885f0817f0e2c20580510dca02fa724c0b5027d0bf602282fc9c8f02bc0764e4585de07c41564e43899e01c40bb4e4191660bac5b04e3f89fe149a71ec3e70896103a71dc2c7234938e6351869c9c6f131434e4e3387f20af2717c0ab026d38b61f984209c57175434e43738d3e)) (q (ReplayFast.packedGroup 6 0x36c0bb4403803e100a9bfc3ad07754abe199836ca503115c957527fa4fe4a0292dc64124b54df61a292aca6f702ec224840ea6f31af43a647ef8c8e1fba9bbc4a907d20a3429c80bb24594dd61778808a6e7094c25190c70dc24dc6177936b044547462c0825b23a14dbe12b825513354db6177936b83e220229b4c25b148d4d9e3a491caa6cb1b3c300536384ea4d86066828ca6bf09d49aec2c323494d6e1ee86aaa6b3177429a53578f02103c9aac0bb05194d4e8588b46a6a3160412a91d0a69f451c3ac534d8576442a24bd0f3092d4d2e879932aa693035c1465347807a05d2156cef50a650a967fd82a505594d161d68efaa6874cac61c42cf86060b3a3edc6270fb54d0625a8cf2a67f095c12a899ea67b19dc6ea533b867e43a299cc677093d4cde283925ca5e3048c9784e058bba3812184c1ad06121c848e753358a0e14da91bc647246d348e2ee853a99c33384691533387d20eb422b833f081a0eec3588784a663177493050eba1d6198a997d32f0ba61714544532f999a171c537532d80ee05d2651c3ad19454cae1f490b4a653005c00f836a97d72fac19f8bfe9a47348c25884a71989348e66384ab1a454bce33b92f2a64f4c9c2e285c714e54c9e67885d31551200e4018660a35b46b42e085c715154c96324864516394c8e12a8e28a64334d422e8c84a63f2d1422b8afea44312bc2548d7c991f323c60950f584a60c3a647c45d17cd31ee58c845b15f131de63d8c8f18ee4c7a6b0c4af2441328e25490f499130a0c1564c7b98f632246514d15894e349a63dcd151a66115463d4c89889e116c6444ca3994611346b0531f9a3e1144641531d8c9219145a8531b899a033c4d68174a63318fc3f54499894e13943d58498a62f09d4409531581b61334989c427262318ec146530f8bc618dc6f8530d884e4c2e31b853885070a041418020a61319243238ae4a60f19e433b8d8ea60b19e433b8c34a6070eb485053018962129c58352ff8c8e192459352fd893a43cc85a52fba5f617142e38a7ea5f72b142e98d0ca5d74bac2e385c115914936091818d220d4286268924d214132de65b85c50b8e170453d52eda5da171c2e08ac695872b0c2e285c714f92b0e56185d31a1528a62e385c114514be626680cf08fe10a297bc5dd06e53af62f18ebca5eb2ccc2558b08a5e719e46c852f1831a05c286ac48721a94bbe24f874906254bb66e885cd15854bae6e985cd1589342625784a71a4932de65b8d090ba62b02974c4b3096223f265bc5cb0b9a29e2654ccb70ae615fc6544cb79b7215e465b52e5a5ca17342e48ab0a5cf19245aa52e59b72174456052e3807601ca970c4b1094e339296fc4b3094e24aa96ec7c10a4d4b6e2f08f5aa40f12cc90352d988a6117464652d78ba245da96ac9410ba2222a969d2d3180212ac61852d3894e12c45ff52d1919e129c468480f8c7e203a967c33725654b3685f865ea597177428385890a654b2632b863ca58f170c2e38886a523170c94852c588fe108a960d2c1096212cc47c52c3a586300425c88d0a58712c425988c8a58333b425c8932a57f4afc67b84b912794afe25884b312054af612990c6a57734ac5428e3f13994ae669484ab19a54ade2e285c319912a0e54184a715094ad695a84a7095a242295acd230966241a35dc6bb0cc14ace2e18e591e154ac62e8849ea55f0d0c956ceab1e154aae1a18f0d1d573aac3df52a987ce3552950c4b72541430e28685388a3b147486152a7895212bc6bd52a58b9e0d1473652a388ae0d0c20652a1895212bc493529f895212d4675529d8e1e1d2a94dc3e91cd94a661a28e10a52f07048604ce1895212d42578ce0a52b12a42578d7ea527116459e52918b8e294a339c59b090e19ca947c3e707dd498e93187bea51b12bc450519b89fe19148cd4ddd8a7614d41b28ddca23b0bbc88e408b88ee022a736c6431cd94a2e0308160a51315e478652878c9a19042b091b6a4bf191492f5285834a13ea8f2c4c323c94a0e22784591ab149fe2e1927ea5034a042e885cf14f14a0655885d319f149fe2e385c514e949f603284a10da20efa93dc5390a6a165c1b55279a4f249ec47884b1121149ee25984b9198d49e625a84af096e23da93bc9130972334293acbfb0972232a939c1930e5549c61278232a4df1714936c5c3180549ae0ed830ea4d317142e18ceca4cf17142e18cfca4cb17142e188f8a4c71b5c20a52618a0e162429a525f8ac219826cec5cf22ed35a66ce844b1ad1497632b85509233113c48c525b8cee14042e19259a1b6149a92bc5850ada27fa92ac12911d1494e2b985751971494622e84551ab9493e1789214a1ef43dc16a51f38c8e47ca926c7471bc548c62e4923093db11644f68664a497160c2fd524987f600828edd1db0cc51d7e2e1875ea48f192433049ed899e1fd43fe87810db627b2922c657087948ce33b85050c8a1f9c91951eb8826185636b87be8c2747ac30986150b6e3d9424d51eb893a37d487991eaa48700ac0355241837614d21fec3fd004148fe22c845b194148f631b862b08793af61ac8ebca47702bc09c5239866e14e291bc44f0fd548d636d84eaa4671fd433052318ae648be24f87f50cc948b619b8412a457064c0b04c7788a6117463b522987fa18f287ac3e90d6e43d420652279c221fd28dcd1b90cc1) (q (ReplayFast.packedGroup 6 0x7f49b185dd0472133c3ce82370c1649020fec00303364d8ca0481fd245218220fec00303364d8ca0485dd099a3fdc29781fd1bd6471aa0ec5c523e712c48f940b9899a429c05c8020a7ef143429a5241a482083a8e4d3f718c51e762ee867d0a121e72304c5dd046e50243048535248214248e346098bba08e4297860903fa472434e541b8a1a07f2a0bc1c9180950262ee82370a721434284820e85332ff419f8be88337066c2ee82991bda18d49b04299a2d60a62111c1f304454f6e9ed844f08b62fa29ffc4a909562fea9e4c05702314e560678eeca6bf0dd46bc530d84260c3a93dc67b0cee2f72930c6790cf62ef20cdc5dd0336036c986922986ce50228a0c35507ea109a890c5d30b8e2e3a822c5d30b8e301a7fec65724513fdea0b91209ef33de469984b119a13de625784b519e907f62ee81fc9ed7032c0204299853217743c3c7870a690a660cd8003053218d430142999ed603340bb8289021e0a643014f75a7fe34d425a8cf69ed703348a091a4843312bc4ec4215842a41147bc82191ff9085610a821304363dd210acf6b042a3fda8d8cff1072d46464c384b5131144ae25784eaa25312bc2588bfaa24314d429d863926920daa7acc5850ada283a132c3f91eb1066e9b18265048a17749308deb03361334264916a83371a6426484cf0c1e157426192f3099a12940cd4b798b0a27c2132c24504c9066e89092fb033618fc917870b85d20c5e1718a44862b09d414442499aaa4f246b9424585864fd210ec21d16f2116c5cd421d88b24e520cdcd51033636c20fec017003e49ea0fdc09b01c504c61318238800704c435380030bba133406d91b10d39000e0fd8131000605b470041fba6be04c20cdcdd51982344c9998d9480071774353830723da050434e863103ee087429c800d062a0c5c12481fd232209140b881d101e605e40fd80a12252137c0cd870b0dee000c09651298c5218cc0868299088631da122c00d0cfa44ac89490e700e208341225129803644a263dc0b3249203b257ccc7b08ba2be287ac2e921e93d5619f83c09e833d0482881e1206100067f48f5520c63ecc000903ea81b503456553f797c60bc45ad53f38c7e48ba954c5090a7144869fb9120826304c43c3c63926c104c62ee87870a71031e9d792a91a4d02e69f980c7026202e407d817095f32bcc57c845915fd50662e989c6a82f142c29a4787a6c61e1aa0ac2e505d22dcaa09c2f117b950462e98226a81f32d42b789b6a7df26044cb82f113513fe69f78f1d1ff23fb29cac45d16ed4a569ca9294a81b37540f98be28f0f1e1c396540b8a6a18e4285850d051a500e06280208fd709dc13c802084ff18fc98e87ea84fb09f413f472d807a1cb2919c63f24654ff61fc93e6a7df4ff49f7427f84fe00823cec79d0a69474e25884ea8f0f1774a018233281613343c391d30019502e2ee9403046600f4038836b0a16182c29a5403807a500ca04c355019e501e064828d04ee0082a02ccf7075a35faa01cdeb007a01c41b5801f041d50063fa870707814ffe25784b119a54cce2e29332a7fb079c0ed8f28a42b0bc41719214a7f7036c14753f98b2e14d29f9c4cd214e008406384229bdb13246f65321827e05d28b5d3f322d64c829fbcbf9181a0cfc60f53f5819a0a3a98fd31f1641323e6478bf7183a115c6214c8f991e116c22c8beca7e733046a884571b6145ae22d8459194944866318c5717f2307c61c916b22414fc6163828ea7df407c7fc8f34a7db0b8c16a53eb899238729f4c4cd2282108a373c4cf0dcd4f9e26182b4a7cb172c4074ea98c7e113c75453e38b963a2a9f0c5091023176c40853df80e208da95cd29f25714f769ee845b089e32329eecc8108aa346a9edcbe708aa303a9ecc34327194f5e1f484a9092d4f5632b8552a7a7391c08c53d18a023c1a9e7c64916b14f3628085b2a797158c6e549b38af215ec2b989b2a7930eb466e53c7895212d458353c5895212d467253c38cee352a9e0c3e907ce3082918c64124614ece1a293b28a9717a42a553bf8382286a24bc49709394ef69c58226a7771a942648f5aa77336442548d4a882302ec20853b7868615d495653b5a76a12a42558cd0a76b349c25a8ce8a7670d0c63953b1868215f475c53af87d20fb468f4f659eca42d29d6c2e9156d4eae2e38ab6a753114c68b51f38c7e47ca9d3c06102ed3916722830ea5fb12ac678518b8cee12ac97e45118cae18f4288918aa74b113c6b152978c924a5a1a8c351084d4e6e2e181c127354a5e28085c3252d272e25789ca9503114c22c8a80a7470cdc21450bf8b8642fa9d0c57b13391fbe22987eea73f119c6f952978af64a5a947d28f0f6d498e1fd8511259146f61a2926323794e5e2e893968d7715cc12b86baa6974d2c3db4e8d83823a34332539d8ac215ec4fa539b8af642fa9ccc5d10b862a2285fc65f1d1b42fc74646df868a0d0c63541ef8f821b7c0f7472f8e5e1eda94ad2951a694e5e3208e50a72b12bc2538d28a7270d0c669539184b64e42239c4730ce14e462bb85fca5cb4b942e085c70b862aca9c7c4af15054e3633b90db1e154e2e37087c0a6f34de4300538984ae42949bc830e9dbb3b743004d8d8cf219dc6c645b5892614042da4ac184b62b029c3c5050c9a17a42a6c1c90a994e1607980f902e14e0e1ab92f8a703) (ReplayFast.packedGroup 6 0x2c1bd54f981260142a3ec2e328f906e60dc820e804f025401350098cee40227e1c1431f8553de2e885cf14fd53d661d8459182953ce22c8aa49d2b116451144bb89763a525a8cc5717ae0bc45a854f19696313c1788bcea9df2974907ca2d05e229128ccd0b11695459660f8c4508b2318a804c6790cf62eda7f5d1991b691e9e0c090e122d213dc07187a702591b9612386e49e870bac25991649e4f0bac9074f1d8ca2513a0f2c00f06ed077e0ef9009206a07747a141df9e4e07940ef8f1c9e4f3fb40f58f289e4707640d987149e37077c0f28f24816b02d409b4f199e463c9c7f58f191e463c9c7f58f1aa9db2c8c5d382f1183d53ae5d98b3105e230ba793cf2303d207ac0ef8f269e33078c78c54e987da10e2a73cbf905d60b8c45754e58cf62e0a3f0c6550fc121f617482eb10f9538e01c8056a9c3064c88f54df87e24b22a6ec63f218d536e22c91329d53191c75454d987ce113c20750f1a16243c48514e378d4a38daa6bc4c508f237da877c46b01aa43baa6ac2c708e5388671e86431c41534e33f84bd0d3953462f390c48aa318bc31c85509ca3173472854cf80ca0f02139c27305760a1a7f5c1e503da07ac7f554cd89660b9c33d819325dd483e259920e9bbb178c6ee54cb8c5e0a1aa64c5e30a65531e2f08372a28b132c1b091451be1531633b85c50972127aa61c5790c8e52eaa60d4c1117212bc45954c1896612dc5cd54bf87fe0ad2a5ecc130966232aa5dd2cd1e1552e62bc8fb4a96f244c257893aa96b12cc257890aa96752cc25684a9116552ce45b84b717314bf649884b31afd4b4696884b3095a30c2970d2e125fa35eaa58c203295f01d411b52dfa5be24dc2568d7aa95b19dc2e09318a9570bb4259849ea7170d1478551838452460a18ec5d1044e4e2c29542618eae1e3a11ec2612879068e0d184fa80270c7400941cf847a073a8a7c6d3229d014e1308052a9530ea4a53c3c70fc5529627f8e80a71b170c9c654a38c9220b2a50cd3d1a9a157c6a14d378ace15cc69b549f9a7615846a0549da3da04621a5c03106951536326854c900714142f48567100548469088748a23b08cc88e8808a9370b8c17890a3061e49c60f89270a9330bc4a4bc67b05c6431a0dac1d3036a0a1aa4ac1c11e75088e17282229c2338449045493807601eaa48c67b101d523e174830ea91b09dc143548b84d650be2f28ea2a04f179429a4fff89960d842104edd9dba14b27f9c3910ec645c2797c1c9285d152e2b4854a9e473fcc7978f229fe73fcc0f081dd1ffd3fce7f981e7204d52264ae825b151524fe2b9893ea19b19fc86650ed8c8e1344876548788fa10a2a42c4bd099204e2a40c03500ed1cbe25483e90a020d148bc83ad0e5d3ed6944845b25993d763248e868e2b143c3b244bba9023ed47ae41c58e2a12ec0e254838bc614eaa40c1511eb951fe32681c9279951f685182f10d8551ee2658428a8f30d048bc4f638c8612dc24f4f5d9ec6050c7ae4fb582963ed2a3bd47928ee281450b855f14191b3e3678600a8f351e4a3d8a030ace27faa3dc5610ae6282aa3cc56f0af616046d95477a8ee36fc2b58db4a8ef15942bb8dcaa8d315f46df4027804e51a2a3ac02700a11bee02486faa8e702840715471814204b205bc2db016d51be2458138a8db19742d3546b88fa13eaa34c1e7009d07468a881d086f30cbc1bc546780460142a32c5cd0b922992a31c6490c8e2bd2059c0b301d9517e00a945ea8c309bc169545f803a0db2394c5db27d50a7e283858b0a6906ce0d981d28023365c69b84591b69002e00580110e51011e0228047053d51762f0823286330a7c0c380450631516e06a828e9c33134470c5459a156515e35f913488e7194c23954558fd600840608288a8a7035423f8424830f0a6c14f818701c5514633f84c306e51e8e06d8e1289af135c09686f70f45513e28785528d9b1b3432f42b7856e442aa26c2e7093d512e15b87a48fe309bc25982e70fe20bc437f919705a543ee33f90faa45f18fc25c82eb245d16d632085b4a89315242a09078a88f172c4e054458b8217144e154439b76173c685544182ce04e2a1fc189085e07eaa1ec32f06ed1e8604e81790259082e1c583b70f4106ee105820703760abaa1dc4e102fe47c205fc025017d0d2e194837f08160d2a3b1c7810ec550e62878810a86f12c424f5073a0e61524834543589621392a19c12905f54b1626680cf258950c623f8e12a85f09bc14d542d9c62014286dd0db22f11b3e3678660a85740b421b9032a85312dc407542784da0fbaa12c4b728470f9c738ce710cbd4f3613782f10535183e2f086a704c6183a903c2eb240d1b9e03886e6a56b170c9e652a1a5424ad2a10c5e724253c2e2e18f0a9be3178c6f848078962201a719c4bd1c65507e2f293f69c5b12fc71650b38caa42ca75dc6771d75060e0bc8182a81305ec0fd52b18c824ac2735c6411cd5441e0919106a7ff12ac247536584b64d9474353e584b6431a99dc4b526750dae01f836aa63f03b413c8288a48311f48d4482d905a198291fc56727c9139e0c984b309cd3fde91f8c8108ba34ba57ccaf91ba2172c6854af98b821714687479d85e20c3a363cd79198211346a84609a7fe2ffc25a8c108a5f14ec29a850b06d507f637b86c681730a0c05c419b95f24c7a001c0030336))))) (q (q (q (ReplayFast.packedGroup 6 0x37498855518bce43ea9fcc5dd27f1553e11482669e3b163c78e435189960d42394c67d0e51519e0469466a8bb098ca2e4dfb885a3e5a3d0c1430f41119e2338dfa826317840985531897e27aaa39c16900c51e362eb878ca47f191491f52378c8648da21ac6430869184e33c8612a7d317848e353b78b864eda9c4c2e927114df62e1937ca50312bc94053518ba64d42956c5c325594e3e06793e8a37b12d48de42658cfe09926a9c4b11aa54cce26f938ea4af12a499952498af2495a747c18128e5062e0c58e8ea44f1a8c9244f4389fe158422795309c2312c41a284591c213c1e06a950e9bef18fc247880f0e1e186478347af88fe37da186c30d0f5d37ce913866488d3064c7a142dd88d237cc16e554d8bc21ea288cc4812231552e2be864f06ea13fcaa4c1c90a9d551e24e919728c155163268f2ea31f463c89a5531aa6242aa7afc80f0cbe18747af55438b263b52aa0c3f3258954fe069835d084954f671f929d239554ee2e585faaa7309b43f347798c863762059c0b30ef2108aa9bc34d084154d623e91029c9f393c3305299896a4a620d1c4c903451d9e1378766a7cb0bac9f2553385d6123aa98c6150a4954be19b92caa07b15c40e4903ca1ab164c86a421b9b9e375c2f48dd4838b076c0d5821b005a0712a86c5c30ba2295a85dc2ed00ca12e485d8226a89b19043218c7ca80b142400183591c094f662d385a52593141c96453878ad64e1a159c59526b106de0db82b2a6a706cc981c303101149261628f65850e18bc33745b3875a3d942d951cf8cce1a728c5c12928c1447e27f951c9be70fc46f980f308854446888829aa1fb0bbca3050a18bae4aa281cc67b04de1f9a793c7930c6e1f92780c2c11c9711dc7374dc988a644d26bac44b2a112de66608ca508a632424d5c1dd03d640e21cfc39f06d120762ba857319811fb63538e2a8fa705ec0cc444589fe192c22247b18b864f623d5c35929051dde3bb887b05c621e23bbc2e905ca22b235ac2ed05d629422fcc2ed05ce290a220c5f9137e11042fc833f135d17e64d584408adb19eca26453385860c52130c4e1085a0ddc130845e89331d641bb441b85e22fe220cc48f0c3a1492056c0ad24910ef62e785c51b790eee59b8fb2856f0b9c6f2911e832302ac09c4063807601d2002c00500c612042358d7880c7001426580630902344a031c063000a12fc26284a50892064424093031b2906462408db080c700142408dd4800b001425f8d91098a36ac20c84a5089211fc2358cbb1aea191c26890ed224e15e42b68dd31b7a4b2c6e44005a142001426284bf0996501497981910d36129420c8ceb089211fc2358c7519be43b42bc806319fd064626284bf0996501431f84a5089217141d6847f08d6326c6ab86471e4e30e40c88b79101d064617390fd1779051e136828c800b131425f84cb214200140a385c525e6106c2528449032232942338d630c8e4c6426282e71c062f1a0c8c4bf21420014224847f193611ac3f68c90831f26dc2bd8cae828f11fc63a4005897e4bcc20d84cb000a051c2e193cb19fd051e265841b094a11249e58cff0af2051c40782e702ab380c5ca41478892192458993f305d60adc60640638aba15b429985071a0d001625f92f3083612942248063000a051c9e58d8280c7171403141478b8a3c02031c4c5094a018c1dd83412796367a031c63f0eee1ac43fb849305d6311415b9352800b12fc9798419094a1a6c22481470aba1614002857909fa14cc5034005828e16142b6857f0b8a18fc03183bd0ee61ac434787b1092616cc2db84eb05da0b9c123805d031e064400240638b8a0164032806302aa392c2498df5031e1ad42d982470be617e440e921c82ab01640aa82e7029e13ac24c87ad09a61f342d985b7048e00162f987d30bf2462490e8005239d051e2e2863f028e0ef43d5861b0cbe203c3fe815524691eae2e287ab1c9605148c547ab82aa053c27587ab2169051e2e2863f0eee1dcc35887f721e61ec4249865f09d6051c30d90b4a143253c26284cb120612fc49883ad127a129422490a108d62492780c579068214047809478a7971a6ca868e259c4a0a328d1c6a51c5536ce23a84428abf36cc2af8569135d36ce4d8857513fd32c665891a3279615e42b68db2a797468c9e58dbeaa5b176415753cb8a32468c9e5552baa0a15e49664207803e081a9dec459101d42de9de8526a08319ec17393189feb176c10182369e63177c35290b68b6b170c2da4f1b9e36410480d81dd1ead3c6e78d8f3103d63fd2a94c0d71c05549e2ea87d69c5719f471555258b32532c33855238c9e15ec2279422aa431fac146551f9cd214daa8ec34522f145d61b19174aa37187486055198c36185c25b8dd8aa2f192459d951585721e9245bc2eb05c622daa47c257291d544e25b88e4aa230fc47ff550f88d637caa86c35506ce107e20f9406818b09e4062828ca4fb0bb42e9927c86af0d5ca3d4fb38bca14e214bd03f052e3ecaa85c44f2a130f9c1a284b50819541e3178812aa0b15e4296550385d24ac2a5bc0dd1c05510606e828ca44352dc25b84b31a6534569108d151a654f5e33c864327ad465605594409cb71a640bb4cb19cb632c48ca8cbcaa0317643eb54ff88a6116460741b7836e0752a7ec5d9255153ee2ed8238801705fc3f440098012) (ReplayFast.packedGroup 6 0x18b421387658c6e0b6c3b244278cf20b2c64d42a98cee32ec31685d50cf2326ca7282a905b60ac203dc07b1dd600ec213462d8cf2326c31684bf21fe19dc65d94e5101252dcaee53d99dd64282316c62d07c619dc65d86792b66326a8f4c6372a59396653680651c46387603d803b1c0518b665f8677197619e464d94e51cb2142470e8de90f2618b431d94fd040a0d94ad04e1d997e396470e8677197619e464d94e52bd2330433b8cbb0a12175ca728c850d0a19d429a855d23d239c42278c9104ea4f628f4d5e129c9396665783d3190a387463a86170c3a330440e8e592a3943fe87f94e50cf2326c33b8cbb07c602de6f491e90c6e02da77eccaf190a31d41b483451df943fe33c8c9b2b2a43fc70ecc8529ca19e464d86a10cee32ec8f488ef097a19d470e87390bae176c63a8caf06d229b41a2806500f2388aaf3d595193543feaf38679193657b48b590ff16f157b633c8c9b2bda19e464d95e71982113c3d98c90abcf19e464d95e72bd957ae06a8426abcf539433c8c9b0cee32ecaf295eb198232fcaf38caf0a1202dc1f155ef81aa380aaf5c679193612f465f95eb2bdb54c464255eba9ca19e464d86771976579466084052bce32bc284813b016e0b6c15e95e987fe380c1b590a0abcf1a1440e95e2abcb04d47018de701ae4d1a05bc4c10f2602dc16555e39ce2578605d8e02abbf320c9d98cacabbb0814aedd59d056957662358e12abaf54a4ae855d5868a2f9a39cc4c10e71574e0f88224aba347946f381ff2b39500e06b9402ab9f121c913454b8a0a152a738c6170c3e39c2ae6c3e70ef13ab62f28eac9d630b0c3548eb081c3178c07055cb8b9e4222ae4c4bd1d4d3a6613782e71d31571e1f39038ab8b00ac3ba4d858bbe3612ae1d5c3051918561a184ff243e18548eb50238aca408aae1c63b2351570625e91a29c1312fc70455bf8d4a3a9a727c123285912362b38e4e80271234009530d85d20bc498690a2ab7b176c34e53ff8b3e0ea2727c6450b8217a472750898cf24ffa7d7d0891f5d4c469889240ab7711fc881d1030c76204aadcc0710bce08e2805c4af08b2402c331514ba2963a3a73ac4591cea3582708c5cf1c21515e22794572b5f12dcad7451d8a3a39b286dc5cf09fe436aa16c2e32add48d61788310a01748d43fe5005a85a06622a4d0050a92402aadbc5c11e5d56d6256856cab6754b4ad8c6371bd156be22790aa9f5b42247d6559581aa3bb29a3c63b2b3a08141704db5807e4d1a659c2e505ce223a2b1c5632b2a36d42be8cb2ab2b15c42b28cac8ac726d45028563141951a606a8e00a7ef28741768892a23313fc2be95948cab195488c45fda70e1f6c2fe5253899a10a2797c5e90bf539de9fb81d69ba30bc47978e772b052a065408a91089e2a126ddc03700ad32a66548dbb24a637428cfc2af238d46762448a1798ee41f2111c6e1044526ce50b89b3233e32ac2c28a02942f467465e9469142d46768ce919f0aee26d2824d04920c2091c8215049847609048244f6180b2017c7b055ad84a63182ad5c44f1ad956a6313854eab4f094c12d8ac6ab4b19043218d3caaa7191caa955a380ba016402f8f72a123096c12b885aa113424421b842f21114246845843121210986205826098230fb460842b785ce0adaad0c67f0c7a5676200959c87fb36cc1fd83fcab3f06842648170ab3b0ffc010559b88b22752accc8f1120223cc47a923693b7113c22c89daab2f285c4b48257134d565635686af0d6614a41c981dd0a9d48fe25a844f247d0f2e1e587e2900719144014dad8cf62f8a121cd1d1b5a35dc2258d4c83fb06bc12181f8809f1e840fe804e8a2f176c28b82cd84020b32ac9c59908e546de31f91b685b310bc74740b585b202d2ab4d569118949de93b84b7096a24027d3c2ed146905be7d3816e809f0094049804e80a70e0c0294fa79f4e44daac8c05d047645fa029c77b0052014a2fbc3af0bee50f2903c5e50b2e14eca0f8ef49bcb481c2598de4a16f0ba42e88253038242da7d5c42d085e3eaaac7c62f0c72154aac6d58d19fa174c55a558d8ba2173c53e45b387da04a42d94763889a43a43b18390a61f172c24e4fffa61e3ffaac5c47f06ad44468888310ab1304a4ab753d78c8217242b6479185e21e44a3f538daade39f673e947e9bb319049c642b787d204a433d93d71bb2138415b512385e2448cab7558786b21e32ac2c4591d0937de2bc85cf1bed560e322856f0cc156062c68ea2a547351c2e28ccea27b15e489e92a2aaff0bc4a51557d922a116c477557b8b96172467f55798b8a2e42abbc1f10e290ab6a0f82acaaeb21842c088d8aad355a446e4769811a1da2939c4b324e555ce6eb8a1b04b6318aab8c73b05a955be1789460aadb2454ab5c4b31a6955a617888aaa97b52f425b84af11a1559e6a784af1b5d55965c284591711558e66685c1199d55864df85c91385557e69585c31a5d01ae015809100d5557639d9460aab7374c2e18dc0aab317242e08dbcaaaf312c2e18c58aaab064ca5142a185420bfa0dcc62f0c6a18ec0dc4719a8c20b447478719225d02c605880ec826f04dc15e55538c922cc2366c64f16b5034e2bf86cc8187030c0698020a533173c94c4005899a00126d9c6571b654a8e25792a28447171c11147f989661fe2a9fc47f2a7d068e35481a281bb)) (q (ReplayFast.packedGroup 6 0x12d464d8c7506db19fc3be42358d4a544a080ccc113660404a348b0106da2e0c11a841b079a11243b384270fea26123b3c41b05fe0404474952d01aa169c53443cd88362c04324836d170608d4080865f0fea1ceca3083cd084f1ceca308cbf11de2fe49eb814929450f366389595084d0db64d9810128d22c0408082351706036c266841b0ece11243d1842324a60db46da8633079a4014475c6ab21891d9e32484cd0cbe1fd439d9461024605c40c6924f17f11ce61b680711b6908d60808b8305c651a45fc41218d523aca080ccc1136604843b38101046a11245c1916b097a23ac39c4235855232bc5808cbf190a23bc32485c9285104864d98101098608d42248a6b033e0334161817723da0482535c23517061d9c0808739960232145fc916b089e261464887f51c661cecaf64235970604043b3944d046a32bc65f85c90cfe0aa45808c850c9247a432f880f18ea1fd42578ca50d521ce48eb8cba846b2e0c3b3841b195e32fc5808c8517f2192413790b123d21fd43ff8c750e761bbc168830f03e2093c12b823514d91d9e3b38a6491d71aa494247678ece2e044d988ea834711240d148eb85ca29ac1718bf7195a320c475819f019a390c2d38369276641da475c2e305862fda3b3c9b302022e0c171876708922fe40d1916a8ecf0b946578b01197e32145368eab0c9231d432f87f50f7252dcad98cba820333044d98acf11d604043b38b8315f651341548caf160232fc64d916b11de1724094849d232e43f4758476796021924a268767195d2b3e4758a6597060b9c47748eb848a04023b3c2a9197e321464d865f0b9212a48d9410193660402213d25519250406080841b29ce1d9c57d94e70836513415489850fea109c39d849f14ca17245678b7f192e462c4754afba23657fc4704acf95fa2b3c44b8c6d27ad299620d944d18fa32ac5f78b7b15f6324c532826f1c451d9ea2682a9190632b465e8aff17023264476911b0b921d9a279c56d0fe904060808449019a40148b5410188360bfc4d985a709e610ac84990710226040408a810d1fbe3ec47a58f9d0126473240eccaf103a32fa4c2c6610c922c02213c7f70fea51341548427093e4d1c63c908918c913ce20d82ff0b4e26cc5ae94e709e6238ca3295ff198241c422494e708360bfc9ed95532bf219842df87f50ffe1cec3778311061e2c0453481091e964044a4d81e7130929a60c68f9d02a2050c7c08fc723da1eec08c44f38b4e26cc5ae94e708360bfc77c944d11de424caff84892be2109c53484c709e6433a5aec41b05fe2d748498c77019a40125aec0cd16b9519647195ff289a29a4afc960094d329a4a328caa91c7238c47056018552320c65e8bf714d6446c72855ff896e12b463c55f18552127c3fa95f11981106eafe841b15bd401626481a10fa205c48f6913702312d760a082ff0912137c26481a10fa205c48f691371602106c7a58f9d1f623f7c049802502f6401220dd5fd08362d72afecb8305e22c0287bc1f321ed57ee3208e8083df07bc71f47cf83e61f3a87bc3ad07da04a487b849aa31f114c8c74ca78ade329a3cac795093557e61549463236d57de09490b498d312b425c8c68abeb12ac46f55f381aa3c2264ec0d5221531c6a738b7b17de23a464e8afb05e2064ca964c6d912e12b457b4427884e31c46364db5899a384c21183f726410db62668e13084610a41fb83f5027e0db218ac0db06290db66da836ca1db129c87655f1a8c6197aaf6c1232add57a60f9947c946309a411947658eca2d741748a30aa5b32b45f794a315f5544e266847d034213eaa7ec1911c05238e476844f11c5539632391b6a16f019485b54b79e164f7e19b86e6a6f7064c8aa518f89a2463a638c5cf0b9231c29a6c87d118e0bb45234a698ba217245345347895212d4634530f8b8a3aa228dc51b17c914761a28f428a37542c5f444358c8e0f9c137930f0a3a146c2908434a61f191c1f3880f0cbe1fd43c090390a3e42aa8ebc5012976101c81c432584de55bc1788e7903060c440508149025a01341924eab8ae61a341a291e90c32186c75591d69cdb39b430d9318a55b03347214e398bce38e28bcc4b5068a384430c861b1d5645e28f4d299241144460e49110a23712a4a894a658552324c5f78a6515f612a41788e508447088c79d510f85e249ca87fd11b26f64d3277ed0390a3e45c275dc5e727bd1c66171826f05e219249e692370e320a72739c7f524bd396632491b69c470b8c3fa87ff0e761bbc16982d1061e04a40f8824f046a23a23e0ce3f0382094c111c2230f81379e1378eba936315ec2b089b0990f0f9c95644038036100a3b2c2e505c6291a316c491190d15668cb930e884f172c2e78caa855319dc65d8deb05510dce284952c855319e464d95310cee32ec15491e90cf2326c6f482a9990a32bc33b8cbb0c5a175433c8c9b0d0a19d43418c7506d20d141548559084e0fe46489527196a3d0c1b98cc08ab331d41a28677197619e464d94e5098623bc4058e58884f321463a834529ca18b433b8cbb0baa15645fc86791936379c4778427194a064c0d38e72884f19dc65d91a30c590aa66428caf18ea0d141b4862d0cee32ec33c8c9b29ca0aa431d83f919221d946f78a6d084e12f42619347194a23bc22580651dfa388c244803b221d109ea7286771976) (q (ReplayFast.packedGroup 6 0x4a4651562b85d22242a18c0d528615436a869291189158a62e38dbca5ab4b1c96a5627913212c44505625a5d224da716c47f1c5953fe1a28c0ca9a319dc5aa5399a7322a1c2e38d38a96b52d458184b9113552d625b84b51131415ea7f84b729a13d6632b905694cb52d45328d2a81cf15741f8953f1b66154407385108f9f09bc3e7418f831e3d62b11c19323952f4633d867717a12cae323864916552ae62e985c5157134066808b0d14ee3014acd8b8cac4312bc98c561f98a2171c52a561d898a3c1ab0dc0ab1c25297eb0d8a5f0b8a299ab0dc5c70ba631bab0cc8ef097231d2496d61911fe12ac4965619897212b46735617870a3d22b0ac4b9095a2c1ab09c929095623e2529c2ed14a558462568ce2ac1f29d42588aa4ac172efc2588b8a831f063cb058cbf0b0226da5b7cb6f05c60ba45204b6f94b20b945b7560d8c92198c35f9604ac17063c2bf8585143158269b18da718822d0c555959b1785581e33d867717b15816b018e6c962f2c5c2558b02ac07187c2065601896e12bc43455ff85da0bac4ac55f9896e12bc49e55f584de43da946c4b72519063e998818eabe30b9c172885a9a2f115422d8d16abdb0b8c1748a3aabcf313c6de8ab7179e566e0f990f0aac7305422d8beea667041c0868322953b19ec33b8a3e95074ccc54184a9153953261a994c893a327442b78d40a547558c2e592a2aadf0ba417189570b022902a22c67b0cee2db2a1bd4370b0215bc6295159a2b215bc2b39445142145668ac8dc50b8a340aa96c0c1166d544e2278d5aa2b317042e58d0099df456467784b51a594d069a08d310962333a9a0c4af2681544633b8dd293a327442b389d493bf54242b389d1089e277aa84c9d5089e278a751d33507323a8aa7fc9b909722192a68c4b510c53a8e751869b0d2e13eaa32c5e504712aee2b78abaa1775194a548567217627d2a54d59b13f151962c0856f1b4611646a0544f8aba14dca8f92178a16485aa26c56f1b9950de50c8567134550a6a1485810ade35042578da2a85350642b389f5095e2742a0cc9f9095e2752a07c2e512b1325e68e858113b7276c64b53b3a83225aa9d4c459089e335a9a3c35b25f14a1e33d8ba6a50b2e5c2298b9aa4ab34d42298d20a49f53fc611844f182549269938459265d246648c8908a42f143406151d788d654427accf59281d473617482eb110d463e3408f30a31b294c1728b68a2b312bc2588ccaa25f29541728b6a9a33114c22c8d18a237173ca1b51078ba2123a7e3c4591f8e004287ec5610af64e7485dc45913a131a6623856f13411dde3bb8c6905ce0bb45174fdf897233227e3c56f139d29ae33d8a6a935f26bc4f94d97994e365a7d8c4b51a55365e503856f1b6d329e2b089b18af6283a4d7c56f1b2d04de92489b12492329c4d740ab87e612fc09b80ab05793e7631b82b49f03251455b806519fd26f625784b513793bf625589069df300f40bb4eb385d622d2711c2eb298932f608494a8995b0cdc8554caba75234aa64bc9c908a62732649c2e91471320e26583f5214e030c1b1842898fb538c08c4c799916113c63e4c6985d61dda0c7c18f0b0a31a2638c4a9095e2ed2634c579140d2fdea629089120d2dee253918e94d329a45bcc57b0ae6286211ac67b04692d762e990ba95fb02ec7844afb896212bc6644acf8cee36f2535c677179529a66e08581140d2996a5a84b71265261669d8581139d23961548adf112e2bcc40ec2eb1ec51df61fd85108ecf31a4afa88e48e230cdc98a4427884e068c28fc2750f2d109e1318b01055232bc65f88ef103a2fe42e482eb1cb212cc25b84ad194a579c6424263a6c6068e6608101960204040d1817317062994a3488ef195e1924353863f190a12dc131916b0cc641043fa85bf0b9e1e0463a90fb19360fa477e43cd8a3e40e2131cc8511de32bc32482630892113c64883cd084e09bca30873d0e220a7438cc0df087d098e13183cd85de3ac2131cc8511de19241e687f504c6197a1e6c73b0f02518409484271936324433f95091e6231d20d1c1730202106c0d18b0129ce18fc1548b83195e23bc5fc8719079a32945bc927303260fc42e7912318ea048c09487e519351c66477864905520f7c63a85cf0972098c8db46c1a31a44ba0d1cb010c92068c0b994e70c7e0aa45c18caf190a23bc5fc916b089e12dc64884272ade1cf437687f70e22128c4c2925f279a170c2ae8cb5038e32ec32b944e884f048c0948e331935068e0b994e70836040458081a3079b23bc5fc92171949068e5808649170632bc64288ef096e41042e783df18e905ce0b994690345098e2bd89b6834704040b981a3160219241548b83195e32148b58ca5095e198c3fa823514da098c35389b70af645e463a94d100e2456211ac2e52561068e0b9810103461a9ca8941a382e604045808649170632bc642826f03461324353863f055238ac4db8cbb0af6140432f91e90fea31d43f385df07d243ec64d417388360404580817317062fe411a83cd220a2de21e6c2e3099a42c492787f5031a1cec883946082e72c0420d81010c920aa45c18caf190a2fe417183cd22d63294858924f095e1fd40c693190e764ac42e7946114da31d40918071099e05ca1e6c4c90d4a0b8c31f82a91c5632ec2e183cd1cb24a1c251857b0d821bb438c43cd8952) (ReplayFast.packedGroup 6 0x277a504c4c31bfa01b4ae849f9819e13340b8497992f222ec1768a3a92f30b94173888681cf039c45d82eb16d125de9b18b6e92e73094a6c8c1492df4d8c8c648c192de2304172888c92df0b9c1768a409273300c17588f8926724e41758c408f5724cc1758c3a81cf0b8c17388d281af545407385670b02035c4bc951501ae53440c789f90aba039c2b3858112ee1eac75e933712e225bc754897293f3513c4bb49d1899a3ec24dec8bb09662efa4c2ccff0972251206bc0d712ef4dec073455788da59b206bc0d7031e155c2ae835b2669251e25a93a8925b26f44e684b11371035e2ab8b4d01ae4d844bb4557831e456407385812c8e063c2b387ab01ae282433b86490aad1eae2e08a091d7a511a1ebcd4b174e307c89f8a8e81af063c8ac80e70b02159c0c783d701ae283a34ad41f018a15be77a83ba81af068406687d10aba035c4e843d781ce16042b383d7141d039eb2380e72cca5454b23856f01ce063cb2b8695268e34c45a18ebd161e12c455d46958ade513c4bb40e78d2a039c2b79647031e251c33b955b1b7219243d580cf220a562c6b391f32c251eae6dc94a92c42261234ac0e70c92063c3d595bb2c9a15bcb238dc50cee155ea1490bb2631039e324856f2c8e063c31f89f91ada155c06a94312b16363449691bb093e1fd43318d411e0e1a540734d6d9b2e27e62b7944f12ee18fc3d58dc50cee591c438856f13f212cc24f87f50c9242ec3314d0380c20f022b7c56f2c3a591c2ae865d1ada340cb2594769a07591c0c78ea31a0535b61eb96471a07513450c456f8ade277eb239663143115bea8a9647279e063c241855d0f56277c06681a122061f4406b856f13a33af4a1780768adf063cb238d6d13a2371433b8ea907b615ba4efd6470c7e1eaca2783d713be21c44e88dc50cc612dc33b91b29577591c3d593632c0e4c64b2395150aba4cdcb2c40d786be035ca8f456f938615bc68149679576259a4fcc9f90ade368aa27c18f22b30d6ca274dc5ac8e28442b78dc48f57591c0c7855d2caa1eac8ac56559d7a50bc65b5613938615ec67d4d6793c615ec6b34c5398961584629528b8cc6476c3fa824f0e024a2c11c555785de4dae9b582249d472d342ae8287051a0414751537b8b0215cc50349859a7615ec4ea43d792ee0f5c0c749778aba25dc99b8b4d0f2e26125a6c55d0aa12616b23818f12ee325c4c285811d7a1574a178cb7169a18fcaab874b091e19dc4fb886f134a4dec4b25557aa2a1fdc89a90b112e526164bb855d266e5454b2396591a3a063c4bb8ebd0aba50bc65b8b4d2a224c624bbcb4d2c8e54542ab85810ae627cc500898512ee1164b354557969a591cb328649128e19dca548557263152a66dc94a908b215ec69d4db9acaa366a4a3d6471b7215ec5084557ac8e063ca8a855d0b7e4b944a3865708ea155c9224947ac8e59944a38d9b130a2d3468e8d6721621fd43fe87810db638f405d95ab1c02555a4a3d6470af6170c508414f829e0efa438c8710ace1604436493f928e159c49f5611ac2612e4b084d6d9ada15bc4f1566d87f249129d2d66d274a2c62b36c45908a62c5277ec12302b933ce95184591b4e17146794d319686116458f4947928e15844a14cc591ea3bf425c84ad19892d36b23818f24f259b46988ebd0ae629925a4d515169215845a6566d9a62159c696cd2d095e12dc49a4d2d9a5a12cc4865599ab32243c25a88fcab3312dc25c8ccc9dfb1a1434688f51dfa5662b35c649295959a659e84b31145511e2e0944690e321c42b78946acaf5454b2b897caccf171466d5665aa2a2d242bd897cacc715ec6e056619216536448d4d419a8215ec4fc845313c5597e1a29456ab57366c89989429a83366c2298d669a63350448884b31a61350625784b71271277e4ef856f2b563502b2ecb1b089e2ca2b2dc6470c922ca2b2cc6470c922cb2b2bc56f1699247661382eb123959562bd89f8aca70d6c691565181aa0a32a9bc47f084611fca9b80c2ac9f15845a8564d8aba592e2a89360ac931414ae353a5889e2c9a92ad25508b24e92b23c3d9031d58b62e78cccabdb481c702951381820a3265ec0d11c05155e2a886370aae06cc1468287197a08da4e0c9c110dd44be89782e905c628f24e0c06513812f465e88ab926314e7e22c8b9ca31b57b48c65283987612bc60a4fdfac5a3f7a68ccd192a2634b2655d28319552cae3228b2a9c0b18e413b82791dea38127d8c0db273d2bee57d8fb119d93f7e7ef890a94a7473452988d298d331a42b0857b13452226b23888905ce28f2b23c2ed05ca22f2b22cd3f08b2367ab21d5ff10c20ba442d55f7abce222417488d4abcf0bac1768a54963b2cfc22c8b1c9a0344fc5e34ab99572340287ed5e716953f1e1f495f6935f43f432e8fc7135d4e761768a449c5f02d47178288935f4e744d74db5a4a626b46da564185ca2d9ab1fc35d069a1faab1ecb132c7730341788b94ac7333fc25a8d3eac6f58dc58484b5163158de25884af160558d662284af183d5056a0a8a5cac672d1c22c8b22ac630a1c14780d70fd5500ea01828c862f505418b8a5c943b58c417482e3143958c656682e5143d589eb1384b309722c22b17d62f122a12d4481562f896e12e46695275a4ea12dc25a88c8a51b4a3458c84b3113558b625b84b511f158ae175962a9947)))) (q (q (ReplayFast.packedGroup 6 0x4c344c84ac18f3a504c508d0f515820c3a3cec9651422264412b879cad3b43d41788ba0ac5b58b469c4e8d8b8e3a32b4dc9752d0a2172b4cc3dd000544c63f58286a1d712bc89590eb02fe44c2b4bc99f133625644c182e52779582660d89772c115a5662090af2d0a2362b49c2e3254e47a45c85691a50659cab47c6770c7e21844cf914512b10d561aa87eaad1b14140e48cef86ea153a5e8d12f19de2f424abc2e305d2255ab45c59700055326a648002ad13178434e82ff29e23b6ab43c677256e2e741718e58a3270784825432da0ae07048c9881d245e29ba009c649297642c43fa863f0cee14043f3832d0fe6170c00991e9080e59c472c4013a1621fd43e688050c9252ec85f80330a02170c33b96591cb2004c49681c114694e369c6942cad0b12cc9f95683933647a44cc4ecf9d9e56e2938d27109195a0666684b11a5d29662e385c114b159fe950967d8d565542a99c5c12a6529262e385c5149134069b18d01155d582633b80d714b258242e393bcacf746dca5685c714b159e62e085c5181159de5b081f3149559d6529950d1ec6234ab39c0d712de46dab38c2e305d228cab37ca4905ca2d7ab36c26f080d07d68f494b917c9004e85887f30e621fd439d86490c7e09bca1690f103ea40e402380a7002558162e984b5067e5812b35cccd2112349214ac3e70c920a52b33d0b10fea1e043248677295a396485596668f0f17943c356658b8a2c3ab31c677296a127c510c5c70b8a2882b2bd3df297528de72993f305c628dab29c4b11cb12446488922f199d502e17582e9110110eeb2b8d66852b141491983750a9e0a5421d5349a692502ab0ac63f0fe61fd433b8c1b188212bca138c4aab4b585444c9089113d224e17582e31125546e17582e910ed485e52688cd184645162e394aa9be345146f85121a24228fa8a2d217228954667018b8e94ef581c8c78776947b29dc8c78a3ca98723cc8c788b4a71b050c90a40c981920eec7d986392881082e046820a9b1b18ec6c644278cba109a080c65d020145e6171938c8ac711648bc4137826e158a6e8c6451ba11b3632386cca1db185ca614f6188a643b2401c5c1100537767b08ddca45348a498a53378b1a4cdaa64c5972ca53d662c68f589d8319f476054bf898252fa7b0c50b29910b5e02d8f60855718fcad241b985ae06e2058c2ab01610d461fa835093db12bc4f644198c82106216ec65305b90c36346830ca4fb12e493e46118c2254629dec4af27791e9e05087a6841700bc10544d7830a135a2dac6770b6911163208444a9871a0ca8d49eb898227aaa58c5db29614df622a94c28edb176c3b65281896a4df2593c5c32501152e325854a8a072c142588b2686730ce42818524a5b71a9496d49199232116422989049f4f598c1738fa6acc722cc1728880a383470417682e5117d4aae1738876a38328fc173888a9d674704759964c9f6b1a347da861b255559664688a4b05ca2d82468c2e905c628d244ac89505da287a35ac6b511a1595e52682ed1199509e2809426959b2b341738894acab23441738b66ac9b47045b1491f921e536448f542787ce509c9ab5647ac42295c1728b6cac430ba41718a3e990f581c643930923d2584e52582ed1195321e28c868d05d20bac4419193190e2202b03d5f111920bb452455f185d20bac43f55d1ac562374abac2ed14b955beab78a5705da235aab7c2e905d6222aa68d43723d23902a54cba105c63062a1bd43716be0b9c464544fa88e2db417388d6a54f2e8c1718c1a9e07197c3fa87b90d1a1a2ca5d8f0327a24a9c1718bfaa89b313c1718bcea88f0bac17188bea86f0bac17188b091ff23c41758bfa8d0f035c343943725662f4c1a288fe95771a3455d5437a8520bac60f8eab181950a648191e912291a1e06b868728520bac60391e9183d50a606b88fd23d2243aa07c5e11c6d23fe60482eb11fd33e64a282eb189d1a1e345868701ae33e44a0922f18914f3e8468f4b0706421a2adc6390ab54dee06b900919c24fca1b8c333007e0dc2957d441255d105e31e8333082e0daa97ed4f10ba253ba974c80f1cb24272953c34306822e1269dcb13097222aa203c63f0a024acc20383ee9287312c69d881d128534866908c91089e3212911c67f07f214428d9cd2f0966243a8bacd3f22b312dc4a24d2188aa116c69050bb918a12b45de4fb19a7e12bc6cf4ea9a5fa129c256893c9d47234c2598c3a9bfb228c2568b349b8b234c2568c32967b2c6c2578b3c9a134a9c6844db990ee12cc5124da3961612c459e4d8d84ee030c8ba87ea97332e642538b9a9a1334246974d6d9a963d8c4a74d67981e3d8c4664c118e760f5c7b188c493bf3044607496792ce24ac25588fc92cf12b425c8ce492c74ba4b1284b919e121c6aa991b68d2b18fc24791b70e1e186432386490a4a2ca20c7c0d7236e4b0495992de81af277c0c780d70aba0b0c75641e383c6414206bc18f01ae591c34a896305da09144384695969a1e5c0c7453babe2217c1768956831f277c06b9647031e359c2f2855d285e50dc29d82eb06be1a54438496392ce159c2c089629acf035cb238d6712ee4d8c2c0956f281e260a6b3c71f0b0257fc42d82e92ae93506346922297a724441758c1a96d32f4c2b08bcc9327264c2bd8bcc968711b49224abbacc20bac4b949dfa6f6) (ReplayFast.packedGroup 6 0x10961ad87af084a1a6c98544eb80822d8461780d70c9227b492794bd16be19843fe86db0fea1e04b0a94ad17a230ec4b9815309d52f46a5e864901ae2d9e33087f30fea19dc31f953a96c3010433b864901ae18fc33087f513da52f45b0849f16c7170c6274b618c9227b492786610fea2d8461283dd27052d8632489ed189e52f492786490cc21fd43dc87f30cee18fc78594272c26390470190df021a04241ee8337047317841d4860b00c608e25afc6610fe61fd433b863f119a234ca1388ca93db19843fa87470c7e035423f94312b16454c062c147018920ee33b9144906b231c46688cb052a23522fdc677093e5314936428190c223649c388d4818b140433b87b90fce3c2c1f28ec8808f0a040ff819105c1010602084c9034219dc32480d70cba031402385fb019a05dc0b88e470c12000c8f68119106a390c52c91b7095220ec61c483d86a61faa41ac0d70c92010402380cd099206840b88e470c12197400180c50bf619dcb3c8c0d096a46da410c28d0c764f9a304c0cd099206840bb84831041011e020864901ae20d4202804727b6197c3fa87b90f02146c1ef84272512313a023c04107b6035c32488350082068433087f30fea03342028677008e182425a90a9180659b45af451b880a2fbc786851a906b031402084c90342192406b80cd02e2048c723883d106a27b49ed93630cbe2d84b3b87f504de55c24f6c1a108fa31f4929483d8906570c60f48358342390c41193db259a0a62411c1a1099205dc0368e432a6a11f4787925285335abc60a40c5808213240d0864901ae1a3433087f50f020a6426a85fb10464f6c066817702e2391c8f68119018a30bc41a85e31072505241dc5e30cfe457241cc68122b920de2f19101290520d634687f50f0242ac264817102461d1c41a90a917d64cac60648358eca4cecb3740c5818a0a3403683bb0c760cdc20693e72781208e26481a1090603340bb81711c8e208608c96b707b652022fdcc1f09ab13240d080cf08fa1ebc0b892531c8e0d9c9e4429989aa0a642278c2e8533192406b86610fea1fcc34686770c7e313ca138c2e808f035c02087b90e8e0a64324863f008e113c612938b17f9011e0238677284e313a26ac0d70082192433087f50f721d1c14c8c1509aa4f6cb5796572d59135632486610ff61acc26481a107c2120c60d80cd02e2391c08c828d13364e1c60b83a70aa10a6626481a12a6a033c23e8eed07ca05dc0b8925302460cdc7858c33216a0f1c6014047a7063092020cc4500824a4406b864917ea493c33b865d008e0a6425793bd295a13542fd8003185517ee32e83e72d66000c52c44d58c9219dc9de865d000659e214cd24f01ae192432f87fb0d7a19745e8800318361704300824f26de56e4525404780824a4406b864917ea493c32f87fd0db61fcc39887fb0d7a050432e868b09aa0a6400185eb00e227b431283e7008e20f461588390bf517ae34580d70cbe1ff436d87fb0d7a050433b93632c1217ec3009697225617ac04b82551042208c875429981ae19245fa924f0cbe1fec35e87fd0db64a4402084d50d1a1a2c3fa87810e0e0a6405d883517d22ff48e99257067e063461083c109864e9a41ac65f0ffa1b6c3fd86bd0fea1e040a0865d000620c499d8837106a2664604924b107318042f5912b012e43aa14cce3d0532350226ac68d0d16050432e8c0f107620e45f3800309aa306a020d29101ae19245fa924f0cbe1fd431f80411826308c1f38b6318023af461e850516cd2d8e5b18677261d2d8e06b86490cbe1fd43c0868d29b202ecb5b9363145f59045284041a522035c3248bf5249e197c3fe86db0fea19dc31f8b631d7a01040668c1f277a50742e3961f26c62934b248a2e80834a445b180d70c922fd4927865f0ffa1b6c3fd86b3019a0104a0e936328295076721818d22552d8e94880d70c922fd433b8b63019a2f449de96b714912f4633b8c0f283a2fea5b1d29101ae19245fa924f0cbe1fec35980cd00825adc9b18b632d6e4d8c06b868d0cbe1fd43c090ab07ce0cdc06b828d2a3e09b42c6923317a15ade062828d0c725ad613b96b19dea3eca020c0412d5b4d8cb2c4041818a0ab4036805506be0102156c5e5166e481c1568c1b133616349c38c16a5232fd494896ac97df30546128bef2676300ab57cbfb27a22f9ab56c0d70c92493c32f87f50c7e304c6118c3b07ce14045b3d03926c62d9a948c0d70c922fd492786772d5a5abcb588c15184a4ef41f392912d6701c44f656b181ae19dc2e19657277a4d8c5258e8d2d2d5abe06b924f0cbe1fcc3fa86770c7e1a34b57936312de5964a138b6396c60b9452656afacae01c460a8c2507ce27b2b56cbf5249e19dc32480d72d5a5abc60a8c030b8a4ef2b57c65f0fea19dc2e19383277a47cc5fd56ad81ae2fd4927868d189e192432f87f50c7e19dc3f993832a77509c60f538397fa4a646074bf5a4522fd2904d20925f20cdcaa087b90e8e3c2c9c1934722a7300c61d8c251d4a30ca5fad6ad189d20ce1b0931489ab449c2fd860109d613548a94831906220cc5fa8be523a654eca1a860102fe454e2f59152ad5b192406b96ab8e224acab54cdd916955a9e3248677236d5a969b18b9a922f245c8448df111e55a8e2e28e58ad434e1c613517b8cfe12f48bd569dad3a2a224b2c9652d3f)) (q (ReplayFast.packedGroup 6 0x582cb518b8a866b033432480d70cee170ca5d91b7125a0a3419a875fa3a24d0219ac33706690c2640292b50ebe091c1844cd7a6c6010417183630c922f3c06682e301ae52ec19b828d066a5a4c6568cc3973647a45c44cad8d16056219ac2770c7218ec9f4806d066a1faa1b1c363191703549884c7d81ae49fc8e691b698f311f48814b67a9024f4a1b1c3631be22d9a615c2f12369309e8a0931306ce501a5b3c0410c92035c3308363245226f406a80c90ffa1b6c33b92bf236e171c2e2887fa64e44cc43f49bd81aa2d9a265c4cb0b8e4b1c5528a3b12e7064c90a44cb8cee396426589bc86c70d8c4b944cb8cee18fcacd82f1154a49cc443436381aa0d44265836293bf048ca168bce86c70d8c989497393be035402080d712e6192406b867718424b048db8c258b8a33fa610c6770c92170ca5d8e59066e1294989497385d6035432486610fea1d1c4b9943108fe2f4448d88f90f563a944944bd18c7e03124b9c2eb0c9225cc4a249df8c92035cb5589df13f24d8c87e49f981aa0d446c691a52b164c5c72181130e71277e02095bb01ae192433087f50e76277ca169215024606344fc49df899a03543249313066e4acc5e784cd01aa4c4c34082752a0e4aba4cec65d120a1154471492781ae19dcb178e589197331c2298cc2884b112470988cd084a232a466c6490cc21fdc3fa86770c7e1714a6290891cb212c449348cb9196117422a8cd69197319c2298c6a906b1714917451b8c9219843fd86b30cee10ec2e2922f121a219441a851a8877332c6328cc30876141467748c787ce5aca43dc4b514e520d6482890d06ea238221dcccb039226e2208c4b117090c3668b8c7882b30c34367414f829e356422e8c8a829f1154657414799da114c66c40ddac16566cb0740d3866e3822020c6490082034c0a7814701ba19dc06b86610fea056452c88dd183e55d47b142ad93be0a020acc15927b6192433087f50f02179415684110a0e14e419b8c1f096e515c20a8c2b017652b47018eb288231fec3598c2113390ab62f293db0c9219843f987890ff61acc3fa8781119a232c41a88c726760f9c28388c90a7250841a98337082254820acc6490cc21fec35987f50f0219dc241887b055a296421d89df1d7a163493a8079236e584c22794d902b23e324efca590cee13ac7b1871f2bfe4e1caf342ad8bca560427584b7055a267661596a11339236682e8287069e0d7c3f5487b919a232c46c88610502113c2c6942f10f609ac12a906281bb11f426280d52352450406e940689d7306c60b93871335051e32489df01a6053c1f093db01ae197c3fa8041028e4b2c19b8c1f185e1e04ad788dc828f19249ed80d70cbe1fd433b88dd028e13ac52685c7087513ae32480d70cbe1fcc3c487fb0d6619dc5e884b709d6203c9a682952bed13ae06b85c72c3e0a5452341478c924f6c32f87f50f0245ec2758c21181e309c25b840f246602ec0a34c218ff61acc3fa87810c922f4425b95af17eb536419b80bb16c739a47d949df829e1774069847d0c6703548d486331c6d146e2829548829f053c627414d8e8e12dc60185fb029a4caa0a7c64901ae19843fa814f01a6277c28d83df084e52e460f451b8f021ee428d829893bf192428080d70b8619843fa814f008219dc31f8b631c060a3413687e713be59346b34b63985e1924069814f017601041ed80d70cc21fd43c0927529b2307a4efc3e7183d13ae9e089de829f034c020847d01aa131421184292b2a192419b83f507ca035406b863f0cc24acc3fa88d31b8a30cc0a7836386c654820a7c7470e0e300c2fd85c5075a053c85a43618f02417486f8287051e0cdc13c827701760344010841506a6232c72094c517f5034e275909f008219dc32480d70c7e197c3fa87fb0fe61acc3c48b6306c252f406992172ba246dc2e38a5910f6292c5239457052a0cdc965961e81a7034c6174bef997a380c05d80c11ac22fae19b83ba81a72d8c020864909d6035c84f8361297a19dc32e8beb01a646dca56967911b2306ca2b8337106d034ea5e909f0cbe1fd43c080d3051a380c31c8e41195a3eca069c68b0cba1224a5e909f0cbe1fec35787f50f0202ec06880c129b20eec5f38c131c822f4c19b912721be034c3678397133603cc21b81e71f412fae5b185e50082192427580d7213e197c3fa8361297a1fcc3c487fb0d661e04998883517a2515ca6c8be9866e02ec7124bd197ce305cb46899a86c303541b08bd10cee035c5b392e886c34b4496183611c112f460648df114912d9e0648e030eed03269e580c9051a45041b387ea96c7035c32484eb213e2d8c32f87f50f722d9c5f48c252512303a5b3c04116c6035c2758649213e313ca5e8b6696c71924275804116bf035c06a8bd1213e2d7c5b14bd1a5a2382419b92b31d452d8e06b867716c64ba25afc0d519f225ce32f87f50f724acc19b93131c06132ca7393d1286d13ae27580410cee192406b863f0cc21fd43fd86b312e6493c5af8bd11856485c2f2899d2b025a825e8d4bd0c9219843fe86db0ff61acc3fa87810cee0ab4b3d8781297a0ab438f96130d6a38f4b4793872bee3af4b03935123a6054c43d42ad855a0a3431c82792d690ab605d80d1018253641564b5fa97a192406b86772bda2d7c5b0d5d1236d2d7e1ee8a4892e713ac3d7c0d508fe) (q (ReplayFast.packedGroup 6 0x192402080d70cc21fd433b8fdf29760cb485f40dd86122a4419a83630c92010406b86610fea1e0439d867701ba0ed48c78a771cb2170c2e39399258e2a4c51d8347a71a536206ec67701ae49fc06e430995220d8c324804101ae19843ff86ef0fea1cec18485e529360d1c28d962f01321a1c25b88c48d0f192433087f50e7617943ff86ef1075146e32480d70cc21fd439d85e50ffe1bbca4d87810fee1a1c28d8099174d1a1e2f286770c7e2fd45cb8baf2a6622d228dc64901ae19dc9518911236d0d1e324804101ae19843fa873b061217943ff86ef29362a4419a83630ff61acc3c085f52bda0d1c998851b013222f228dc6490cc21fd439d85e50ffe1bbca4d87810c7e146c5fa8b97115e3acca628b8686130cd418483d30d0d20eea4d8ba68d0f2a441b1962e868f1294352917b25b64494a5982ff05e20d1c76d430995220cd41b1804101ae0c243438b7f1076170c2e08dc09077192433087f30fea19dc31f91b7103a2494a138cf88d0f131c3528f31231e359ca7882ff2d120d1e778811503990c26548833506c6192402080d70cc21fd43f98677061246ec8db82eb068e33e433b863f284e47a447943478082035c3248677237646dc54883630d0e2e32184c2110c92035c33087f50e7619dc8bd8309068e359c0738e590b8a499441d8ce3025250b21a3c64901ae19843fa87810cee18fc1a382eb298a20743f3c5c319fd0d1e16495e12cc253648f494c28613192433087f50f9a19dc31f92b7236e0bac17188ff1216241440b89070a0252ec85f83ed075a1f9c19d834704e309c41844a91866a231e0d080cd099220860b8828d10424d8c724483b8b8617145c5433586c6192402080d70cc21fd439d8335118e2aec5bb883b0eee2a44a60959b285a48545cf8149095e2212548c6490cc21fd433b91b70b8e2e7c6ac8ea30b8e2a4463e8a389d47064c90a8a449ab3171c43c888318fb0f9c2d64b9f946a22044b98a84907701041b18335118e2e7cafc8abb01ae2ddc32486610fea18fc5478915107634d25cfc0d700820d8c19a88c715762ddc2f186490cc21fd43c086772ba246dc2e38a8f172f380c05d80d10182105459b923896ef178c32486610ffe1bbc3fd86b30fea1e0439d949b0132530463e94ad117b2ddc5fa8bb2915f192433087f30f121fec35988b5115e0a5445e4b7797462e5caf6933116ee2624b468b9e813332f470180c11bba0eec1a9802103fe011c04c91572aa12aee55d8d589c4b05244404d5981ae3564346868914ca3894b0084b7095e4a5c4424e258cee3714b4289cd252e2a126e2c865252e22026acc64901ae19dc5ce91cd275646da5cec6490cc21fcc3fa86770c7e170ca818e5905d6502ca1388829577035c2f38abb173a192433087ff0dde1fd439d8baba93653025cec64901ae19843fa86771ace039c8db8b9d1b8a2eac48d89731ab137161f38bcf0b5b192431f85ac973b2e74aaf89731215359e32486610fe61fd433b863f0b86396472094271d652aee2f3864901ae19843ff86ef197a2aec34684a5254244740ff95da971b19dc8fc890b05d639625bfc67723f239645bac2eb12292aee2f3864901ae19843fa87810cee380c05d8abb236e170cb30928b0326557ca6c8d589577192433087f30fea1e0433b863f05d62aec48a94271249231e19a88c7146f178c9b0863904f209dc29c835306ca0082468ca35252e2622463c8d101ae01041b18335118e4d8c87e80d700820d8c19a88c726c6192433087f30fea1cec33b936104da101c1eb48d181ae01041b18335118e4d8c324867711a246dc2e190fc91a34d8c32480d70cc21fcc3fa86770c7e1a2cb2c896f284e28da463c0cd0c92390cb2b8071031a485470188c728ca0f5413448c7973a2efc4638baa866b0d8c02086770c92035c19a88d124f22dd45bf8777190e46da5bfc04106c60cd44688b7524f2192406b86610fea1e0433b8b7f25f646da5bfc2eb05d2502c44288832bc238f25bad2790c92035c33087ff0dde1fcc3c487fb0d661fd43c0873b0cee1794a4d8b7f18fa46dca5685c5170e2e145c895ed26622dd414a8b8c98fb39047598bf597ea42aa5bfd2790c92035c33087f50f0219dc65e8e03017603041dd8337082a31f45bf8d178d162446175886523a2244263ed2072662146a468c3630082035c33b88d126c631f46438cef9eea3962643c64901ae19843fa863f0b8e17149978a7114660f9c2d6d0f10b5a40e263ec8d100820ba4171936314892346066833506c6192402080d70cc21ffc37787f50e761974b5b85e5051a4d8ca4d86390a720cdc00188d116fe1d7e344875f12592dfe33b864901ae46dcb3392a291a319843fa87810d161a34468815916fe2ebc87492a691a32e6c8558ba8866b0d8c02086770c92035c19a927f002649e406ecc7d190e46da009d27f0cee192406b936300260374b394013819a192433087f50cee18fc280828d04da004c3f383e711a23964496929714de47cc5424335866a0d8c02080d719de345a6a0c7ab02b2250a68bd2790cee345c6128e589a2f0bac4a24cef86c60cd493c86490082035c33b85c3236e0baca144cd7a9724f44478433586c6192402080d70cc21fd439d86770c7e033466b9363066a33bca16921521e2048c0c68171094a3964b4385c50b5a571c66c4cef8cee) (ReplayFast.packedGroup 6 0x53e32480d7066a4b0c0a783350082035c0fa8c4e829b1e040a68e8483eb192432f87f30e621fd43e692c3085652ec85f880500660cb4a68827521be380cb4180f3037e0d5c0fa91e9067a4d5c1f2862507d636cca0b831886af192432f87f50f724764b57432d88d60cb219ac0410cee192406b9105066a0d5c9418c030b8a203a1abc041220a192406b865f0fea1ee413881f505310cd6324804102e6313a138c47526c218ec317843c82e7035c882865d26c24d8c31d862f1e0605cc23a843c82af474ca1a833f078205fcae28d60829f19dc31f865f101e1fd42fd926481bb068406687d102e2391c304949c818b19dc2e192b3081246da020c04101ba03140a7815704e10c96547844f153509c61ed8d20838706849564157829e035422495c2829f112432480d70cc21ffc37787fb0d661fd439d87050cee053c19a8fff15020ba42e3913f13b6396487a825323960bbc27181c3123253040ab936a83874d8cb52844f1751053e0a7865d07a231da0a7c4490c9203541ab947b259e053a062c0dd089201040e180c504e2051c19283630b8e1714997844f14e10d8e02080dd038611241388147018a0c9449382eb05d2502c2278882864b112406b80d51c26535c1b183250b8e171452f845514e10d8e17582e910fa115444143258c9219843fb87f50cee18fc72c876708aa245ca6284ad19a909c60e180dd0c92010406b86610fea1cec33b827115024924174913f1cb2251c93c9363250909c606280dd0892035c06a9103137a1092062c1c301ba1124324804101ae19843fa86770c7e49fc0628c8b028e09c4a0583251fbe371482b94c5252e29ba138c7b90cee207413841478342132406687d116ce05c2062c0c519562a0494b89da818b112432480d70cc21fd431f80d506c603140a343638892440a0e1c0dd0c92010406b86610fea19dc31f81c306c6123422783ef05d6531440e85c119b50fbe06e848d08b6113c02081c30892192406b86610ff61acc19a83ef06c60a542f2865d1242238c43385c12b024e1c48e8926891b010406e81c30892192406b86610ff61acc19a83ef06c60a542f292a3124e0bac5e9899d10ca560421dd38712190fbe0d080cd2b3e1f44b5b8e4729390d8e32480d70cc21fec3598335052a11243fa865d0c7e57b499883d706c6113c22d88e31c46319a1b1c6490cc21fec35987f50c7e2674711843a866b0a542f2865d18ee57b4ac08d1d13b64e1c68c429581aa03220e1c0dd0892192402080d70cc21fd43dc81c323760a5419a8363124e0bac5ba8271889e09c4479436381aa570a19ac29501ba192402080d70cc21fd439d80cd18f2567c091942d26c62e9c2278bb2861334fc2278d6a852b037422486490082035c33087f50612129414a8363028d0a5606e8309128e1a340e184490c92010406b86610ffe1bbc066829525660cdc929936313b6347461592848387084406e84490082035c32e85e1066a45ec1eb863303860cee3448cc48387192433087f50e7619dc0e182e3285a39642e185c524ca04a467141c38c9219843fa87b90cee18fc0e1844f06760baca62881d0b86336219dd4c304e34e2c48d41c38c9219843fa87cd0fe619dc31f92b7236e0bac47f8817120a242c43289070a024acc86081c307da0eb419d827107dd0f5e8bd85e1019a0f849dd9004866b0374224864901ae0c24252833525820d8e93c92b301aa4e8a19ac0dd0612251c22486490082035c33087ff0dde1fd439d80cd052a4acc19b925326c6526c942430981ba1124324804101ae19843fa86770612051c2e191b705d62464196c63f01aa03120a3c63f1f2a0baca6281468613037422486490082035c33087f50f7219dc06682950b86140495991b7066e0b8c9299363250a5474ab24295829e56ec65540dd8082035c5488309052a037419684b70c9219843fd86bd112242944a9432d86122a4406e829506c6192402080d70cc21ffc37787f50e761c14113c3d7122a2a3c6a782138d121a348aa825702ae089c109822481bb0a54344868d01ba0c24548833506c6192402080d70cc21fd433b86a5065a463c1a384b71122566c60843478c92035c33087f50e760f5a196c4a50d121974662867f1d4d0a5606e830915220cd41b186490082035c33087f50f021cec14a832d0bc60d1c2e385c1235a2a5c44694d9271a2e5c52043478cee19248db8e5305d62242196c64901ae19843fa8677196e0c948db881d065a1c7c241826b2122418c246858d2bed0a5606e830915220cd41b186490082035c33087f50f021cec33b83e1052a0ed48c78a771cb2171c1eb8d59148a0d1c54d42958c92035c33087f30f121fec35987f50f0219dc192832d0b8e17146438a5f14e20b248748295066e4b2c51e432d8c9219843fa8781236e394c40e95f110fa4cec441432581ae4cbca0591b681bb0c24548833506c6192402080d701ba4b94196851b064a4564457d4b90d0f0f6c21343258a360ed406b804106c62a4418480dd25ca0cb4346833509be192433087ff0dde1fd439d8d3f0d0e22bc256832511a122be459959b11011a1e32e8e0321be0344082810d1b8a0f6c2d380731fd2055c7c6421383e22024177830f0426522228dc0d700820d8c548830901ba4b94b17832d8cee19248db8b9d2399037619a83df15220d8c06e86890612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297a0b9c6490eee05cc17582e9110a1164af7940a82e71ad422e8459269a584c1f880d528a6119c19b92b314a5053e0ac80130082192406b9363220a06fc0b986610fea1cec0a7823902a6087c5394239950a44fcb52414f8c9219843fa873b08b2053c537821fa27e55920dfd65908b228bc1718c9282b3004c020867701ae05640df821f24f239642e185c10b8a33cc11c8ced198e57b422d8c6a8473171422e845918ca57b495b421f81ae112406a82951e0e57646fc84a5119a0cdc6ec8cfe837f056400980410c92035c0df82eb0cc21fd43fd87b90d66087c11c890911ee116c9c588e70f5621a4af6933712664e1c49a42398c9219843fd86b305d6112422e845911c22194118890b2bda4cdc21d8bd284630bac720886504ea192434592b3066e0a3486f810904724d945e9421f81ae112406a82951bf20cdc9598cf8837f197432481bf191e19843fa87fb0f721acc10f845918024e2c4cf94f52bda4cdc49993871879087e32486610ff61acc32e81bf191e1124720821f29ea57b499b84ea843f32f413a86490cc21fec35992b3066e0a3486f810901e608e4134806309d608c40ff83fc837f112406a8df9066e0a549598c4e82b30104009864901ae441406681730cc21fd43ff873b0dde05640df85e52d6e4d8ca4d821c837f192433087ff0dde1fcc39887f50f7219dc0df92691cb233844968de1043e03140a98cec843f34ac5cd8f3b05e249ac9e641bf88b20d5a0acc17305c60334020910500260564701821c82e7004c02091050cba323c0acc2710081053e33b85c52ca5004e02086770c92035c0a78159002657440b9927925f6203a0b9d0b10ffa1b6c33b864901ae035478395d9094a233440785c710fd004e0ac814f008219dc06b9363220a004c0df8cef01ae053c0ac93630082441400981bf043e42c43f987310856171c993932f196e28cc4ad826f28fe05cc55c952f1ce9087e33b85c502a639642588a852b362e6a0dfc6490cba0b8c1748957147232b41968b6e82e742c43fa873b0b8e4cbc51982f1285a48542d68e7907d23e3a0acc14f21621ffc37787fb0d5e1fd43c087070e7619dc32480d702b205cc2f28295293649e40df880f0b8a087c19e819306310cf66638b9717110c6693c90b10fea1cec2f287ff0dde526c324928b0176055210fc8b1172e23c20dfc29524f21794175821f037e50dc5cb88fe837f0bac14a85e501ae32b40df90af172e2f4a10fc909172e22e20dfd331052a506c0ea95ed0d1606fc1b188b2837f57b414a85e5197a380c86f8b970a5e0304086886511c20eec19b91b082e7056402086770c92035c0b981bf24f2203c2e18c24837f035461095d9119a33fa0b9c1590082053c85887f30e621fd433b864901ae1a2c175821f06c232f40df81731a2e47a46a041bf8c920d8413a86810d1a10ac49c881510c623fca5d90bf037e4d5c1a4833d07ca18941f5828d063203040e4851111f505ce324836105d6084485887fd0db61fd43c087070f720fbc175868d0d160e5c0b987aa87df251423a82750c9252ec19b828d21be042411c4173872e242c47491d3067e0f040ca81731ac10e5e66b91e911c10d86a6880e6843f1a34345870701ae11ac06a95d91bf22f4419b893926fe24a20b9c40d0056019c1f5913a82b301040a790b10ffe1bbc3fa87810e76192406b865d220a03340b985e5066a5adc146949b26c6338431c8fb3066e000c0ac937b295a55e20acc68b043e45c45dc81591769087e34592a702b22e6a0b9c041220a053c33b80d702e6087c8dd875f1cb1087e06b814f008244140b985e1043e0d5c3248cff0cee035c2e194bb277a09c436f43578cee4adc677421fa1621ffc37787f50e7619dc32485c502a6396467084b11bc234aca4d8cc282e701040a7864902e60b8c346821f19fe050485887f50e8e1e0409583571b0504ae1f48e8522e24cac1d68495006202740c2812a86af575c5e7421fa20a34fa0a9c6770b8a12d472c414f8cee192406b81531492053c96195d1101d053e0a98a49008219dc32480d7220a197c3fa814f101e07d45fd84b11825053e06b864902a64d8c33b8041220a29240a796970cbe1fec35987f50e0e197434696592cde0cb44bb9387225e4cdc3b285eb067e29441e0821f0d9d0cb600185dd08ea4cdc2cb912f039239dc81f4153865a4b0c33b864901ae054c40782818b8a30320a9c63f065a4b0c0a782950c92035c32f87f506c21ff436d87fb0d7a1e0438385e5008208443458281072e0d5c1f7868b25862e5cb2a94e702ae474c19f815308290fbe14a8c1e86af0a54998941b03ae0d5a1cbc295180250dc5f78bfa86af0a54a0d868b258617941ab8b9706c74fa4a7380611ea90d5e99882950bca39044cd8c17197a380c0e4852f021204347f88f2c85030a54324865f0fea1fec35987810bca19dcaf69337050213ac8208b9713062dac9c39694865b01040a7864901ae19740a09105019a0a34b5b8e030c7209dc32f8fb30fea1fec3fe83370d5e1af436d83350f020d5c2e292d30e0e19dc31f832d093d0d5e5fd917117fd0cb6969821101ae1a2c196917117fe30c40ab8d0327d10cd6066828d0c6a5adc2f284c30d3a000c355432d8d1a1a2c6098bfb17ce50d48e98397078205fc011877483eb18fc24f93bd096a30020abc1571061) (ReplayFast.packedGroup 6 0x4c02086770c92035c14080c506ae0f7c3bb90ef06c246dc2e185c7273253cc26543618c9219843fa873b0fe619dc53294c104de0bc4a16913f080e3894a51435785020d5c020801307be054c14080c50c92035c33087f50e7619dc1b083eb12de4ef41eb43eb8c921974a5c83dd03450f5e5df913f15490d860208013220a054c1408347018b035c9b183df018a0d5e2e193aa818b43bc33b82ad018a47345328e58818b192433087f50cee2074a5c83571cb24ef40629601273622121abc3dd10f90ab613a86490cc21fd43dc86772816396453292a11c0603440608dc5244612cc95d8d2c8503004c1ef835701ae01040098153055a177c32486610ffe1bbc3fa873b21de2eac1b082810d16170ca7894a3128a0e5e0c98d9e8503192433087f50e761ffc37785df21de2eac3de828086c3035c33b8e4106c246da140c6490cc21fd433b881d1cb20b8c07388b711720fa422c828086af004c1ef80d70082004c0a982ad0c9219843fe86db06ae0e5c34485c3128a536c6cf439786ae035c32486610fea19dc40e8e0301761e0449e95850f7a24c21abd0ef01ae0d5c1b0c5c31a7d0d5e877867706ae0bacab58e5886af43bc48a42ad8c9219843fa873b099e01c41189363043f03344ef817482a7004c02090ef02a60d5c10f82ad14b21ddc33b864901ae46dc60f84b711b90ab606b86490082004c877815306ae087c1ef94bd0eee19dc1b0421f86ae004c10f8153008243bc06b839704ea1a042f186490cba19843fa87fb0f021acc15686571d7a141c31e83e507f2380c41b80bb066e307c2099377096e233a1cbc35702a6010400980d70c9243bc8c794bd0cee57441b0d1b70b8e29721abc21f146e004a138c7b306c1087e0a98041002643bc1ab821f0eee543433b864901ae19848db87f3189e307c25b840704de22b210fc04100260d5c0a990ef0cee192406b86610fea087cb3a8c14843f19240208013043e463c138421f86ae054c020801321de1924a5e950d0cee087a1abc013008203341ab847106c71ecc9b1836187b640121abc15326c65434020801321de19dc32480d706ae5a5c94b8a5c86af5434b4841538082004c0a98349865a034406083bb06a61fac14380f3021a10fa196c5e7051a0cb431c9200867b02ec06880c117d61052196c28d2a4218e4a1043199d0a2fa48b841538082004c0a983df189e1924138d0ef115e307a0a9c0d70082004c0a98270850318fc32f832d0fe909c606b8271189e192433087f521de197431f916521de52f42e187bd065a0fa41408318865b140433b953926ad0c66467856d16c90a0613a935707d230e2138d0ef183d054e51b83d50c9219740e1910504e208c4b3e815284e319843fd86bd183647e47674231a7be4aca0a9cc3b186605361f496b280270104009814d037e054c1388cb70cee192410fc0d716c106fe23881a1099203343e88171290204643d98e03226d054e00980412c3a05340a987b32ba24ae406b867725f639620a9c6a508e2068426484fa829b010400986770c92035c32e814d0cc21fd43ff873b0f021bbc0df85e52c3a087c3d9949b02a609c41188e590b8217149518ce7172208e613a8cbd1c0654b49bb42318c92035c33087f50e7617943ff86ef29361eccb0e87cd0f020bac48a89030bca254c4988239075a4cdc77d894a82a719240a680d70cc21fd439d8041037e17943ff86ef2936004c32e821f0f6658743c087f70c7e57b4140823102a623d463a8b950533116c5cb42318462334a140c6490cc21fd43c0868d05d6245411cc8c52afa2e5a118c5c517ed06fe324814d01ae19843fa87b90082004c23886772c3a08c48dd823904e2396417581bf19f24e2c4814271ac3a58ba11cc01300825874324814d01ae19843fa87470e761ee4066959f024650b411c828104e2054a140c6490cc21fd439d8123285a4d8c5ca4271a7164caca268de11b0508e69b18ba68463053406b8041002611c433b917b07ae08c447a82391cb2054c3f3423991ea192433087f50f720bac17183e1047224e494488de84731d1c3c087b9271623a4494845b025508c6020801308e20f5c8bd961d029a035c33b92b7037e4ae472c41bf8c9219843fa87b905d6242c1188cd711c1053e1f08002829b010400981bf0cba087c0a79275029a19dc06b82811cb1087e23880cd07ae1e1c9b096b70b4a18ec92241bf829a053c06b81bf047249d20dfd26f2d4d02b62f2868104ea32f4701852f0182011c05685110b4905360df814d0bca08e40a7864901ae198434687f50f0223741738c1f16e62e5c22d8bf8837f053402080130c92035c99b95ed0cc21fd43e687b3037d053611c814f0026010432480d7043e198432480d70fea1ecc3dc8299029a52e49c58be4829b1ee414c863f11a6558c0a68c32843f08e40a780130082192406b82710cc230343fa87b9043e1f343a384710f66307c9c580e7186609d465e83ad26563bec0918c4705c249140ff8c7b087d09c61f0801284730104009814f01ae491c066959f02461fd43a387b3181a4d0c60f421f9836312c9c58c08837f303461c8c61268a315a0b9c3412ba9056625c84ab119d053e009961d0081004e020867701ae004c0ac814f02e606fc92492791cb106fe06b81bf08ba4c9c72c84a51e0d06fe06b80d51e0e129472c927f08ce)) (q (ReplayFast.packedGroup 6 0x35c33087f50c7e054c67884b30ada54620a9c2eb01aa192406b86610ffa1b6c3fa87b90fee12e472c83d71c1250c419b81532bb2063a1ebce0320110d8614a80d711fa250464585cf2c4a57bc45f9447047319ec72c418f83264b648e940a7818a004c32488d7180e12e405385e5031e0a5460c836118521ecc61a93050472172c62c95ed26622fcc4d28c5108b6560c35f831884730a5460c85e501ae19848db87f5289e1e0411c43618c92035c1a4c44f03eb444c5fa418f814e031400988d7180e12e432480d7187e0a5460c84590cbe1fd43c0833d17de0a34a22944f0c7209dc0fa8fb30b9631643f193e8814f031400988d7180e12e462485cf031e029cb0e8c19068a235c32480d70c7e19843fa856d044e57845b642278f721e0429286210825029e0c78013180e312432480d71852322c053418f8026301c62485cf018a192406b8c3f1c2230641138c2908d63c1c06a84bf1bf24c1419b818f1c06513a113c01301ae192461f8e111832173c06288d7097218fc229865f0fea15b4af78b6c818b004c32480d7008219843fa873b019a03142678071044e05d2156c4592255031606280130082192406b86610fea033439d959f044f048ca16936317b9084e5d081351a490316009864901ae19843fa87810cba03148828213044e33c46668459220a33342f2833506323392113c2130026010432480d70cc21fd406687ff0dde1cec32e82270b961794b5b93632936000c5ec422784261794324804101ae19843ff86ef0fea1cec009822726c609c6a4d8bc0844f084c2f280c5220a004c020864901ae19843fa80cd0ffe1bbc3c0873b0cba12c41138459066a2fbca4d8319176d089e06b82268427004c68680c5220a004c020864901ae19843fa80cd0f721fdc1098d991a5e173c1a284b502a5084e00982130b9e36f2109c4b1018a4414009864901ae03341098459044f4f0c8db8e032951084e25880c50026192406b8213220a192406b80cd1c062e84a549490818b004c02080c5044e0ab467884af04e10ab606284b5044e192406b86610fea1e0400982ad1aba0d1e2278bf4855b12d4020801304e311642f2864901ae19843ff86ef0fea1e0439d8bef17ea526c5d642278026343432480d70cc21fd43c080c50026089c6ae950b1b31089e32480d7042738446de40c58026031414a8d4a818b192406b8013018a34bc6668d1b2c5a12c4066821314122e84a54867b236d084e06b8f611a49054e6cc8419051a0b8c13a8bc0818b13340678041002634341de9313066e03142588daa818b192406b86610fea1ee43fb8dbd051a106413a82e317b9029e60c844f23d1010662e80138c92035c33b80410026054c33087f50ff61af405380c50426475c1388227055a170440e90a511210ab60208153014e0314109801323ae09c4113864901ae19843fa867712a64bac40e42278c92035c33087ff0dde1fd439d87050cee502c8d682271cb109c60098a370427054c06280a725ca035c13882ad0026192433083d7002601040a980a7018a09c487792e50c92035c33087ff0dde1fd43828677281639641a383eb122a084c54743478c9219843fa867712862a2c94b89d4855b01040098153014e031413890ef25ca192406b86610fea19dc156881d068e39649de8a65110a4a5cb00434782a60314138962a855b0ab4a05836107f909c60098041019a4d8c1a3847104e10d1e02081530c92035c33087f5014e03149b1910525ca1cec33b83470e164ef468040c5802601041a480c487df03cc21f421d819a0cb2062c0130082029c0a980d7018a08741f786490cc2179c877843b07d60f5e3fa88af07ad0fae32486610ffe1bbc3fa873b1c820fac1fe443b8c9219843ff86ef0fea1cec33b8bab07fa102472c85c30b8247ec8fe8bcd08b225ca204c2eb05c623121fec6771c8247e472c43eb974e245410fd42d02920faa10ec0c500260104053864902a6035c33087f5043a087c45783d707df1704aad43d78cee20744a2421f880a192433087fd0db619dc32e821f07ae59fc8db43d78d12170c2e091fb08b256aa10fccbd0c9219743558cf92aa24acca5c8337084e437c701847501e6042402383fd27fd087606280130082029c0a980d70cee43bc8fc821d122a0bac72c84ad0f6634a210ed0ef23f219dc32e821d2cfe396210ed1f90c920bac5e9936510c9031600980a70c92054c06b86610fea1cec267823100e2087c2f3865d0d02070c47540a78c92054c06b86610ffe1bbc0098041085603148eb83d7043a0fbc3bb83df081210ec90794a3155e192433087f30e621fd433b8459277a064c0538878887722045428a35084b064c91a44098c9219843fa873b0cee171c89f94c11cb10fbe00980c50cba5a62053c73b05e250b490a8179014d08761eb8041002603148eb85df0c92054c06b86610ffe1bbc3fa87810e761974b4c83ef2bda0cb4a4d83df043a530419e40a78e761924137942d0b5a0a7405383e90ea50fbe8eb85df0c9219843ff86ef0fea1cec41d43eba9da0c421ebc0c5002619240a980d7008219dc9b183d707be0facafc95d1236e171c55780d70c9219dc8db85c70cc21ff436d8459226622421f5d36307be475c32480d70cee502c69a83eb236e171c54743eb896624521ebc013018a0d5e9b18098850347b479440c582a6) (q (ReplayFast.packedGroup 6 0x57bc60c84592bc50526009865d01a6029c32480d726c6591c0a481530cc21fec3ff86bd0dde060cb4c879d14220bc451f90a517b1060e914826282a730fc25784b1183220cc6034149814e004c9b1964701a6033432e864901ae052433087ff0dde054cb4c8ac082a7192406b86610ffe1bbc3fe86db0fe61cc43fa873b26c605040a98e5922424c9c13782f1285a428c9e68311061e0a74091823b035e06340ca821703f205c439184cd0f4e49242724153a6c649ea0a4c0a700264d8cb2380d30cba192406b8a57288a46dc82285cd2d323162069c0a70026192406b863f008219843fa87ff0e761bbc06981492ade054c4a08ab1031e060c5e582f1214615b4138c217061d063e25b84ad1a7256546c041838306035c5678e5882a7029c009814901a6192402080d70cc21ffc37787f50e761ee40a9818f06c2129413883d707fa12dc1de43d781aa11f421483370a5a3ae4b4f43618026029c02080d30292054cab7864901ae19843fa8e5907ae39aa0a9d56f0c92035c33087ff0dde1fd4382818302a609c4af7836121ea094c0e0937086c321bc25b89d284e3222c25b84ad1512565454f4183a4fe463c97241538c92035c33087f51cd62b140e08a148293034c324804101ae19843fa873b0026068426480cd02e2048ca1681491c062f2a0a4c0410c92035c33087f50e76033406981a1099205c4091942d0fa2018438280a700264d8c13840d38c92010406b86610ffe1bbc053801301a605244a08ab11b32064c8e58a00829355bc32480d70cc21ffc37787f30e621fd439d815307d60d8496f848b083209bc178942d21464f34188829d03060524050888b025a4c3487a86f923361b0220cc8bf09662f021f5c0d70ba24b545548a3f032655fa1b0d56f0c92035c33087ff0dde1fd439d8e6b236e2a740e0896482a755bc32480d70cc21fd40c781530d0a57bc8d9881d095e24da0c7c5d11589054e06b8e6b2bde063c0e089f702a6274a0c7c0d71552054c54440d38c92010406b86610ffe1bbc3fa873b014e004c06693632c42034c5e58a6b15620bc4a1690a31cae0c3c0918217031a46dc252817081a7029c009804126c65884066864901ae19843ff86ef0fea1cec06984cf06c2063c344868507d60ff42578bc105e250b49788e5687fb192406b86610ffe1bbcb4e89d287d7035c55493bd1511063e00980a700824d8cb10864907d61a0c0c743eb81ae19843fa8e6b236e0f5e33d8a9d038226421b0c0cd01a60d461a88d8d102509c651f8eef1321063e32480d70cc21fd4a818ac481a74d8cb10864901ae19843fa87b924fe034c0c791b704c75a0425a84af19e1063e30e867b06c22e3a069d27f26c65884066864901ae19843ff86ef0fea1cec382865d27f6034c97083f31c12384caa0938f066e4c6c224826300c254ac0918965285a3bbc51f40d38c92035c3308e59031e034c804421f8cc2063e3fa87f70f721062092d445236d031687691b6814f004c32480d7018a029c2f38125052a0cb404c80bb018203441dd833706b2063c33087f50ffe1cec3c086ef293622fc5d08b7d096e116c20a418f852a035c46b8c1917e612dc22d91130679049605380c50026192406b8125008219843fa87ff0e761bbc0c78271288e0ef41eb84b7043e2e821ebc013018a029c0928041031e09c406b944724f63964aac8dd3014e0f7c09243bd8026253a138c94f1a9636f425b82eb231e192406b86610fea1ee43fb8dd30b9210641a18686831f035423e9241031e005c641418f81aa0d44a904125814e031410880130082063ca23827107ae0ef432480d70cc21ffc37787f30e621fd43c0873b07d634bc5e0826f05e250b485193cd053a0c440c1812503fa050c39094d922c50fae06b81932826528a1ebd4470c92035c33087f30e621fd439d863f1282243c49b88bf08b212bc33d826f05e250b485193cd086a0a740c180a103fa46bc07142718c92035c33087ff0dde1fd439d865d01aa43bcac581a324a2253c1eb85e704e10f5e0c9921517b9063e0208013018a57bc0c7894e877b12dc2598d2e831f36ac324819301ae19843fe86db055a352a0a9c4592bc64ef2053c0c50026192406b80a70cc21fd43ff873b0f021bbc0a99599031e1794a4d83bd05d60f5c6668b8f172e32f4701911d08b603040ff856f18dd0f5e00980c50c92029c06b86610fea1e040a9818f0e7617943ff86ef29360ef4acc83d70b960fac1fe8ba117b257b48bd8b7d176e10ee22d831887fb192400980a7018a054cacc818f01ae19843fa873b0bca1ffc377949b0f020ef41f582eb197a09d4701911d018207fc59b83bb1dea0ff45cb937708b64f743d98c9487fb004c6a543eb81ae19843fe86db07d62e845e0819308b2474a1f5c2eb0bca035c33087ff0dde1fd43c08cbd1c06447405d80c103fe0eec77a8ff7067a4a2c0c98d2e87af035c1758e590c9249ec30f80d70cc21fd43c08cbd1c0602ec06083bb066e104c9e143bd8bca566448788bf17de32f413a8e03126e02ec060891f166e1ecc9bb892a831f063c0098d0c831f0ef40098d0d014e035c00980c50c9219843fa87f702a6063c17595991cb218743dc8dbd2a3a352a1b0cba12a3a2f2a0c7d5990f7223f44a0890f0b9e0d1411384190176380ca23415386c2322c14a8153077a34320a9c0d50c92) (ReplayFast.packedGroup 6 0x198495987f50f724d8c0a682e306320d145684157ad522d2c1a28b12829b2b849c58ae28193322c020c14d019201040098df1146e4a320a6c0410026055c06b8013008203240a68161167a066c2578a251d1a25d20cdca231d1a25c20b0c0d700260104064814d0d121a3433b81612cd236e4746969a82c303541a8414d829a055eb1990ef01aa562c84e414d894a19940a687f501aa27e43dc96691e160cdc989414d8cca1fd43dc928d296e2cf2069c32d20ba0a1c068883c81930104009867701ae19740648df101a6055c0a6819b1d7a2c7432291b70b8e07e20a6c01301ae010406480d302ae37c433b865d0cca4fcc3fe85c714521b6c5118a1f144a5a640b0887681a737c42f186770cba0cb405d80cd0182034404c83bb04760cdc1ac819b0cca4fcc3fa85c10f0210545718b1911362c7c0c9928b26624c92064c2310192004c33b80d7029a05242e180d2829b0324009867701ae0532118c0c90082004c33b80d721de0354ac5909d029b4fcc2e18b4a8193010400980d702ae03240a6831908b208c20a6c14d04632b9c1758360829b197433287f50632053411d827515de0bac45193571f6a0fa444b889f26b655420a6c0cd2d66053430d823115d22cd41718dff15b10c6657182eb05c6226c9b18ad283072b8c58d8b1505d6191c118889a82af049413140c9808243bc4fc81828083004c02080c92c6e48a4b1340c98192055c009963282af035c00980410192055c33b865d27e619942df85c10b8a28843fa8b0f16061e0419e8e03051a506c18c863927d22c1c7d983350fc5055e0648041002619740ab93a503360ef413185e52bda4cdc6988b1d24e2200a1dec125019a5ada0abc0d70cca1a2c06480130cee1fd40ab8b1915ce20741b0c2e311424d8c56b41578fea1e0406480410026055c131823b17de09c657182eb1135055e3fa878101920104009865d024a17949b1815705c62b4c18c833515a9055e0208013024a033432e96b7042205043fe86db0ff61af43fa87810e0e1a2c06480d715c22b8c00181568193032402080130cee035c13880d5052a28849f984491c2621c42338df9066e0d84578845d16110d8633b863f06c222845128b33075a49f21b0c6770c7e171425086d108ba4dfc57b42718cee19749a39105213a4fcc2e085c529922c3a064c0410026032414a82628193004c06780c90249010600980d7008258dcb139105019e140c32382711c26382422483372976368a138d30125e908ee4498acc83f33a5451240418cee004c05380d700824fccb1980d70026010433b80a727e6112406a88711bf20cdcb5440418082004c06b81f90475098ea8d8894847708ec17588a11132228c2b1889a84772b9c5708ae90ac62b8a0fcc041002607e457741838026060c0fcd5ef1125060e06b930913da2d7a020c04101ae004c06680a70cee4fccb1993f30892441492983370d2904969b18a1c8083035c009804105c604949b18ad315ae2b642b18ad082934a4c58d412b82922c6c0958b34829347a47018ad2824b03342669313066e441400980d72aa64acc5a5404195c2010457440d3ac664fca053c5c30b8a2c2a020cae70ac62b8c8828ae52612114c90494bb06822b7a009c01301a6060c0a480410c92035c33087f51be21a14344868d1ad90106324818301ae010433087ff0dde034c0a48df10d1a049405380130cba0684066969904762b020a4c183024a034c009864901ae18fc0fc86610fea1fdc39d81492b3256544b34149894a068406681491c9e05c211dd0a9277105260d08149047642a45c784b5174108ee344868d278a59aa0fccc07095612e425a8c3511ae4e5460c4183814e004c02081f9030655bc56292eb0c92035c33087fb0d7a1fdc31f848f214a5442109c1c91d2d060e0698a37030507e60c183df0249060e324804101ae19843ff86ef0fea1c143fb80a7002618fc0c1956f03f232dc247867b158a34345ee894f1ba6019412b822526da0c3a0fcc0a725f6049435280a70026060cab7864901ae19843fb80d30c7e123c33a95c925e5060e324804101ae19843fa87810e76049406980a7002619740d084c9019a06fc0a48171028e048c2248483285a000c65b818305d2394c33c82a9042658145c790a919c9060e53c8a89152a4cec53341499d221352092c0d30026052409289631be2054e8d984af096e24da092c0a700260524ab780d30c92035c09280410cc21fd43ff873b0dde37c40fc81831cb2054c5e08aa905e209c485141538c92035c33087ff0dde08ec0a98459129e064c8e59215132108ee51f8425111507e66d58df10c92035c33087ff0dde1fd43c085e302a611645cb418f83260ab20a9c90f1512588c4e94125814e004c0a4956f0c92035c09286610fea1ffc39d86ef02a6060c72c9121264e0bc48518311061e064c10b888a8307192406b86610ffe1bbc33d8a9d117e2f040c991cb1321054e32480d70cc21fd43c080d3014e054c2df95ef265e49245cb4161832644aa0a9c6490026035c09286610ffe1bbc3fa8705014e0524ab78e592bde2b140a9893713ee33c487a825300ca555a0a9c64901ae19843ff86ef0fea1c04af080d702a6243c22c8e7082a7064c8e589c102c104960538013029255bc32480d714ae411409281490026029c52b9045187e55bc32480d7236e)))) (q (q (ReplayFast.packedGroup 6 0x192465b80d70cee14ec40740e1860e03821b0cdbb051d0d1e14780d101a601d4a32433d8f4a470a18cc28704ee0a3c3d280d1063205641f18335906e0d4ca2a4319a1be1e9424483051d6102c614480b1022d09768d08cbe833b024c0ce4223807e0a3a0fcc9c5075a27ba0dfc1c10445038618c8335037e330419a80e104ba3542070c2c30d520cd41a383611dc607e4070850724ee35444aa8d79051e02ec19e836286c335441b0825d889a35e20dfc319066a330418c834708920cd412e83610a0e2554224833505861aa433b828f0176042c0fb80e124ee3544321833d06c633740df8a9886c70f9c2e0867721be17e43bc43619aa2255425b8361276e370a1b0c3e71af1097616181a509be086c7748fdd06c203841b1828f01a2042c07a80751e8a3ea47be809302f609743b443638b0616948404361996216748404349896e12a44974347866a375a19ec2c320ba179406990c907964ca486f919e866b0b0c35484851ec90c661618299198236c46eb85c1091231dc77092210cee0f8c4aa831901a62b2c50d82ed0b064c8a18ccd511af2370c1f38575164d0a66913944b0d460b0c14c9333051d0a661618271a1be0c120c1c6410f61053e62e8183029d08c683d90370a8642020fcc21b20fd07d6a348d49096e4cf43bc4183ab9e37520a7cc5d029e060c6ea41bf867e3bfa0c1c449244d055e0ab8c8d1902112c6504159858606948e1415782ae48642268d5c82af4814697414f9baa0536a3486a30586053486b8ed10c5e0a2408383271ba632ec0a78ead04cd053e161814d1daa053c2c1855e829f1a8c161814d21ae3b443178289020e0c9c127933305de02ec24281530c523b543f090f9029e055c901414da44e053465d414f82a6053c6ae8d2f1b4218546cc414da89605342ae82c3051e121435182c30176041c0859333064e07dc177824f1ba6054c4a78157a1f205642df8157029e27da0acd0f90d460b0c0ac8d5d1a5e2d046cc921f07c61dfc87d91971af6437c74c8bc082b343e4351814f0b9246ec69c8d6521f638f46c0878109a2378a0abd0f90b7e1a6c0a78d5d1a5e36641a1921f07c61e1471c86ad1d722aa20a7c6010fba1e040a78e3d1a95053e68d8f051ac90536161828f090a05342f183e2829b0b0c0688485050e416413b945506a60f8a092c267064d03261a28226808f12dc33b85c1008d02b648a84ad1a51029e0ac8bff095a232204cc0cf1045011e308880e808330041a28c12802701040098b548083004c064804103060582020c013024a010404c80c9014e19dc06b8183008e02b40a682631452053a0a6c471065a0fbc06940ad80820f6c023c047002604940a68183019219dc06b80ad04c6053a056c047002604940a681830082026406480a70cee035c32e87b3015a08ec0a74047802604940a681830132029c33b80d7008e098c8db93372639011e0098125029a060c0208099014e19dc06b93370f664c748db823b197a380c06080470add053e9f98b2308b62c02092c0410192029c009865d029e04941ef94b4824b197402080a70132053c064801301ae18fc09283df04c6598c3d987f50cee18fc330931d2a2e28b458988ab25960eb419b927c824b004c020865d014e053c2ee80c901ae57b48bd9331263a0f7c33b8661024a1fd42e2878116062c1c21d8af0824b19843fa863f093e06fc1384099824a032400981610131049604c84a5008206840ab40998306032405380410cee004c06b809904c604945148870824b035c0098041014e03240c1809907c20f7c092419b88aa4102092c2630cee28840cd923715ca22745828af508b648ba04cc67703ea049419680992aa60304068823b0cc20eec8db87f5066e17043c088a7163e56bc59641258bca19dc0a681f9024a08c444e8b0505d648bc8db845b16565604a3142318c8e0d22092d309024907e658a827129c907d61ef9331165657b433b819b0cc21fd43c081bf0b8a0d1c58241bf8cc21fd43c085e5236e239414c823a824b04940fa8ae4833719dc5718b151606226c57984551069060e463804082af0334410414d8b825992095d10509a9029e0098041014e05340ab816108e203340958363037d04ae0e187b30255055e0098041014e05340ab8161964612dc455415780262d2c05380410026053406b80cd0cee554c33087f3051a09b42038b22829b1294344868d01ae18fc23e95952c3a0354214833718f237f4785870f2b4a562c636937d164a12b444e412ba78e2c5a092cae3089e2b92053c0c90082004c06b80a7025604945a580410026035c31f8b230f620f6c580412581ae004c02080c9014e04ac092814c825704ac0ab8b2282572d2c095814d95de0bac455412b83421324066816102e2186c5918aef02462c4c171938b15ba1edc6f090f3216a545a053c013014e2d2c33b80d70b8621c2053c0a70082004c0958ae905d60ba445181c3144d04ae05380c90082004c06b812504c608ec0c1918f2aa622ba092c1c30249029e06486770026035c053812b27e646dc34a965d0c8e2c141a28b1482570324020801301ae05345748b0b1652597417582e30c8e19944518ad90fea068406687810e8e42a4095414d8192004c06b819b029a191c98482eb1139053633092b30fea1ee40a6831905d60d1444c419b8192004c06b955302c3) (ReplayFast.packedGroup 6 0x128234ad2210d3a236a199c3330a710ade3c186d90dda1c843a98723056e1a5439a47539226248c71e893a856f1c8c39a82b7025250b45a247359aaa38f46be47239a3e349ca198d328e432e945d88e3d17891c7e2f1863924261faa385cd13097225521dcc3b92bbd1be632087348d7f1afc5ea46c197aa25246c49589169d184e1d686128d7f25246b78d891a0a43dc55e4445868e2c846938d1f1a8634f45d286bf275e09bc37684448d7f2c846a48a8d227e2e9235dc52b1caa13fc6e346b58cf649ca053c3fd14b6236c5768c0b185a2dc40538c372bea316a2d9c5e90b651aa633d867717b51a7661b8c1d0d2b0adc6214687978a0bc45a2468585d60b8c461467586ba3822322c5d30b9a343a319d4b100763fd2199c33322cd157ea7b855e8c4f04bc1574615985e113c60f46118c4e1272302c61907951446afc956c815b02b425b8510825b18fc308893f025a18142b985611692128c6c3826f05e23a82308c63f1cb2123c8db870f0c3219149928525068a2c322b7d42d0ade428a304d285089e11645d4460598a615cc2b38c46825b2f245b4408182f20284096808103f917ee5e184af174517e625a8b9a8bd718fc35d86171ca116b65b982e711b91676287925c8adf07c40918f268adb004c6e1455f99fe174c55b44958cf236521fec3fd092a296a2adc641294912561fe84948a8732e463983ad1931140e6eb91c91b5a370c2818aca8a830b8c24f84a30e921bb4a4d453f868a47aca8e45238cc21fd48db92b10b922b2228dc4b900ca47721ebc3d7215d144625489308a074e5c63144e5aad253b4a7594572391138eab484ad187242ec1788b3a87af39041eb80e6863f0c7c56385c91569119e27284e2871b174c47c4381a79e0e047a3838921050e061c683811e910faea7892fd08ce0faa1b3c0131596004c6ea8be318c644fc5ad435586ce0d52275c6171ebd0d961b2883c89cb0b941748b7087ff04d426183ff0579138e52182e314b510a633f909a87df0fbc2148dbe840f1454103879289ab2f1c62282f1168d132eb38966e892b0bac447448d891a173c2e88a6e885317242e78d0e87730ee42148d3c891b2a1c2e98cc888cf55a425b94ec86930d2469384ad1225119672c8b4a888f527c6a643eba3922d441f58e6b1ce511066d88d791a2635d46a8443b8ae6158a21ac67b1c3e23145ca8065148910a619f834319f90ee61a0834319a108868078f7f210a08841dc852314e910962eb82ae8833120421186990cdd101ea05961287fb0bb417488da87df172c2e48cfc87d753c4b2791c887af3aaca1b43cb8c8249621b1c5d5055d0d1e33c867b17750c9e6bc8db11aa2112c193433da97e008219acd4f08b236ba193cdd51a2635448de8dc2864719ec5e74321864217342e585c914e90c861908ab30ba633ea190c5cf0ba229ea18fc5cd0ba236fa18dcdb11b2a13446bc431991222b2455b93d714890a5e2ee8538851f119426284fa851332cc2fc88c2808f0b0c023828f050e18ec3178215888e03d421e41f5851a18e481341b985da0194a08417d83f2284a0abc67d0a1e3ff43be802082a719f428794de829f00741b74121a796309a070c4210d3614e2023c245008d030ea258270808f51a40234001a1260a5c00040b58c760fd4061828c816306cc09d407f80fe15042a1907a80ff40b429f9036808f02d402340738e2a04ec2d14047808e01cc2ea879700eb18e41574073a896011c18382c30f2e380486f827701a201cc03f91d513660c6c0e981df233a3b04758836900ea110471780e080ff01cc2d382c3063101ce3cb862f0586011c76880731bd61682039c79704ee512c0e9862f0ab5011e161836100e60b0c023944b050e18bc13b918700fe0b0c14380b10c724d6431791870636154409b407f8d4e0c9c8e181d300fe1222070cfe11f963e0c0be8f4c81630b0c35382890c5e461c05881a50912053a058c2c301620c8a03fc60500fe4572039c2c306c2157416180470d4e054ca258287051e18ec31a862f017603440708121064231dc2448f9103723d04a2e8073042a25a44af885b12c2257432384b32845053e885814e82a70b0c02386a7051e489c083860b064d0536827904d07063cd2070c60b008f02d402382c301c205340ac815302ae512c3cb8e0104ee02ec1b180470586437c8e0944b1c0202ec2ae85a7066a32dc93d831f129a35cc6a483e703e90c7e973880e82b30b0c1de414fa63e04720a6c047060e19740a740e18586053402392272896056407085a719524672070c79704ee18d416190df20ba17940708347063e0cf21b1c62f1da215440eb81df142621bc4e9897b13c2035c3249424829b380416190df2896053424486a906c50536224804702990d8e182933281c30f2c8e34047808e02d61618360808f0d8c161828f01760a1c13b90df0f4a038406b865d03a6077c8ce8159089202d47568335008d02d6070865d01ae0b0c1478363016a0c6e0d28107142d02d6161828f01a20a1c13b87a501ae197418383d703a60c6c0ef919d06d201d42208eb11fc23e0c7a680b502fa3f2a1ebc2c3024212248e1431b85860a1c31a80d70cba46743548eb12172131c18d43638586038432e831928d90cd6161828f01a20a1c13b8334808f035c29d905706c625f44b8804710b90ef6133812086c7)) (q (ReplayFast.packedGroup 6 0x490413f81a32aa6157c95f819b0b0a19848db87f50c3a19ec3dc8bcf28f22e520cdc87513ce066c4cb427f8c761e220ddc00104f209dc31c81bb04fe011c16186c11dea38148508539196e13cc34b81a5024909fe0008639084a004a110c4152b5e2ecc617938d166106ee304946900250006a898000818f46dc4d7827e800300041469651018e1e5c0dd949305fe47244aa8d13159604b40328f668377472417f8dad24ee0a2499881bb04d61d943228ec309461bb41b340c7aca20a3405d80010f2e004c0dd80132a4e58bc186867b0abe1ddcaa9863f0442127c0558749018d06ee2eb81bb02750c364cb8bcf174e2b74a918bb2856f3e9c3cc89790a76548c8df42218c7e198c3fa87810442127c33d861f081e2e9a110c68d06320bb417288c4825f21d425689f0825b370c9df8aca81e719ec7448997179e070452240c78c2a0c9418485eb21ea5422055d4f129d653b42729237068a029e33d8b948003000414680ab014e031c3cb927b0eee15b4009851d24ee1aec50d40c78f2e0a3400080ab014e031c07987792b8247246d692772b1a1ddc155812e81e70a1ca4982ff0eee03cc21a95530cb619fc1b880bb021a042409695c1075249e42ae91b7091a1d9c11040c78eee031a053c7970cb6000414680ab05fe0adc00991c9014e506c068872e856f196c000828d0cfe1424850841721420e6c8ea412f8d521dd41298720825b068c09b85a307024234843811506fe424a079d4f129da03cc1a2963c81e753c497e8b5129d653b4b178f42818f031c93b8502818f0c84a3b859f05560bfcaa986610fea031c77b962f093d031ea7894ef29d653b4b1783eb0382113c1eb40a784d61d9410d905480031e5cb28812d014e0a3405d8001018e0344079412d814e0a3405d865b01aa0ccc3cb80c785fe004c56191c906363bcc15b40a78f2e029c14692612ca2000406880f3002615b493f80c7088903ce097836280030a3432d859f28ee09ac2ac867d06e20344097863d0806075c143832105fe1ddc93080f3020a0434084833b00020ea4281812d0619029e3cb80a6868f165c69140a7851a196c3bb80d50666004c2ac80a706922b0c3a9872328361cd432181d7068e0f8435f43338cfa0cca063c0c70ea616cc36c47658eca565a199c5d70a120cca35dd27f0556124c35686bb157a1ec4546472f966e5682308c5e3102e14d228eca7d1a0a342c4e28c0b0f822e4a1ebc72f0c2214741eb867b24621e9a419c46b1bf120c67f78f2b03b63ce2411c2eb24e51f1640e87c48e430aac86387208c6718cc7014765ab4e317cad38764904303040688020902f486c2d2481584ea53f41704813896212bc5374805935a4c5228eca030a3a270a308d1910c211ede3db89a090070b8c89147b79332267c2b1899a8efb499ca21472f8efa1cbc501479d8c9209bc73f4799a7ee0b94955476584aa296a399c2e305d6217a397c5cb2ac11c8660e8c4d1886302c61683e708964a9238dc58d285d1b062c685508d531d9c3b2464f83820f2a308c79d131916ce2d98b4f15b622a45888b390aca04a49a5938a8b671404321864f0d0a16cc354826f0c221c6c62a873d0d811aa61a2850117aa2ec45dd81c90aca408c940872f0f6e10b4ad4461184de190c28290390e361ccc3cc947f186e3f1c46d45b3972624046828c0b0e4233a22acc01315f249dc32786a90d0a1c8c063864310061b642ac85050c222cbc56d88a916ae2c442d98b388c231a14308826f100a15ac6eb45598d0a34142ac8dca900b072428284330bd2375a308c61117a9200e0098a13141a25fc6f389948c232f7c30893868fd752340eb47e79ad234f23e7c1f121e1156662a85590d811f3617893e48e471c8c60e47b18aca1eae1a290da8a3b27544f1851d14151e9e33d89cf13fe21ac4ee8a03137e0b9c91f479d9312263c4c5877d0a3a261a3c4d63f28a51df62e795608cbf1fd4094955c8c9f193c597864b169d193e326864f1add13ce93c8b2b1c0202ec279460986aa4282279c63f0efa197c1218609123213cc743465f81ae197c3fd86bd0f1223044448f2f23811e2606b87890cf619dc7388ba08efb14ec3be4779855631344d38b71183a19ec3bc448d891a1e7465585cf27511e7633187f50f0253643ce8a9314e215ec94c479d8ba2174c66c4789a36e325c98c477d8ece198c98c87f50cf6187c3c0840f13111b660098b5318b61b644a647238e46244a3baca430cf61dd235dc1c10d7638fc7f5475385121d4a3bcc77914b51d4e3a989688ef32bb462a8c2d16e209bc32684ff251e38fa3bac7771456290c4478a5b221e2ab23b3c9db13f6279422589d68ecb28144f28995138a275c1f3867b25491d7e1ba903c8ea727bc43984ad13de284c43989e512fe2654afa89c48db31d7c5ed4347868e24bc480892311862524454894d275e0eb432586d88d7f1cd439187530eca09bc3af913f1cfa1afa3b2caff16222cbc59c8b53067e1134651475f9b1e1c846e3475397aa2b6c5dd8b9317b607241d6806500f23dc239ac96914562af4521888f0e422a82391cd271642350c4eb8ba50e4304a48bc46d98a0a1f3a322c64514fa172c56346858d0a236c1738b708d3b47d42e1920a80eb0a342ec80748d2b4d7c6604445888a307215bc2b70d0a1a545b842b7868e488424784a3056e) (q (ReplayFast.packedGroup 6 0x19477740c9aa2a0322098c5cf068a087a064c0c3002604c406496070c6650da064c1310186004c06484090c665742064c0c3002604c411d86490d1a1a2c1b1857b0cc21fd41318e032bde18cc05d80c9080d098e09880c30b5908ee131863304750d8e43082e72bfe18cc4c1413186c615ec1b38371026234ec32486610fea1ffc39d86ef070257bcb17413186e20d9c1b1857b0186004c0028b130c9219843fa87ff0e761bbc1c086330abe04c453f43819626030c009865d00020e045ca437186ce030c606436786e212d425c836706c615ec06180130cba22ac32486610fea1ffc39d86ef122a57bc00088c50703176ca4d43718b9e0d8c2bd80c300260c6c10f81c1066e0d141a083711cb219ec15483810c662e9c716926087032914af78a8e86e3030c0098a2d164618cc56e867b236e554c06a883286cf030c1b384b911b90d9e06183630b9e0d9c32480130af6030c18d91b7038219ec52e863316e50d9e0618aee86c7271c1b185730186004c0028a192a4e365a1b1c363097221d21b1c5cf043e0d144c089d91cb257bc0fe421f8c7e087c30c86171d01072e0e5825e86b311742e78df7068213aa1aac38d110d0d2614a89f8867716442ce43338a2a1e4a193c2eb1bc90c662568794831709340c541b788b244f2098c1c1063504962e785c91a21030e0db8005018615743078a6881870914a348131064e030c95f944b000a0b0c70090df0176049418c8b1319ee34444818b950c921164abd90408633173c18c8563068a0cd4b1989fd044e1fd47ae432781864afca258005169625146e08d9f1a7e1924abd84592082147c5e74131836e04c41618e0128e6432a092c125064b192459140c38586030c758431ba1da18148db41b7a89606da0a9c55102a50c662b191e90c922d1a186c34506823212169c46d1d250ade1a2852c84ff18fc13f849e836f19747008797019a09d400040eb81d606da144c06d1ed5032e0658ef884ff19e4551413b8f0204ea11ccfef10623c82110c4cd002a03649904217896238a205cc2050171081e2c6933483fb19ec4cb41bba9d6106c1ba8b50823b400c81481db209503b6076811c830f185c8ef413bac06127a096cba7183e35144ec8dd1164502ae410828c800b0014055804705862362092d62f174e334c48a89d91a9e19ec17393e2815754540554005800a47bc9fa82c30026109431c850b0a1a500a002d5150009038635294d2818b307c54789152c4634d2002c00504ea1e5c055cdeb0025001632e80010bc6001402383590586416204fc45b22e10016055865d000237c400990a1066e0d640028125013e2bbc4558a2d16462c0422d86650fea1ffc3c086ef22e2472c59d81930f662d1a04fc0ab0cba00046f8801321420d640928337000a081c38f85090cfa16a432486610fea1fec3f987ff0f021acc39886ef018a038404f845b14da2fe4afe90f481c355a4070409f9be2031421584b7081a10541f286210c4a027c31e86570c2217d4096829b0392315c87a8abe825b2d440e4854d030e09343a886f0818b53b406241258eee26a44b588751302265c4ec89b7096e192433d82f108b6203c8b7821721e10016aa986610fea1ffc39d87810dde19742728d21000a031407084b70441038644890f511b9031654790f5183d00164f3887528ae2762000c001000a049409680e10abe04ec0cd81bb01890386070939d118906eea34962e818b031433d91b70c3219241e581c11459031656e8a450c920704062419b8abe25e44c28bcf04722d2a09dc53b0abe21d44e38981132e12e4324867b236e04b62ae8d970b3a035a092c013025a049409d84a51e0e58ba09dc777027619ec2af91b70c3219245898aef11562d2c85b8a2c8277157c3bb8bcf16e62b744628b95148a15ec85b86490c3a46da096c55f00261ddc43a89c71302265c25c86490cf646dc092c55d0b3a365a055c55d23aa035a002c0010856001405580470f2e380416184750c7618bc13b82791c0a3bd482c84430d2e03bc09240e185ca0b9c44840abac5e18fc3bb801327b242848ea855d016202ac33d80e1025a2c4c57788ab145a019412985d3094604ec37095d2825b19ec00985a90c9209bc33091b70fea1fcc3ff873b0e621bbc0cd879d05a20b4c14d8e8f0dd646240fe90f50259066ea7782f1025b174c60640e193024ecc72c40ab8aba1ddc4cb8add118a2e5452285d300ca39647058e0f03ba0e846ef4005800203549e58f06800302ac6d68289000218e431d89551a262b2c3858065000a370c096864101c235441a281bb1c02066c05d8441064e1b5c1b18e7b1bad06ee17f91c91ece3bac80640e19b8619046898acb0ba625546d6828928d203548e48c63248249cc6d840058156344c56585d30e1635e4144800104ee18e40028d510c8603846d68e01033602ec7108db081c325546898acb00ca174c50d870b16b636b417f91c918c64f946eb85dd266214e40eb8dcf1dd607247b74005800218e431d860906aa038400295ea83370b0c02383e1077902ae0dd800101562d346cb40ab8156380405d819b037658bc186867b056e157c43840ab8376066c2af9553015658bc13f857b06122f3c820894484ff27645038875138e597c4f340f3aa4e26ca055d62f05fe1ddcaa980ab01e646da0cdc1bb000218eca3480d50eee) (ReplayFast.packedGroup 6 0x1ed414341e58dd21d5c21b81e522b5103e207825b04aa292a207ca8b04a6306a204cfab1f5d101e35090b8829f00540a744038b1619b213ec4cf1b0903ae31b86310a16196413e80eb00410fae2f290c285eb07c485e427b8ad20bd2132cdad092a4cf413d850904c90f9633c8d8287af286c2b28dce8797190488d43bd9a9212bc6d4439b93f612bc4eb438d871a273425489e8871b129c4e54355879e0f8a06cc0d90ce90cce32084b50f550c3660e84af18850bd6adb87db0a950bce68983451aa10ab6409887b150909fe186939284c704a45c0425f8d2a373a12ccdb10962344a11fd3a9119508860a182fa843308644fe419b955e12bc54741878bb64be4962835d0c6e0b3485341618cfa56f2036c06d0441054e25a8c12825f549c09b407580de039c00980cd00e904b613495b881e7130caed40e7848a01ba062c1871a0d027e2e8864e80df146404f8a6906aa0324009950106aa032400980c500de03241aa8013013e4c7406295b30cc21fd43dc825f2ba2098caf780ad01ce09fa062c0c906aa027c98e86610ffe1bbc3f987310fea004c0cd80c52b664984079812d0b9246dc09784e3236904b650c8dcd28fe2f82079cc611352237461c85c9095a3a2a062c64116b222ac56e85c927ae56d40b089eb1675027e04f865d01920d540098519194e0f74079409f86aa004ca9380c506aa004c064809f00de066a04fd31d0cc21fd41aa80130cfa03240628f3104220f5c2fa809f025a08fc1b387ff0dde1fcc398931d06aa09640a98b512212252a0a9c7ff0dde1fcc39887f50e760d5400985a902a61ff436d87f50e760d54064956905e2064c5de8b7b071a1cdc15694ec84b30bcc6d2423f8ffe1bbc3fa87470f021c041088013168e2cec41488ab03260c441898b7b05de08fc598880b0e6e2b74a76963302520bd435b91710faa1fe2096c0c906aa004c2ec864118ae237461c8c4509fe04b410182b0825b2bbc3a3931d16e650cc81c8c2f07d21cdc096409f87ae0d54009867d019203147988ea9263a19843ff86ef0ff61acc3fa878104220ed428c806f0202027c12c833316a2252c8848da4866703241aa801300de1ffc37787f30e621fd439d867d1e6208442fa85a905e611741998153861e0c4404b819302a62312199c7fd0db644ccab442f389aa27f4aa28bc684b33aa43ff86ef0ffa1b6c3fa8701168e2cec4c0882911562b7422e819329c204a42738f8b0626057426982f304b2490a04fcc5713522bbc61c954b013e30bc877812c818b03241ee80c484bf315c4d48e3f14b9054e85193cd2a8a054a062c3550026549c06240e78ba2540c12f8e6a818b0f5c98e86610fea1ee43c087fb0d660fac19987ff0dde0e6c06283cb157d0316754878106aa03240738a6d154625ac04f954b08060312073c7b92a0638fc073439ba63a19843fa87b90f021fec359839b06674c741aa80c90666101c1f283bc880f293c5238a5512b2027caa58a4b080743bc54d43eb87be03221f2d6431c7e57da1ebc355002656cc06443cb9296283cb118da4877b17444d481c11c7e43b45f888d51d8a30f21cdca2d263a19843ff86ef0fea1ee44c08e3f239622940c98b3e86672bac50f8e3f12d901be1018ff5066601bc1818c88871b53ac5d9918b12490d9e101930286ab08cc06442638d061a24291425f8382039a119c3d1008d02de05b880a833710242d641879b4a158c6a2409f8686027a073c67913e1032600280c919fe0006a8a80c9000a039c0cd80c3030e000431f80132cb6313c4a28a071ad6367c0c9845306aa476c3198253156d039e06180050192039c529863306e1066e0cd80c306e1066ea8a80c9000a066c7ef95952c21066e00280c90002596c0c38d6b0336365c0d7d52714d1066e232866106461fd470195ef0f0202eca6c8d3e830f54542e985cb0002030c0098367030e066c319838c833703240028945179e2d2c6b58d9f0326114c90a41878186004c00281870c66157a0c3c0c30192004c33e85bf000a2f3c5038b4b1b82374471b8db706121f3c38a4153835e097a000c0c306e20d9c0a99515019200140c395ef0002066cb0e92c08003197400041878186001432e80c91fbe066c52981870002437c701810d29262d2cb228f810c92389c98c419b8186001406486330bb6039ca78832329ba093ca7d82330f8606cc232855d1e32281a0c3c65d000a061c1de8001102a09d4701820501a2055c1cd4187800a03240618a531fbe061c5a58a07156e066c72c90f51c0619e417780d11b06202425e95dc82a7098caf98263000a0f2c2ae81531b2d098ea8a82630ba61a2c1b380c9018600141c6863329e20bfc4a283cb07ae1d2c3fb8b4b2c8a42c21ebc311061e064c12789f329f607a40f687c31e3d0f2e00280c301920d9c34582630ba60e34319894529e22d2caaa8d9e871b03240028ab684c754542e5865d019200141318dc12a4e0e321dec3f907362d0c079439ba8ee0e361f0813684c7172c34583670192030c00282631696157c6e086490c6645ec33094f1179e197c6c143818b0226321aad4f10d6a2f3a131c5bf0192001445183550c9219843fa87ff0e761bbca4d88bb04c618e44084371aa2a004a1b3c0c3000a03246274363868a104a0c3c63f0e921d2c0c3849e84c752c46f78015027252147ce88108477))))) (q (q (q (ReplayFast.packedGroup 6 0xe740788103023d01a681b8241203d00be017808d011e0b44794402f80a600bc81880691f4a042c19b814109be3ca427a8fcf0fa6046c3864069814600be0778fa5028240b41bf8107005e01a425740ef82f603bc3ae8f97205903be0a0805309be438427b8e8f0fa63eec0b18fce80d3519c04686d480a7014c03480a381ea40c2034c069205a028c815805301e23ca4014837d01de3f3ca7c86c50eae038e6fd903280a740bc034837d1f4a014c1d183a7206240b4794843101c60c34a1e8f6d0eba018c87083b51d1e17dc7dd848b2329014e7d28053028a40c2029c0a32056042c794902d2856077c02941459f4a05140bdc42f206505167d2902f014640ac034837d028a40b4a1e87590eba1b4c8708e8f1f7605ec0a0816302ce3f3c7b6802f011e45220bdc06906fa40b4a1e875d21c23a3c7dd80a3205605ec1da83b70f863db20bdc06906fa17dc2458190828b112405183a900d1038e051902b005201a41be814104163db40b481671f9e3eec8a594f8814701a41be8399073a40c4794902d01463e94218902f061a50f47b6875d294e43840b3839a814740bc034902d073a3ca41cc903106fa028ca538f6d061a02962169032814701a40778fcf205a40bc1ce8f29073240c41be8141206610b4279943a801f1d5c3748377001e038a034c0a500d2029408580a31dca029407a8fa5205a02940858f29014640ac014809300a21b140f2903282371b247729466820f0edc81740e58b4e26cc81a40a581aa02948b59030814b197481980a51cde1a5c34c869f0d4603946dd8f2881cb10ac8199031014640ac74f8029071603947e78355007605a408d40e589c216eca7c40a58cba40c4051902b01ca02947e740e5820603bc7948fa5071610bc64840a5814640ac27082632059028e01f902d014602948189033085a11b2052d02d014a0f141e180d5014603d47d2810b1e52122474f9033086e32441c491cf206902960858f2901aa028c07a8fa5091240b41b483e30b2a40cc81a843707123242051c0d50a22042c051836b0662532c10a40a38a2210ac816847701ea3e940118069820e3f3a011cf29078e3db4817830d071240d4197808d22da0ed474d8e9d00460dec29e80690ed205ec36286fb0dd21bd439380e50762028c052864d0a0a17bc21940698b4a182c7fc40239e52023401183b50eb21b4c0348141028a104c7dd4511885640b481885111e5215b41e38f6d077a40ba2b6d02d070e40bc1de943d1eda1d74a3987e309ee3f3c0a0943b2065144601f805689e7457ca1e425d84ba40da236cc91070e11b208fd4e3023d12be0788f2888db015c79443bd870e0c321cdce8f1f750e361c38431061b08f4a3342d182063f3a050c0a101e23e92162c0ef1f49093e0a28fba843303fc7d241f383ca03d47d2419b85b64072040c2d1095e020412781f3058a0c34a3e825303360e34a0c419b861a0a440cd821900260e6a1c6cf750bbe0204257830d049e07cca3e82530a2251441c6424f858a0c34148819b0432004c7ba85111a12093c23683bc895f0b14288821926c60c34148819b00263dd42b685fb0b6611b62ef9450858b14449b182c5061a17d42888081042208649b182910336004c17f82d104ae0bc4a3e81f3077a09ac208c2c720950b460cd9634843314449b18f7504320dcc7d84219a52a0c347ba819b01021044a9382c52c6a0b442b7873d0e1e38fc10c4411858a559c1868f7503360204346963504ae100617886c30add0db634f8eb4861b100420842d19b4a12bc6a242c5978e12bc5d342ada53a38fa0f7c255038207ba127cd47095e369a040c081033709142884153858a550c02340818802093c670848b02a60ab47bc819b0b5a14440a0868d002658dc2d486490cc21fd43f9873b0e620b441b682f10f3a428ca1693cd0102528a168c20323c9093e23682d1095e0ab42008b211a2a0c34288819b0d1a575c8e4824f0b6511b62c0819a85a30ab40cd85f9080201d4288868d061a11b416885b309e6093e137824e85a33454aeb8510849f3aecadc81f1049e1b0c16845f98a2208747d845ad8a2216b47bc85e71a2a19fc2f5c3d511d516ce5d284af178916b62ae85110b0216b43c38afa8b5b16042bd892c8b035454288821d00ea3ec2156c2ad033510068f78510826704cc20087e4855b0ab42c08f748b0f4de48da4581825a1442208cb23095e2d1a0a9d12902a630021b6c36d0bf22e221b6c4af08210ab634f836d055915b66388b9886db144425294c70c6a38ea156c51115060db415645698ca219aa2acc5cd1ca24db485e454d8c86128a2a5c5a30006519403187e316c514ee761949689af024c3ad44639af210262048fac84c710b41bf8dfb0eba13e423141d18922135a0d8d629156d045633f8681022a326400188ed04c6074208ac6290d22165433581b1022a19b2275c0470025074631881cf03a110d623b84348833035427584188a471a846af4315858e0c52237c2c708dd14761638c9c8807194420145158ca2140e2c7918689e71a1c62144eb8c7644320e7c5dd225a14e20e2c04900be45fa0d5c1ab038a076c0e744e585d24af2271d52723de1236073801288db2c842578b4488a71c6c02340cf819e11160d087d08887033ca4344418aca13fc2a744358ca619c2212cd210d8d105e1c485868827) (ReplayFast.packedGroup 6 0x40cc0058fcf00463e64088903101ca0e14018902a8053008c7cc809b0eba43848ad9032801f028c0118f991e5200940078fa5013640bc816832f0092017c81b90330312456c30386eb0de606a42a3876107620dec2d48edf0bde0bf404a808d203e3db41148208801f008c7cc8fa5013640bc81683b5005240ac1db8f6d001e3b940789032801f008c7cc809b00163f3c01a87c322e604440a08fbb206206041bf84310eaa003c37140299f4a0ed481680291eda40cc0c4800b1f9e00ac7948111206210c40118f99205e07ec3798761287a0e14018c3a1206900ae817802b071a40c2015c08d00463e6404d902f00163f3c02f839909ea0f8ca159033061a06241c482fd009a40d2014cfa5076a40b40058fcf00463e6474f94a70e5a05940b58fbb030200a480f912d1e52009404a802b20620e6427a83e30c06531c2aa9035000604da015c3870862014400786c48053529c01e822f0c19002e819817f205e008c7cc800b205600c4014802b00660df41d28f29205a024c02886c9038900ce01480231f32002c8158031205e40cc0bf805f00763db402280331e52010c071917e808b024c140403b805600a4005902b205e40cc0bf805f00463e6404783b7008a041a019c02b23da3db407f8052805740c4015878f00463e64819800b2056102c270803308be0dfc8164033885a40b2015c00b205640cc3ab8dfb205900a6014802b1e5240b40199032805700a4041800b205640cc015902d0f9610b481883a300fe40d2015c04b00163b94005902b205a020c3e5903700fe17b481a804d197d00a604180231f32002c8158031205e00a4794902d1dca02f2014d02f001640ac195903300463e64014837d074a40b41309030805300ac7d2800b2056008c7cc803b013a3eec01491370f7640b49fe8c9106fe028201dc03b203a091c81b403b80563e94027901f001640ac81980231f3240b4034803b014303fc818406980463e640a0815123063db2027c241206d00ae005902b00463e648199409009e3ca40158f6d23da008c7cc809b06fa03c4816404fa1c21b2c04180231f32002c815803100960282026c60b00d1002e0c68023001644b408b400ba25a01347dd800b091648ec9b19136805340dc1268247033640a2005c00b225a3ca40279035009a3eec049804306fa00a4817903302fe063402f902d01ea0dd407784d723c246ac26f85470b720ebc1da83e30bea17cc81b40f5801644b4794804f206a01347dd818d01de40bc8968f290126010c819817f00be48742de84dc81df02bc011903704820934123901f2052407430582db1cba553c0b7404f871240b2026cf290126008c7cc8043005240bc819817f00be124402787a122d201341d58709032e0c1c128901f23ce077a005c02901de40c408580f5205e40cc0bf80231f32010c012809300a21b1436587570dea002c27b8199206e40b4197943d06f213442f783b2821740cc0118f991f4a042c79480250126014436281e52059042e07790310732014c7b694a7078e028c648846b08e211dc1cf800307c503be014903302fe008c7cc84e101de0094a7c8e3123e100a60118f99028205440144107a29e4782081c58f06d9011602280431f4a03d607f8f2881e3456c21b86f30ec21dea072d43f21c637ea05ec23d00a102a63b58fba80a7014c7d240a3a8563e92029d42b0057008c7cc809b02a200ac05e9408807737ec9a78754806710b421b8219206100be3178522804740b4019802f00a63a7c07a80a31eda00ec97180231f4a02a41ef83bb080e0f6c072402381ea014c0119031006640ac1bf843101e20f6c64840f180461c62051c0f5004640c4019902b06fe014c1ed80a301ea014c1ed803300c20f7c2638023206240ac1bf80f11e520f3c04685d90f9614f412e40f5804640c401780631eda40bc0818fa501e203d2081d02f005e018c7b6803320560edc011903106fe10c43bd85f70eba122c8708e8f03223eea019c023206200bc81694a71eda40bc01980f59e5202941de4033806640b40119031073a03c4051cfa5086210fc6484033a05a008c818838701dd00a6a538f6c804700cc8168053005e042c79484f509da3f3c8198029205600fca53841d1eda03d423884851f4a10dc648802307120da48739329206a14c4aed8839019204f412789228053014c27a8fcf2066042c7948093205a0e0c014805103e61b12019c48300a500be051902b005e3db40b48fcf02ce3eec0bc80530282137c0198f290052024c0cc870d01c71b24050cee500a100ce0859031014640ac0178f6d02ce3eec02984c9205a0dfc01983db205e03c481982cb087e10b43164033814640ac194810b206201240178f6d02d23f3c0b38fbb02f2016c01d814100a6038c72f8fed203a40cc01981ad1bf61d64050830081c7137c80f809703321c348be80e2814700bc7b681691f9e059c7dd81790076050402980a301df44b479440a3a05a137c74f809303321c343648fed28ea009c1c3901f206208bc8ae402f81de3f3c0518f29011a00bc81580530282137c74f8103206210741cc915d20660f140bf8369033240b428c85310bae1c3481a80d703be1bf403f841682070504816838728ce1b2c81984f7287503be0a0805302c63eec162818109ea40cc81882d90dd61bdca388491205d028e017902b0216)) (q (ReplayFast.packedGroup 6 0x31c38892d681fb036c23f8db4818f010c1088151008654542468075018e04e4a9380fc82a30c5c9b195d0827315cc04085d1063607048ff89fd02a2271a063c0e70102174403a8139018e466c4d8831a818f039c03a8139263a01bc04085d10a3207049b0827503fa031a09cc5d10a320ba409c8561233607043db41398a3230f460b8c0518d2158a07ec0e7010217441088a190af6070403a831b05d242b4620856318110236a8a806e801f0354235843f032a37e4a2f91051c260fc4af981971d2204e421181a7247a10f4922862f059e003c0d18303034e1a6c07e82af002647242d1808c801f06546fc945f220a384c09c95f307e210ac25d843d0c5e0b3c18295691f8241b47ec906f20d63e6c7bd84e1001d065e06a9105294e20ca0cac3f128a63c1c1a683f12a7e107a0c8c4ff0aca027a0c4c6cd1af1024e049878480e701cc2d3418587b603220c0c0d528d23c24009417fa3de0914009417dabe601ba0bdc4471a6e52820bcc9b7197e09549b4415382a6162ca45416fa67e25820b5c6410e8105a61108e1882a318fc10b86170d9d03fe12d80fe805717042b5802a829b0ab487a414b8b9215d41a08edc828f009c3c341459e721f24334814c827711ec3d14137abc2089a097c45b1be5047e4d1819310d903768f780dc823712d41b14117900a01e207dc4b901f50456148807482231334221410b8cf61f32084c6430275037626480dc820f47bc0a340ff8b96180207dc5d3299d03e625a853e81ef121427d40f58b96085a078c2c71ec903be09789b281d747bc03a40e585fe1042071c6ad28f213f415740bd8bae0a7a024c7eb009102be2cb95868157162ca1740a5858e4fd204bcf231e390256163841881270d0c88c40898a021be2000c3b500010116add80c88087512c073403986b616343c640378b1615a200bc5dd01c2001400b40278b2a5a2a00bc0170b2a0f7c68980170b2a37ac6ea804300720f7c00b8595276a37ac98380270b1200dc1f085c52d1635446ca8955067e0eb40238c6305d6182c94d854b070e01e456580651e21010e00b859507c23302013c0170b2a162400280390aba0f841ef80891bd6137c3058097004e416c82f8fd50a8605f402280431cca3fba021c05f20c2417c02193b52092410c26b85b10282342c6c78d4909220cfc3b18ff3012a3efa013c0970086022401b80170c16024c6f580050b1216541ef85f5004e3f8c7f28fe700be05f4022824103c246ac7e885b91cca1b947e94027812e37ac00280170b2a0f7c013909502fa079c80b4027812e010c0448037002e182c0498deb00720f7c2ca8005276a16242ae83e10bea137c02280a5212e0904013903b03c2275c40d89b5138a0cfc3b19138804f010c73290472b221b240139014814b373c2ae84df02fa079c0f0901900be010c98382410fd246ac1d584d70e1216e42a2819d09b2136c32585f10b5e16ac1d6854f0f8a334204bc089006e005c30580931bd6001401c85890b2a15741f083df09be3c5c7a88f531e9e3ce402282410a86025c0fc85b11e66399411c409780be3d449da8d0b10a2363c6a4875b09220cfc3b181411e263fcc04ac2492476112421f409381263c5c04b8f38812702540498fd4808b02242ee817f030a06247dc8f9f015e04fc9dd923a80731a9404484c5002e16241f0828f0b2a157401b83df000a01146e740178bba14d400b86310bba457200bc5dd0072006400b88211cd214d2046ce67011a25344978901075a423a01cc08907c21a9427d84c507be1774297403787c20f7c04485dd0d4a00dc29a8d230c6218e431580390e8a028e262946a806f43440e780371cd1022604482b30b2a1a943159184811313c42ee80a30222044c0fb808881471a942ee8f5b000a028c0d280a501f20ae421f82ff08c5029600283e11982028c2ee80a500ae538c01b828a814b069405280a9aa2a0bfa052d06d20d20e1c79f40a3800a06942ee86a509e23d6c050d51523910276285853881370014660408d811a0e3c1c3908c811b585c7a54083a3263cfa03fc1dd0a9101a66318db103262552029c641094257ec36b8eae80a30654895404f81ae4aca026c12305de3eda024c1c90015011635285dd1c5656fc070811504960a4c1ba8248807b46d4503403b85de202ca7840358fd6002a019c275058e0a1a018c2c7001500ae2f4825b0bf900a626384c90191008e0118347069e4fe428686390155008ea6a800514364cdc01491d529aa008a014c029006200ac1334031806200cc7ab81e7203500ce0f681e91e4900c68328f3d03d64002015d4d50052507c813850703aa00148ea8a1b04363c6a014c02900560d7c1a781092a4100ae01481092a3d00a6a6a800500563d646e78029001500ae02a839d0a6e081c28680eb03ad00961618024805351241184025803a006ca2a4023800a086a007c09d02960742005c00b1f9e003c07b800b1f9e003c8168f2900460e1c07d90308047008c7cc802500560504014902f205a0cbc0058fcf061a12647b6914702ca02a2015c02900163f3c007902f205a0cbc0118f9901ee3ca407d9031077a0e1c7b6943d0932529c3ae84ef205613e41a5840b076a00042304029a05a00a405290308053002c7e780fb001f40b40058fcf1f4a003c0148431022240c2014c00f1f4a40bc8168029287a) (q (ReplayFast.packedGroup 6 0x4fc2004d5a3090a0b5c02f80590e5200649f58f6904563ddc35084c91f0e3e2427d81631f0a10b40048f711c064582004c05f00b23e1403e8085010e076c3e380088033398c0de8681041e4532003c05f00ba001c8a18eb6800f4fac0668019000e17649b180a70792568a053c20d00ef09dc1464007890a03349f58141220601dc05c9481014e001a05cc0cd0889029e26486a102ca13ea03bc0a706d100661ed80cd099200640d08176803301dc00c82c72c61001e03e800700b6017c7e68f151f2602fc7e440a78d4214c4163808fa99619b2036d1511cc5010614c8858805b146432e806f091a029c01684cd00da173c071806721ca0cdc04781a30af20104258845d01721992020c519014e1974073848d01c600b40378075001e019c872808f034615e403685cf066e45dc2ed92ff178e19843fa87ff0e761bbc0208c3d29362cfa020c65d01ce1234071802d00de1334020816081c701b42e780c701ce01bc05380e314a2289453186490af20d0433091770ff62a9c35e84e31556180412d816e81c701b4063806f005a029c07191052aa5038e0378a6d0962173c26685790682117433080b98fea1ff438386db0782474c030818d270101b6063807514fe1234036808f8406176c158406d80de00b4047953100d9023e03780a7005a01d428c848d00ce4394a2f85db0c4d019e31b83f707e60fd428b881100da0082020c4e30d5500b603a802d19ee01d40168d35014e1b7c040848d018e14642e78d9d00a2010453140518af204ba020cc9f28720402016c0a7005a01042b1857b0af226da020c0a700ea31d401683430af2116433287f500821ffc37780811be61cec2df8075091a031c53f8b13293601446839439172901461a181b70af2116433287f50f02105405d87ff0dde1ff436d87f30e62186c24685a900ea01440aa402d8082029c03a848d01ce031c0168c651606019c0a88dd11371019e22e8075160642c43ff86ef0fe61cc43fa873b0c9229bc24685a91996019c667813928722e12033d4390e2a1f3c5c2402d80ce15e401640678082029c24680c70a3204045308197287231fa016c5cf008202040378141018e11741a083590cca367409287f50ff61ff421587b90e0e1abc36d83392a0a0f041c891d3011e00b403387d906f501060538075091a039c063865d191e010405c8bfb14962b8c5f385db0c9215e433180e30ff502e603a80e7181a123407385190b9e05cc2b191770af20404523943917e1010605380e70cba323c04080751802010469a8bed0b9e15e46f940a7814e02e40ce807501ce3034073819b183d02e607380a7091a01bc06380b9030e294205cc06f099a0674053848d01ce031c0a580b9033205ac527414b80ea12340a5806e833b039c06280a700ea123403780c7149a2ff40c38c23181e4e842b1416b8fde49345bd40a7818e029c0ce8aae814f01bc24680a7030e06a4037848d014e05ac05c8075018e06b426681c501b64cb20e2c35d25f106b609187ef154506a6062819d018e2a6a0cec0a7033312340c3806e82d701bc0538075091a052e0c380fd00dd04e617190a3279a30ac39240a7818a01d409c857b029608fc4dd8075018e29fc24680e706ce44d43fa878100ea15ec040863f014e05ac171849f0a4242ac4dc416b80ea15ec4c3414b8ae615ec2b080810c7e173c0a5816b033634d46e487f503324a1c24f419985c626220b5c9c90296173c040848d0cba18fc1a2816b13160b8c2518e6d0dda4e9422c8243214655dc6ad416b8cf62eca0a5c16b068a052c0cc419b8c8e542c2278dda833302040638a8128b2257a0b5c0c7151e052e24680e706cd04e60628125010201d4063863f2aa619843fa8781027208fc53f814b0cf64fcc5898cd319be42ac1f383cc829701d424680e7029505465378367170904e624680e70b9e087c8db8345033504960408075091a039c06382e32aa619843fa8125033a05aa092c2e3029629fa062c48d024a04e40a88197018a0cec0cc419d8b9e06720ccc199168e2c8c21d8b58833302042e780e7091a031c28c864914d219843fa819905c605ac0cec3450ac604dc5e3416b82d62a3a0ccc519091a039c53486490102173c0638199236e066e5478367250d066604085cf068a087c2b983352c19065e073848d018e497c6ce87f50ffe0d1439d86ef151e2c8c2ed949b02d70d9c5d340c582a201d428c8d97018905464e8806e827301bc8828125091a039c6228c1f0ac615842b98c5706763182092c0e700ea303403789d10272039c24685a900ea031c0408125263a29fc5898cd31a0e116492f87f50fe61ff43ff87310db61bbc0a580518e7619ec17182f1279a51fc851816b00a2072c187412580ea031c53f848d067601d409281510cba039c246833b0d56020424685db00de01d4073836708522de49308e591625054624680e700ea0b8c0a5c367172904e603a8cf6818f031c06cd51500e9031e063817d018e04e40a581511a0e12c40cb87f5046a4d8c5eb40b981b20ffc09a80b905060b820cbcdc9220a35c20a8c4e30296031c2e882110a32036c5348151066e065c3fa87b90a4a3ae430e89c70796030c7018316832f19943308449222a47bcaa94151a62a031a0a5c139018e174467b8da509c636bc2b989fd038209540a58ca513a2358c32386ce8273) (ReplayFast.packedGroup 6 0xdc2348931017a36442e094990171012e4f89227187200ac1538d9304b600dc163803184d24142015c02b00960df42d0806d00622cea036cd83057e30e4028851d1a51012e0158d831b1627c401b869f00622cec8598f010caa02046ab8d290c960dd4049921e806327c46c581c90522029a015cd8b13e200ac6c9869f0b2a1f8404581d916761d7c6ab402b93e2362c0258d7f090a42cc9138b3b187207240158d91016200c2025c5f513e2362c2b8803706fa137c03680971546173412a86010fba012c87c8477187209ac1748ecd1d96127c1f191d70101012e4f88d8b0ae22a8c12a85cd0c021f7c38985f5006e355c1ba9099072a0cdc02582670289025e03684df0bea27c41be83e30146489c04b40a38cd2034a04bcc3904b630e426f803706fa0f8c134821d1262069c0c98fd680db17d44f88d8b0ae200dc0368d5721f211dc61c825b04d2418a036cd8b04f637ac6c84037806e365422d845d08aa34a46bf961d1aad00de2249227187200dc6c180511a52017e163945a806f00dc6948457089a35fc2378d56806f27c422492271872017c59d806d1aae11446bf86a1098a005c09580371b2624c46c5825b05d600ac3c88d91177a175c7ad405fa16635fc22b84511a5203a46ab405193e2013c0528096809f028c02f8d9501b233ac2e78345033601448bb8d571936362c19d8d912a2e013a04bc05f12620bac051808d1b2a025c9798d910a2a362c2b28333030633ac1ee8c9a812f017c1398b3b012e362c0e480a7858e00d2051c05f080a02041ef92b880bf101402f8d95014602b407592b88147017c6ca80a301b233aa051cd9300be36542b985c9068a545c10f917725660b8c1748d8b1b222ef4a1c8aa280bf017c019926080bf364c4f885770b9210140518d9100be24c405682eb1ec6060c3ee8c9b272217a416390d51b15017e6c989f10aee028c6c8825b00be0c1c9b18bbd037e04b455140a380be101433e85d9014624c49f58081014e0b8c05cd1171779029e6c989f104b617243208e288147364c4f8825b0b92190425b82c721be2ef40858b3b216653346bf405f9b2627c412d8ceb253e172432082731676526400c8bbc808317340c994ab008101760248d8a80b70b0c01a4059a04e5ac42d240538efa005c57c40418e92455201cc6430edd00be173805280370bb40c840198aee0d1409b87dd01fd001ea8a881f00321fd405180072b06213c00d882b0c9242c4330857b0b0a215442688410676005c01c92548037001c00c87f51eba20aa00cc0192bde0064417873b005e016ca16801a8033211402080191086017c02d87470d6e212405195b10f2608046f4863b2b3a0344146401980322134382802f00b22094777881e8083001c020870700ba2112051c007005e0c1c1b840958b824ce2042c2a30549017602f80590b9e3832017c83f005e001c0738041800a2132017d44b107d00660028007808220fc00c8825103e001c175805b00b20174129802f010a0894344815d0d721d3c8e5402f84a600bc003885900ba064c04a80a3058e437ca3e8bc68147021c42c4095904e021e350848501e10216093874d239500be1398858800f001c40c401980322164003804100b6017c02c80851092206441f884b095a0bac04388450d6e1e7c36e815f01760b1c017910c810f2164042884b0d42001c40c8041107e0bac00c884900b6017c02c84c505ba211c1f68319031a028a042c0071032010404282eb107d021600c88590082016c02f8059109220fc0c9831907d20fb4422884700db194c04a401990b20064417806d1096021441582bb21bd01b60038819008220fc175885900da017c02e86a1097a101c86481611086213442984b923ed021640f8041107e0a44003881905d600644178859096620040c986dd0d721d3c81088550d3e17841b383d5219a214c42188450cee17142a64019800e20641648859000e021400c884b08f6586a00cc08500320b8c42c805b00b2212c42286a1097a12dc043873f0d7205740c680f6810f216400c805b285a42cc415408580320b8c42c805b00b20174259880103261fc438186ff0d721e0c8cb874f05aa189400d8845105643fc40f869f2042215200dd5f310550066020883e80131904906400790b201040039117001247bc4178825107e0c5c02d882b05e2518439d874921ea207a004c009222e006416b805f00b201747b9813f0036083c2ed805900be01747b982d7027e006c10782d7226e017c02c8f89055e021423b90d8810b211c42584d11091002600c8009026a0b5a004c0090cfe130ca63812c8013212c33f84c3298e00242ed93e70c6e0aba03ec01f01e5006603e8e6300e2006434f85e12a9a531ca28816d010a020402d805f00b2212442188450d6e1e6c3588087077e0cdc1a28b631099021e2e285cf10a64f84426408580321784a2891e300fa398c34f954d010201c4417883f1086211404282e30c8612742e7814710990066038808710aa016c02f884b1092210c00c880705be1dcc9128844810f01f426182ca810b21248cb90f300b6017c02e849b105e20fc31293ec8033016c02f805910aa21244238d53101a0bea004c84310aa214c02f80591aa61dcc34791970b96016c02e85b7105e20fc31193ec800f016c02f805d000e1ca400c93eb001208b47de807d82ce)))) (q (q (ReplayFast.packedGroup 6 0x31639d8749018903c614880130eda03140f8921081c3020432481330ade1ecc39e87f70cc2198c2ae8ddd061103465d384b5172a0f4406840d38c9215cc33087ff0dde0a4403a80132bca031634680c5096a271c6158b94818b27646158ba6800354540628001034a02f603780bc80030314069806f00a2028c070800116150386a34803c81a703140378d9f031a0314069806f1a7e192480540d380de2d2a062c65d0342067c8f78051002619f406280d30bb20f7447540c580a2031462740d3819a067c8f78051034203140099105031a03c40a4864901e6034c3a587f701c21982079c01305d20b8c55b8367273e2f1a078c0cd033e47bc02881a1018a004c0c691990ffa1ffc36d86ef01a60ba41718ab706ce367c8e98b8a81a7034c188401181024c6400891b681c315742ce89ae816f113400c4049852201246e740b1863e463cac640a18116389a038c0b1038601c42678c630bce03348f7817516b6048c40190d30bd500266318a1b12aa0bac0049551016e2f8c05080690d561ef4a938d791b9e469ca8a8b5b239209bc88840a1816e2f8c63182eb0bce0384ab9840101e100266318955143619040158495095a002426391a31bae17249f282ef10160282004c9550056318c034800917c604a440180f1aa2a2d6a004c955005612b424a8a1b05d600246eb80638406018a077c015067903a612d858681cb545406840e3864a198206ec4c10055034600280508133094c12d8a7a80a3197400c804700e601bc2bc802d00a2169c03a809906d2034483b81a1019a1f448f68f4d202603349b08e0304ee0a8484393ef03a626aa068c27f0031033e3248aee813301cc016806f019e044404c872c817f15fc8dc948e80e701cc02380130cba03bc06880bf01ba02f426680db220a1ce4aa984490cc21fd439d8b4b01c6063490a8bce81c7277c0b840dd86ce004a05fc0d1008e197400980ef00e62d2c32486610ffe1bbc05f95ef29e103460238c4e80e7011c62780470026197407780bd019a2d2c03980d101a7380ca7840d18c9219843ff86ef017f2adc87a8a0680e702fc023865d002603bc05e80cd169600ec1b394a305fe063472183691a7e197400c845b19fe0cfc84380730f9e2f3a05fd3ad05c6011c0098367179d02f601e8b4a81730d041f080188163063495640ab86860062051c0d52b1501e603c8e14807b0a440378c4f01920a440378cf9014614f400986490cba02ac0588dc128ee19843ff86ef007600f2058c0ab052201bc4a28cf9014614f432480130cfa00ec6cb882d1e620e5a055c29100de2514051853d0c922adc05580b10ffe1bbc5038dd123962f3c0c9918f1b3d02c63248d970cc102ae32e8dc128ee095c2e686ce81470a4400980a3035e0a440378db681471924148806f0cc21ffc37787fb0d7a004c0518cf91b6e0c3c01d8ab72a4e42946e040a38c920a4403786610fea1cec0098a071b6e096c1298dc1156e1c54a1c81f121462f3a02dc1c900b5018e2f0827505c2380c11b816707aa018a04dccab0fcd01062af849e803302e404d80190d420b1c242866f0ca232d200cd515008e2fe4068809b0ca2140c05f80a3195e190402089b71602034404d8651197e096c2e480ab29322e0c3408275062a54a4642877100321b9c63a40ab936e028c6578cbf04b61904020830701360aa4536826b05d20704058831501021562051c0d101460a7c04d4041994a0c1c068809b055223bc05e8caf009602ac0a98cbf14da05e402082c71d7d02f60c980bd096626dc04d86510552034c004d0210dde002205fc0bf0101034e2818cbe81a302e465a40cb8c82174427240bd85d602f205cc53d2a2a26dc58081c92a2a029c04d40a38146437c163809a814726dc05c809b0d261a6ca638cbf008e028c12d8bf8814702e42f280472a2a106c04d86930d36531c65f8caf0aee19042f385bf017a31d45c182e3292e028c25584b52c3200ac09d8c84817b011c5fc40b9817a02e2058c09b2a2a02c205ec04717f229b42ea8cbb136e02f46578b8301361f0428a8cb4817f017c04d40b9808e02e205ec0470d361a4c04d92f7017309ac0bc9515008e026c058c41b01c9028e1548c75042e329204dd515198213ac660809b0146545421340a3813633042ea9515014502b62ee80a580ba01b2051ccaf020200b49dd806e80231974008817b0ace11646cd409789920582049c679092d023e50d81c11b85022e70381131c3501b6a0f81f50a6a142c410404b858e012a02ec60b00ba16542cb8003294e519202ec2970a160fac4108b6280ab120c06e4051aa2a12342ea867d2a2a37b40374029805201540c280cb0511001e003818a809f39848984025989e53fc60f4015802a0092025c69f0b2a023a021c4030d2e0a7a01bc69f0ce500ae01b8d9504e627c459d80371b2a00ac64d82c721aa017201bc0051b0600dc0218c38806f00146c1865d0056326c0278d292b7605f2015c04b1b0600ac1be80471872013c69480372be62cea01bc04b1b0627c40158d950b0a00dc33287f50f720df41488649022a00b40378ceb23d24ec469480991545012e01580051b2900ae01586510a060df4023804b1b2627c42c184811a5200ac61c825b00a2360c2c5806d16760b04134905280db012c2408d2900a2360c4f8825b090a35fc32180810056) (ReplayFast.packedGroup 6 0x5ae2c1801882cf15d400c413d891604f2015c2bd00550596261802a82c712fc0154161897a00aa0afc3f90055057633f802a82b30b8c3c8415585c630aa0a8c4b302a1054e2b581ee82a30bac915414b8cf6551a0a4d51501cd05162558612809b0c9c0268822828307040204049828a050402284ad0091051602284b700b5050603384b3008904fe02380688277019c04b8823008904e609b9515060504de1ec804680935654015400180020122058c001016104d60008dc280e30004038400980020022047c001011d014e0008052826700040c44069800201a2098c0011b9d04be000825e825b00041eb412b80020bca093c00104b1049600082648233000434a411580021a12088c00107f9043e00083b8820f0004322410180020fba07fc001063d03f6000846681ef00046d640f380021d92078c0012ae503be000958c81d7000410d40e780024722072c00115f1038e000940c81c3000499e40df80024bb206cc0010d39035e000885681a700046bb40d18002317a067c00114f903260008c0a818f000468740c5800233d2061c00110e502fe0008900817b00044a8409d8002286a04dc001151902660008ac6812f0004631408d8002375a03ec0011a2501ce0008be280df00046bc4067800236c2030c00116b5016e0008d5080a300044ca404580022552020c001138900f600089e4807700044b44029800225fa012c00113ad00860008912803f00046a6401580023752009c001159500462f18353013900161f9802a800300140128021002636dcac187f30e6200545e7801f002200048f78b4b0392551401a82c3007500460088041002a008400283230052007c00980010cfa00946db8dc116962f3c2ea8dd105ca313cac186a704fa1fd43d4803c8023010400a8021000a0c8c014805100264c7400f8001004a17d474387f50fe61cc42e695bb1b6e2d2c5e7947f05ca313c0088ec1007901060028021156d00f6010863f2c720102014d1ef003f54540028013004a00845a58db700b600f2009c01f01920014010951500e600a402282750c761324009855705a644dc9c293f4808b4d840224013800a004c00f80212a2a01cc0148483020d0116002951500260084039802907c2056405e4029800a004c00f800100425454039802906760c8406180c9017e56ec9b0808104ea15448c6855d08c900a600f8005004254540398045000a008400f95150cba026c040965b00e6000406480290e2a16440d9958f26c100a600f80c90186004c002800100420c849b080bf04ea463498c401faa02000200ac51f04ea0014a8a93610179004e00085db0fad000600280e5000205fc0144001800205fc0108013002a2512009c01300422b3c06b801f2a2a119200fc17f004245d200ac2ed156d004e000802103610006a8a817f000200840c280728003060406480d70042367c69f84590cca1ff436d87f50e8e1e040728945003e00acac280bb02d23c246b58013000211d416180150a663f6c09e8fc2803f00846cf89450cba007c04c8c4e803f554435382c31cc2013c00f808c80ab005c0ac4025804200145034021aa2a008402a8025091a019c03740558042146403e8051258a01ba016ce09005500860129515091a00b4037867d23022de4a8a8025091a039c1b3805501b25454073806115c200844cc406180aa5454012848d0bb6039c06c8b130c9219843fa87ff0e761bbc1b3949b17290156a8a8025091a039c1b3951500de0094246802d01ce025c02a84b5018e04c417180cf00c2198202ac0972a2a01bc012848d005a19f48c08b792a2a039c60f82e30cf6173c0378025091a00b433e91810c7e038c3fa87f7093e572c0158b2300aa353a04bd51500de0094246802d0cfa46040738519012e307c5698ba3018a262204bd51500de0094246802d01a20184330864915b9018606680970342396c03084b5068a173ca0040d1aa2a031e0378025091a00b433e918116f102663fe86db031d0236aa880ef0d5501d615a802a804b01f404680c700ea0092046c08d09be5454016408d811a2abc0758025811a009403ed1ef0119009628c80510992009424181a1019a041c0bb8171290204643d991368053028c064402584ea4d8404640218af614641488649022a0144073848d005a01bc01084c9234619843fa87ff0f721bbc01480fd064214b403e80d1068a132c0128099061d0346b2c840f061e307a03ec29129da0d14b1d40298a3215ec324811505220144073802d00de123433087f50f721cec3f987310ffe1bbc01085db01a20a4417f936104da00a48019011053a0a1406f848303420e9c08c4029852253b401485cf056d0086324857b0522039c037802d099212348d186610ffe1bbc3f987310fea1e0439d87b9022a0704add93610c76034c2ed802129da00a494c950b223e1124a75924516a100a65ca949b1819008626491a305224d8413686490cc21fcc39882ff0536076c0108269209500869b0827904ee0a140d0959f0052008403e8e4881a70a449b0826d05fe09aca77829b038e07740ed811d1e6e0a14a40810f0fa103162e48649018a4d92068c479220503164c98573070102fe1f295e50645015614880132bca034c148801301a20384b1c829101a20bc4040864901e20314a1681231c6603cc05f8055003103ce53f84b5151d)) (q (ReplayFast.packedGroup 6 0x1e4a001c003000e01cca8a8027000602b415580070012039c01c8049022a01840c380448073000c05682ab0072025c0408009028e001c07380f705c61cac24e9197031a03340b88123285a018201cc00705fe00348c0402780b6190c00180110102001c07b85e1001254540cd80968023057435281612249000e04b8003002200e426380170d4a463c1558013013a023c129805b01ee0024715802701c642f201cc0130072038404b80110102002402d809d0c86127c2728749239601a49b181968073549c04e80130102025c0018011026200e409a81912a7a03dc9b180688073016c00980810bbe0024057803922d61d240848337255100e6a0280af013a04fc8e54027895202040ae8f30802304449b180fc8007000c088809d001201f404b801300b601140328011004238740378027002e019c034844b23961d240508f62804f01f4032809704a6016c0048135011e04ac11d831d0dc2187401c401180fa016c321809704a6002407b8073299a019c00b808f16b9000e04e807d0026016c25a8003026a025c9b180f7032e032a001c5dd0006009c70293488013004400485d300250026004807c80b3173c03e40118012004403e808d009b173c2e28135002a01748ea4009809a018c09b8059026a170c00a80710011018e02c81350ba2004a02cc04d06e616fc052817d0029006e036801a809b0234008c5cb00fa16fc2e481350b82005402c804d002101662fa818880230cb40088820809b1424166403f8cee385c9ec801480773a0c5ae400780da00fc003816125b5001e9b1805301ae025c022803b026a018c00a85010b86038403681390bea1904024821100ce01a424984a30d5a1bbc36e804d00c220248e2813b013a07c409182f705f216d46fa87f9062602443ea84e92046001a026c09726c6011401d813500c600542e180e10c822bf4026403f810a048c031801500da04e401d8135101207c401f805900fa170c0a2403fa6c6014c03686811e6200ec09a8641010a048c9b1804900c600542e18139101207c401f80e10b6a0ed410880670092024c25186dd09a6011404b80d700d204ec3fc832725de0934035403f87da0fa401f806e810b0324036406380c601b603682030bb628c2036d36300a600ec06c93630092038409a8641011a027407885771c5101669b18053808a0bac04b403ba6c6012434085e504ea0a34af780bb27c203840568cbd06ae0304a5783bb01ca2cdc0ff8ef510420164931803b017a007c06880d305d602da01dc0ad26c60d5c2f2806d2bde15749f08049012e011407280e105d6027412d803a80434d8c010801b28960274011c06100030b0c000401b8036023400d802101e609ac01f864300a606240114053826202742b58ed30b3e04949a9821300c100fe007805a804703cc098809d009204442b58e28804309d434080210a0e4b247fe815f004600fc28f8052807f09d401f820502ad014e00d80f302221a0413a80210a0e3ff4964815f004619e432b8049001e037c7fd85530aba023401dce290c86016a010c01b0092003c09a82ab01fe00ec00a80e10a3e044424980210d5a004c04e80418aee525201dc68104ea498c32b850f1ffa18f40af8023040a2084701402384ea0662010ca19013203440e093728037008ca9380231bd6008c0078021007604d4098801300821fb406e86790035010609a8131013a025c034953c807704c401d813509fe012470190df0176014c02082c30221014e30f805b01f201f2020c0ef026a13fc15584930d5a0354020403b825a04d2010c131004609d40078017231e02c48d18135055605849aa86790092008424984a10d5a1b5c01d8041804a064404d403b89fe03541f4856502360102010c4ff033e159401083e901f2033c17680be80430084176809a8047003c0118017231e014c1f08015026a140415580e10092011c08781112bf6124c0ba86b10076030c07d80408047005413a80490d02147c088802324c64cc409a8e0321be0214410851327aa15740c5925a810b02149a940238a3e003c09881210046005404e814102fb171c00941418222038409f805b008a004c04b8f6326cd0486070801b0269008e2cb802281ab54742938141019d022600a80e10111003e0ca805f024204d40c1805f032a011caf781a1220a43bc06a8049022a003c419833702f906860ca90ef2c3a0f8a0bec05f024204d46ec80152a1e058c33c855b02f9003e090805f001e0402090c0d50241067e01d82ed0185006e024809d0026006c0224199a8de0b820b2c14702ca173c0cc813482cb133c03e4147894a0594266819d012e051c33c936300b602740098643032e13920ced36300e5051e9b18147032f47bc0734147832e059433c84cd094a051c02d80f11c99051e25281650cf213340a382ab0d3647bc0cdc54100c106662e985cb0026051c0464197a6c601cc17180968327170c0048014831f095c37786e11c8a1c72064c1392389031e06380c904b601020c5c08f002502de05b95cc8313004c2e6808c830f04a40a5400f826e003a03ac16300e9061603e804500ca004a0c1c175013906060028163084505fe03384d100dd031625384ab018900fe701803f214105f6a93813080330e4c00c417b870600620bcc389003105d62be801882e70dd400c416f88a200620b6c4570031) (q (ReplayFast.packedGroup 6 0xc13580f3000e00140c2803e800f000491480058012005400880010006007c009800700e60054022801b00ce003c0378049026a1904029800900fa173c07b849d21e650cc25086b900d20034002815b017611fc0c04005801201f409a85cf002a011400d80670092000c0298641003e004c00380f700e60004007806f093a43cca198163000a048c015401f802a000c00d8069008a002403e80010422019400f8679004a3bac0458e071c3604140c0401f84220054001804500a6012409a800900fa173c32084a10da2009c07d401b801a0f8400a800900230044016801280230054108801a801b000c00880070002003c011801f02fe0034a8a8038802300040078023003e05fc00480c50cf2000c00681350c8203bca8a801102660444247806f0e2e0fb40178438803f007c01480f70046008400481350c82000c02c813a8053000401180092a2a036c0108073024e00040b18029001204d4320807d00c2173c02e40238002131400f80032a2a0bfc007802108fa02cc204806e8037008c004c001001e0f4c004817f001a000ca8a801b000e00e601082ff2115006e000800f0146545400a83d3000604d408880130ba201bc00d802f82de019a00dc001001e04cc1e9800902fe19e400a8049001a04d4320849f00de1e2ca7440098012000200ac03900020024000800f02fe4d8c010800d000602a4845400d802a004c000800d01b6133403b80b52a6e0034000802f26c6000c010951505fe00ec1a483e32c96006c26686028077003401ccc79000100be000800d001e56ec09740158002003406d821106a2004600093fb01b613348818113022e05da006c01100fa00540178003000e03dc09a8641009a0004010951505fe0034a07813a805f0054008802d8052000c0038003022a04040248001005a57cc073402d800603dc09a864101e2431a014c003012d005600880150026008e00181350c8203cc135804500fa062c01d4015802a004407780030222012409a8001012e01f402280130316019401380892a4e04c427f86f90a560c7433c87bf0616058c0028022804f0114009807d00ca062c0018097026a190419b80b900d200945ae825301390096000867902c6001403d808b0841005600880ef0006044402481350c82000400a809700fa011400980650316009419b80b900ce01a44118e570cf21d24016870101760542012c003012e04d404495270262053404e40238d723bf401540158022000c088809700fa0114046801304ae0c3c3a48705031606e2008c0110046005400980030002028c09a8097011a059c9c440158022004c0088027002a009409a85010006044400080a3009202740ba809e804f00040518135001e009c0099527026205cc71f803c804f1c3c01280030222012409a8641220e004a012c0010146003c0709527025d008e00f80218006052200fd5ef000100460018007002201ca00dc635039a510402b4011803e006c00080a30b4e545403080450006001c08a80f7026a19040c98049000604ec0a581290021007e00180070291006e00d813100021544b28401b8002028c00781188013001403a4003a8d2000604e801b000215ac09880030aee008c09a4001813a016c321801b0042004c12a8003008e00240008ebd0b1a1b0403e82c326ba0154773804500ce0bb407a4001804a018404e8001000500260128061013a0084009801b026a00240a981308013002428f8002801300840c5813500b6190c04e801b0026095400f800901ee01cc17281bf002a143c17a8021031604d400f80090f2604ac86e4025a896000a011c0470d821e5a00fc01f0091008604e80032896006c001802308a604d42bb802100b601f409584b500b6000c00482c30a3e091407b8073005e0112011c023000500861198002803f0914001401b811a04dc001c003011a016c00f8045012e190c010801f0092000c00482eb004a009c036801b01e600a404e93e5236a187c3a480410f0214242eb922d0a7100a6177809d238a00844048205000601b4079826b05d6190c00f8049001201bc02080290262075486f82b91c8e01840e48e971f46409421795cc8053000c03691c501e609ac00f80492a2a00a49a98e4700c200e47634041802609d409a818b0aee15640c7861d25b900e60378009084a02dc766810d1c6900a62eb9580804f0bac00480f7103a1d24a8a80e7236a0272012c01f00920024af0864305d603dc40e874915fa039c8da831100a200a40a1814a8043025c00f80450012007c02d8021002a19dc3218049013a05249f2402180b6190c00480150cee007c024800300da044425086d709261ab40108025004e004c075807d013a010409a8ebd0bc610945cb40278006007c024805b0c8600540368111012a1f7400480f30bfd009602d8003003e002432180150cee012404b8053008a0094039951500c2042c04e4025812e190c036801304ae146c0f8864326ea394200fd1ef033a025c03080270072020417182c901ce000c066959f024650b439d8749061e031c25a801f02aa009201cc2c905fe039c0018165001200e406682e30012017432182ab003e00943c3855d01d10176171867b02964bc4395402785920bfc07380030012009c038803981e609ac29d40278102070c00180f3002602740ac95e928fa04c400a81f10a1e) (ReplayFast.packedGroup 5 0x20b1c3d282710002000c0078005001a3b5c76c800703b2437c005805f0012121c9fa80812a4a0044134811c802327d450c89a30e6627fc08f87428017000401b8002800f000486a8003836a0044003800f001600140018f3f0026419c0bd9068802700040818047001a09a41f183c7000a3dec82581ab20050046003800520d207640058007000a000c79f8047001e05e483891e70106283a007c00f000e14f40ec800b000a41ca007c0010a7a0764005800520e6121c00092270605001e023800705fd002614c8000800b000414c9515000200140218001001e002400393ef16a201fc053400f8002001c02f94ed000a012c9f7800d09aa000c46c95930b32003c243826b29d61fac225800b03c641f2007c00108061a5cac04009800a003c82e88d9050e0d94004400f80020014025800727de09aca7780111e69002600080050096005a002c00100be000400393ef29e200140ba94ed0156003ca75800d09aa05bc04090ab0f0a1ab475c94ef0f021eb43bf90f3000607dc00a907720ea199c00985e7218a0024ab440138002001c0098b510206001400bc00d07c500260b7800d219e013c06e801d027a002200ac001000e4fbca78800502ea53b4055800f29d6003426a816f010242ac3c286ad1d7253bc73087810f5a1dfc879801316a2194400181f7029e0da41b787710bce0cc42a880152ad21ed400b80dd0055005e0b7800d001305a4004401580020334862866701d9003e000800700262d4400294f1001a135400794ed02da02ac23b907504460dbc1fd924480270004002853d0026168434f8e4b0002001400394f127de003402f94eb0c9613540b7853d037613fc0ba808129da02ac1f3840d0f0a1ab435786b30a5200640ee84408027000400393ef29e200140ba8435037641e2002c001000e53c49f7800d000a15742c9859b16a2004ca75800f010200d40e4864115ba2bbc5ac80150cf60b8c2e48e28802b2bbc12d8b5880270004006800709aa017ca76844b090e00142c9859b27de401c05381db00610016000800708e653ac00684d5000a017c24394ed089641f2002c001000e001486a8b5080230954ad6400d810e0002004c007008e5454a76956929d613540b68e8509a23f143c081290f5a139c5b9400380060d82003c03300010016a78856527dd000e16380018002001414a80050006000400787af000e002400b8013012e01bc04e804500ce094c0b78468801300040028df10012041c001826b01e6001c0888049000200143d7807d0026023404e804502d6019403c8e288013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35464 : (runProg 6 (evenMask 217) (s35464,get4 s35464 0) p35464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h94 h103 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s35464 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R (R Z7521 u82 82) u119 119),(R u1 Z5 1)⟩,⟨Z1056,(R Z5179 u84 84),Z1056,Z1056⟩,⟨(R u121 Z2128 121),Z5601,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z6028 u119 119),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4927,(R (R Z7768 u28 28) u119 119),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),Z5268,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2284 76),Z5668,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6356 u82 82),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z5010,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5453 u63 63) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2512 57),Z5743,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,(R (R Z6644 u99 99) u111 111),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,Z5530,Z1821,Z1821⟩,⟨Z2684,Z5824,Z2684,Z2684⟩,⟨Z3708,Z7007,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4201,(R Z7581 u99 99),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1095,Z5211,Z1095,Z1095⟩,⟨(R Z2183 u122 122),Z5617,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2945 57),Z6068,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4959,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z5290,Z1368,Z1368⟩,⟨(R Z2346 u101 101),Z5689,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R u126 Z3302 126),Z6416,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z598 76),Z5026,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1654 u94 94),Z5471,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2572,(R (R Z5760 u63 63) u127 127),Z2572,Z2572⟩,⟨Z3521,(R (R Z6799 u82 82) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z797 76),(R Z5121 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1860,Z5547,Z1860,Z1860⟩,⟨(R Z2715 u84 84),Z5843,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3742,(R Z7211 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4511 u63 63) u127 127),(R Z7632 u119 119),(R Z87 u82 82)⟩,⟨(R u7 Z1139 7),Z5232,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2238 u111 111),Z5635,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6188,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4976,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1430 76),Z5307,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2382 126),(R (R Z5707 u63 63) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3339,(R Z6496 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z652,Z5043,Z652,Z652⟩,⟨Z1724,Z5490,Z1724,Z1724⟩,⟨Z2620,Z5780,Z2620,Z2620⟩,⟨Z3596,(R Z6844 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z877,(R Z5144 u84 84),Z877,Z877⟩,⟨(R Z1950 u40 40),Z5568,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2774 62),(R (R Z5861 u63 63) u127 127),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3783,(R Z7353 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z247,(R Z4908 u84 84),(R (R Z7717 u99 99) u119 119),Z247⟩,⟨Z1207,Z5248,Z1207,Z1207⟩,⟨(R Z2266 u12 12),(R (R Z5651 u63 63) u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6268 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4992,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1498 u94 94),Z5432,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2461,Z5725,Z2461,Z2461⟩,⟨Z3390,(R Z6553 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z678,(R Z5066 u84 84),Z678,Z678⟩,⟨Z1755,Z5511,Z1755,Z1755⟩,⟨Z2668,Z5800,Z2668,Z2668⟩,⟨Z3651,(R Z6926 u101 101),Z3651,Z3651⟩⟩,⟨⟨Z976,(R Z5161 u84 84),Z976,Z976⟩,⟨(R u104 Z2073 104),(R (R Z5585 u63 63) u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z2813 126),Z5956,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3829,Z7466,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R (R Z7529 u28 28) u82 82),(R u1 Z13 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5183 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2147,Z5605,Z2147,Z2147⟩,⟨Z2922,Z6044,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z314 7),Z4932,(R Z7778 u99 99),(R u7 Z314 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5273,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2289,Z5673,Z2289,Z2289⟩,⟨(R u62 Z3191 62),(R Z6367 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z586 76),Z5014,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1608,Z5457,Z1608,Z1608⟩,⟨(R u121 Z2538 121),Z5747,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,(R (R Z6664 u101 101) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R Z5105 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,Z5535,Z1828,Z1828⟩,⟨Z2693,Z5830,Z2693,Z2693⟩,⟨Z3716,(R (R Z7024 u101 101) u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4365 u63 63) u127 127),(R Z7588 u28 28),(R u1 Z39 1)⟩,⟨Z1105,Z5219,Z1105,Z1105⟩,⟨(R Z2188 u122 122),Z5621,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2954 121),(R Z6092 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4964,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5294,Z1375,Z1375⟩,⟨(R u62 Z2354 62),Z5694,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3306 126),(R Z6440 u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z609,Z5030,Z609,Z609⟩,⟨(R u1 Z1663 1),Z5475,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2584,(R (R Z5767 u63 63) u127 127),Z2584,Z2584⟩,⟨Z3531,(R Z6808 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z811,(R (R (R Z5126 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨(R Z1868 u99 99),Z5552,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2719,Z5848,Z2719,Z2719⟩,⟨Z3757,(R (R Z7256 u28 28) u119 119),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4647 u63 63) u127 127),(R (R Z7672 u99 99) u119 119),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5236,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z5639,Z2242,Z2242⟩,⟨(R u57 Z3022 57),(R Z6208 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4980,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1447,(R (R Z5311 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z5711,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,(R Z6512 u101 101),Z3353,Z3353⟩⟩,⟨⟨Z656,Z5049,Z656,Z656⟩,⟨Z1732,Z5496,Z1732,Z1732⟩,⟨Z2632,Z5784,Z2632,Z2632⟩,⟨Z3615,(R Z6849 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z926,(R Z5148 u84 84),Z926,Z926⟩,⟨(R u104 Z1966 104),Z5572,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 Z2783 62),(R (R Z5865 u63 63) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3795,(R Z7371 u101 101),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z269,(R Z4914 u84 84),(R (R Z7734 u28 28) u99 99),Z269⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5255,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2271,Z5655,Z2271,Z2271⟩,⟨Z3117,Z6300,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z529 76),Z4996,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1515 62),Z5437,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5730,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3422,(R (R Z6568 u28 28) u119 119),Z3422,Z3422⟩⟩,⟨⟨Z689,(R Z5071 u84 84),Z689,Z689⟩,⟨Z1759,Z5515,Z1759,Z1759⟩,⟨Z2672,Z5805,Z2672,Z2672⟩,⟨Z3658,(R (R Z6953 u82 82) u101 101),Z3658,Z3658⟩⟩,⟨⟨Z983,(R Z5165 u84 84),Z983,Z983⟩,⟨(R u57 Z2089 57),Z5589,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,Z5972,Z2826,Z2826⟩,⟨Z3837,Z7484,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R Z7537 u82 82),(R u1 Z17 1)⟩,⟨Z1076,(R Z5187 u84 84),Z1076,Z1076⟩,⟨Z2160,Z5609,Z2160,Z2160⟩,⟨(R u57 Z2933 57),Z6052,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4936 u63 63) u127 127),(R Z7791 u111 111),(R u7 Z337 7)⟩,⟨Z1341,Z5278,Z1341,Z1341⟩,⟨Z2310,(R (R Z5679 u63 63) u127 127),Z2310,Z2310⟩,⟨(R u126 Z3195 126),(R (R Z6392 u82 82) u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5018,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5462,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z5751 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,(R Z6725 u101 101),Z3489,Z3489⟩⟩,⟨⟨Z773,(R Z5111 u84 84),Z773,Z773⟩,⟨(R Z1839 u40 40),Z5539,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2698,(R (R Z5834 u63 63) u127 127),Z2698,Z2698⟩,⟨Z3729,Z7059,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4421,(R Z7593 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5223,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2198,Z5625,Z2198,Z2198⟩,⟨(R u121 Z2958 121),Z6120,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4968,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5299,Z1390,Z1390⟩,⟨(R u62 Z2362 62),Z5699,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3321,(R Z6456 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z631,(R (R Z5035 u63 63) u127 127),Z631,Z631⟩,⟨(R u65 Z1694 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z5771,Z2598,Z2598⟩,⟨Z3572,(R Z6817 u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),(R Z5133 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u39 39),Z5557,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2735,(R (R Z5852 u63 63) u127 127),Z2735,Z2735⟩,⟨Z3761,Z7263,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4713,(R Z7693 u28 28),(R Z163 u12 12)⟩,⟨Z1187,Z5240,Z1187,Z1187⟩,⟨Z2247,Z5643,Z2247,Z2247⟩,⟨(R u121 Z3046 121),(R Z6232 u119 119),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4984,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1469,Z5420,Z1469,Z1469⟩,⟨Z2402,Z5715,Z2402,Z2402⟩,⟨Z3372,(R Z6524 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z663,Z5054,Z663,Z663⟩,⟨Z1743,(R (R Z5502 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R Z2660 u99 99) u119 119),(R (R Z5788 u63 63) u127 127),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3619,(R (R Z6866 u99 99) u111 111),Z3619,Z3619⟩⟩,⟨⟨Z942,(R Z5152 u84 84),Z942,Z942⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5577,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u62 Z2790 62),Z5869,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,(R Z7416 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z293,(R Z4918 u84 84),(R Z7739 u28 28),Z293⟩,⟨(R u57 Z1251 57),Z5259,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2275 76),Z5660,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3121 u122 122),Z6316,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z574 76),Z5002,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1554,Z5443,Z1554,Z1554⟩,⟨(R u104 Z2495 104),Z5734,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3428,Z6588,Z3428,Z3428⟩⟩,⟨⟨(R Z701 u94 94),(R Z5092 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1763,Z5519,Z1763,Z1763⟩,⟨Z2676,(R (R Z5810 u63 63) u127 127),Z2676,Z2676⟩,⟨Z3668,(R Z6965 u101 101),Z3668,Z3668⟩⟩,⟨⟨Z1023,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z5593,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2849 u39 39) u63 63),Z5988,(R (R Z2849 u39 39) u63 63),(R (R Z2849 u39 39) u63 63)⟩,⟨Z3854,(R Z7497 u82 82),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4119 u63 63) u127 127),(R (R (R Z7551 u82 82) u99 99) u119 119),(R u65 Z23 65)⟩,⟨Z1082,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨Z2173,Z5613,Z2173,Z2173⟩,⟨(R u57 Z2939 57),Z6060,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4955,Z387,Z387⟩,⟨Z1359,Z5283,Z1359,Z1359⟩,⟨Z2319,Z5685,Z2319,Z2319⟩,⟨(R u126 Z3202 126),Z6408,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z594 76),Z5022,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1640,Z5466,Z1640,Z1640⟩,⟨Z2560,Z5756,Z2560,Z2560⟩,⟨Z3503,(R Z6793 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R Z780 u12 12),(R Z5116 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1855 104),Z5543,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2706,Z5839,Z2706,Z2706⟩,⟨Z3737,(R Z7097 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4429,Z7610,(R u65 Z65 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5228,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2210,(R (R Z5631 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z2962 121),(R Z6148 u101 101),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4972,Z436,Z436⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5303,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2368 62),Z5703,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3327,Z6480,Z3327,Z3327⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5039,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1715,Z5486,Z1715,Z1715⟩,⟨(R (R Z2611 u82 82) u122 122),Z5775,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3589,(R Z6832 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R Z5138 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1943,Z5563,Z1943,Z1943⟩,⟨(R (R Z2766 u101 101) u119 119),Z5857,(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,⟨Z3776,(R Z7300 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4731 u63 63) u127 127),Z7708,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,Z5244,Z1199,Z1199⟩,⟨Z2254,Z5647,Z2254,Z2254⟩,⟨(R u121 Z3060 121),Z6248,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z484,Z4988,Z484,Z484⟩,⟨Z1485,Z5425,Z1485,Z1485⟩,⟨(R (R Z2425 u39 39) u63 63),Z5719,(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,⟨Z3384,(R Z6535 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z669,(R Z5060 u84 84),Z669,Z669⟩,⟨Z1750,(R (R Z5507 u63 63) u127 127),Z1750,Z1750⟩,⟨(R (R Z2664 u99 99) u119 119),Z5796,(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3644,(R Z6891 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5581,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u126 Z2806 126),Z5906,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3825,(R Z7444 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4923,(R (R Z7752 u28 28) u99 99),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5264,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2279,Z5664,Z2279,Z2279⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6328 u101 101),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),Z5006,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1559,Z5447,Z1559,Z1559⟩,⟨(R u104 Z2500 104),Z5739,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3445,Z6596,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R Z5097 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u39 39),Z5525,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2680,(R (R Z5816 u63 63) u127 127),Z2680,Z2680⟩,⟨Z3675,Z6988,Z3675,Z3675⟩⟩,⟨⟨Z1046,(R Z5175 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2121 121),(R (R Z5597 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2885,(R Z6008 u101 101),Z2885,Z2885⟩,⟨Z3861,(R (R Z7512 u28 28) u82 82),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R (R Z7522 u28 28) u82 82),(R u1 Z6 1)⟩,⟨Z1058,(R Z5180 u84 84),Z1058,Z1058⟩,⟨Z2131,Z5602,Z2131,Z2131⟩,⟨(R u104 Z2916 104),Z6032,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u7 Z305 7),Z4928,(R Z7769 u99 99),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),Z5269,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),Z5670,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 Z3181 62),(R Z6359 u82 82),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5011 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5454,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2515 57),Z5744,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3454,(R Z6648 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z5102 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R (R Z5531 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2685,(R (R Z5827 u63 63) u127 127),Z2685,Z2685⟩,⟨Z3710,Z7014,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,Z7584,(R u1 Z36 1)⟩,⟨Z1098,Z5212,Z1098,Z1098⟩,⟨(R Z2185 u122 122),Z5618,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2946 57),Z6071,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4960,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1369,(R (R Z5291 u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R Z2347 u101 101) u111 111),Z5691,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨(R u126 Z3303 126),(R Z6424 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨(R Z1655 u94 94),(R (R Z5472 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2579,Z5761,Z2579,Z2579⟩,⟨Z3522,(R Z6804 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z800,(R Z5122 u84 84),Z800,Z800⟩,⟨(R u104 Z1861 104),Z5548,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2716 u84 84),Z5844,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3752,Z7216,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4551 u63 63) u127 127),(R Z7636 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2239 u99 99),Z5636,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6192,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4977,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5308,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 Z2384 126),Z5708,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,Z6497,Z3341,Z3341⟩⟩,⟨⟨Z653,Z5044,Z653,Z653⟩,⟨Z1726,Z5491,Z1726,Z1726⟩,⟨Z2623,Z5781,Z2623,Z2623⟩,⟨Z3610,(R Z6846 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z880,(R Z5145 u84 84),Z880,Z880⟩,⟨(R u104 Z1961 104),Z5569,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 Z2777 62),(R (R Z5862 u63 63) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3784,(R Z7358 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z262,(R Z4910 u84 84),Z7728,Z262⟩,⟨Z1223,Z5251,Z1223,Z1223⟩,⟨(R Z2267 u12 12),(R (R Z5652 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6272 u101 101),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4993,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1504 62),Z5433,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2467,Z5726,Z2467,Z2467⟩,⟨Z3412,(R Z6556 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z679,(R Z5068 u84 84),Z679,Z679⟩,⟨Z1756,Z5512,Z1756,Z1756⟩,⟨Z2669,(R (R Z5801 u63 63) u127 127),Z2669,Z2669⟩,⟨Z3653,(R Z6936 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z977,(R Z5162 u84 84),Z977,Z977⟩,⟨(R u104 (R Z2082 u72 72) 104),(R (R Z5586 u63 63) u127 127),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u126 Z2815 126),Z5960,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3830,(R (R Z7468 u99 99) u101 101),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R (R (R Z7530 u28 28) u82 82) u119 119),(R u1 Z14 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5184 u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2151,Z5606,Z2151,Z2151⟩,⟨(R u104 Z2923 104),(R Z6047 u82 82),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4933,(R (R Z7779 u99 99) u111 111),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5274,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2295,Z5674,Z2295,Z2295⟩,⟨(R u62 Z3192 62),(R Z6368 u82 82),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z587 76),Z5015,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,Z5458,Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z5748,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,(R Z6668 u101 101),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R Z5106 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨Z2694,(R (R Z5831 u63 63) u127 127),Z2694,Z2694⟩,⟨Z3718,(R (R Z7026 u101 101) u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4367 u63 63) u127 127),(R Z7589 u28 28),(R u1 Z40 1)⟩,⟨Z1106,Z5220,Z1106,Z1106⟩,⟨Z2189,Z5622,Z2189,Z2189⟩,⟨(R u121 Z2955 121),(R Z6100 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4965 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,Z5295,Z1379,Z1379⟩,⟨(R u62 Z2356 62),Z5695,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3315 u127 127),Z6444,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z620,Z5032,Z620,Z620⟩,⟨(R u1 Z1666 1),Z5476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z5768,Z2585,Z2585⟩,⟨Z3534,(R Z6811 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R Z5127 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z5553,Z1876,Z1876⟩,⟨Z2722,(R (R Z5849 u63 63) u127 127),Z2722,Z2722⟩,⟨Z3758,(R Z7258 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4671 u63 63) u127 127),(R Z7688 u28 28),Z141⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z5640,Z2243,Z2243⟩,⟨(R u57 Z3032 57),(R Z6212 u101 101),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4981,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1450,(R (R Z5312 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u126 Z2391 126),Z5712,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,Z6517,Z3355,Z3355⟩⟩,⟨⟨Z657,(R (R Z5050 u63 63) u127 127),Z657,Z657⟩,⟨Z1734,(R (R Z5498 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2634,(R (R Z5785 u63 63) u127 127),Z2634,Z2634⟩,⟨Z3616,Z6854,Z3616,Z3616⟩⟩,⟨⟨Z932,(R Z5149 u84 84),Z932,Z932⟩,⟨Z1968,Z5573,Z1968,Z1968⟩,⟨(R u62 Z2786 62),Z5866,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3801,Z7375,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z270,(R Z4915 u84 84),(R (R Z7735 u28 28) u101 101),Z270⟩,⟨(R (R Z1234 u72 72) u84 84),Z5256,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u76 Z2272 76),Z5656,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3118 u122 122),Z6304,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z535,Z4999,Z535,Z535⟩,⟨(R u62 Z1516 62),Z5438,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z5731 u63 63) u127 127),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3424,Z6572,Z3424,Z3424⟩⟩,⟨⟨Z693,(R (R (R Z5072 u63 63) u84 84) u127 127),Z693,Z693⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨Z2673,(R (R Z5806 u63 63) u127 127),Z2673,Z2673⟩,⟨Z3661,(R Z6955 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z986,(R Z5167 u84 84),Z986,Z986⟩,⟨(R u57 Z2093 57),Z5590,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2829,(R Z5976 u82 82),Z2829,Z2829⟩,⟨Z3839,(R Z7490 u82 82),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7544 u82 82),(R u1 Z18 1)⟩,⟨Z1077,(R Z5188 u84 84),Z1077,Z1077⟩,⟨Z2161,Z5610,Z2161,Z2161⟩,⟨(R u57 Z2935 57),Z6056,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4952,Z7792,(R u7 Z339 7)⟩,⟨Z1352,Z5279,Z1352,Z1352⟩,⟨Z2313,Z5681,Z2313,Z2313⟩,⟨(R u126 Z3197 126),(R (R Z6400 u82 82) u119 119),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z591 76),Z5019,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5463 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,(R Z6772 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z774,(R Z5112 u84 84),Z774,Z774⟩,⟨Z1842,Z5540,Z1842,Z1842⟩,⟨Z2700,(R (R Z5836 u63 63) u127 127),Z2700,Z2700⟩,⟨Z3732,(R Z7062 u101 101),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4423,(R (R Z7594 u28 28) u111 111),(R u1 Z45 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5224,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2200,Z5626,Z2200,Z2200⟩,⟨(R u121 Z2959 121),Z6124,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4969,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5300,Z1391,Z1391⟩,⟨(R u62 Z2364 62),Z5700,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3322,Z6460,Z3322,Z3322⟩⟩,⟨⟨Z632,Z5036,Z632,Z632⟩,⟨(R u65 Z1695 65),Z5481,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u122 122),Z5772,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3574,(R Z6822 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R Z5135 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u39 39),(R (R Z5558 u63 63) u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2740,Z5854,Z2740,Z2740⟩,⟨Z3762,Z7288,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4719 u63 63) u127 127),(R Z7695 u28 28),(R Z165 u12 12)⟩,⟨Z1193,Z5241,Z1193,Z1193⟩,⟨Z2248,Z5644,Z2248,Z2248⟩,⟨(R u121 Z3047 121),Z6236,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4985,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1470,Z5421,Z1470,Z1470⟩,⟨Z2405,(R (R Z5716 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3373,Z6527,Z3373,Z3373⟩⟩,⟨⟨Z664,(R (R Z5055 u63 63) u127 127),Z664,Z664⟩,⟨Z1744,Z5504,Z1744,Z1744⟩,⟨(R Z2661 u119 119),Z5792,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3620,(R (R Z6868 u99 99) u119 119),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5153 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5578,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u62 Z2792 62),(R (R Z5870 u63 63) u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3820,(R Z7427 u99 99),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4919 u84 84),(R (R Z7740 u28 28) u119 119),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5261,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2276,Z5661,Z2276,Z2276⟩,⟨(R Z3123 u122 122),Z6319,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z575 76),Z5003,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1555,Z5444,Z1555,Z1555⟩,⟨(R u104 Z2497 104),Z5735,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3430,(R Z6589 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R Z702 u94 94),(R Z5093 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,(R (R Z5520 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2677,Z5812,Z2677,Z2677⟩,⟨Z3671,(R Z6976 u101 101),Z3671,Z3671⟩⟩,⟨⟨Z1032,(R Z5172 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z5594,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2850 u39 39) u63 63),(R Z5992 u28 28),(R (R Z2850 u39 39) u63 63),(R (R Z2850 u39 39) u63 63)⟩,⟨Z3858,(R Z7499 u82 82),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4183 u84 84),(R (R Z7566 u82 82) u119 119),(R u65 Z31 65)⟩,⟨Z1088,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1088,Z1088⟩,⟨Z2175,Z5614,Z2175,Z2175⟩,⟨(R u57 Z2940 57),(R Z6063 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4956,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R Z5284 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2320,(R (R Z5686 u63 63) u127 127),Z2320,Z2320⟩,⟨(R u126 Z3207 126),(R Z6409 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z595 76),Z5023,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1641,Z5467,Z1641,Z1641⟩,⟨Z2561,Z5757,Z2561,Z2561⟩,⟨Z3505,(R Z6795 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z782,(R Z5117 u84 84),Z782,Z782⟩,⟨(R u104 Z1856 104),Z5544,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2709,Z5840,Z2709,Z2709⟩,⟨Z3738,(R Z7128 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4431,(R (R Z7612 u99 99) u101 101),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z5229,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,Z5632,Z2213,Z2213⟩,⟨(R u121 Z2963 121),Z6172,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4973,Z440,Z440⟩,⟨(R u90 Z1424 90),Z5304,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2370,(R (R Z5704 u63 63) u127 127),Z2370,Z2370⟩,⟨Z3333,(R Z6484 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5040,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1718,(R (R Z5487 u63 63) u127 127),Z1718,Z1718⟩,⟨(R (R Z2612 u82 82) u122 122),Z5776,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3591,Z6837,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),(R Z5139 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u40 40),Z5564,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2769 u101 101) u119 119),Z5858,(R (R Z2769 u101 101) u119 119),(R (R Z2769 u101 101) u119 119)⟩,⟨Z3778,(R Z7322 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u84 84),(R (R Z7712 u99 99) u101 101),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,Z5245,Z1200,Z1200⟩,⟨Z2256,Z5648,Z2256,Z2256⟩,⟨(R Z3069 u127 127),Z6252,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z485 90),Z4989,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1487,Z5429,Z1487,Z1487⟩,⟨(R (R Z2426 u39 39) u63 63),Z5722,(R (R Z2426 u39 39) u63 63),(R (R Z2426 u39 39) u63 63)⟩,⟨Z3385,(R Z6536 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z675,(R Z5062 u84 84),Z675,Z675⟩,⟨Z1752,(R (R Z5508 u63 63) u127 127),Z1752,Z1752⟩,⟨(R (R Z2665 u99 99) u119 119),Z5797,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3645,Z6892,Z3645,Z3645⟩⟩,⟨⟨Z971,(R Z5158 u84 84),Z971,Z971⟩,⟨(R u104 Z2067 104),Z5582,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z2807 126),Z5918,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3826,(R Z7449 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4924,(R (R (R Z7753 u28 28) u99 99) u119 119),(R Z298 u69 69)⟩,⟨(R u121 Z1274 121),Z5265,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2280,Z5665,Z2280,Z2280⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6336,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),Z5007,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1577 u63 63),Z5448,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2503 u111 111),Z5740,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3446,(R Z6600 u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z5098 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u39 39),Z5526,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2681,Z5819,Z2681,Z2681⟩,⟨Z3677,(R Z6992 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z1047,(R Z5176 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2123 121),Z5598,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6016,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩,⟨Z3862,(R (R Z7515 u82 82) u99 99),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R (R (R Z7524 u28 28) u82 82) u99 99),(R u1 Z10 1)⟩,⟨Z1067,(R Z5181 u84 84),Z1067,Z1067⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨(R u104 Z2920 104),Z6040,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z308 7),Z4930,Z7772,(R u7 Z308 7)⟩,⟨(R u90 Z1317 90),Z5270,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u76 Z2287 76),(R (R Z5671 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3182 62),(R Z6360 u82 82),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z584 76),Z5012,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5455,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2518 57),Z5745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R (R Z6652 u99 99) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),(R Z5103 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,Z5532,Z1826,Z1826⟩,⟨Z2686,Z5828,Z2686,Z2686⟩,⟨Z3712,(R (R Z7016 u99 99) u101 101),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4251 u63 63) u127 127),(R Z7585 u111 111),(R u1 Z37 1)⟩,⟨Z1100,Z5215,Z1100,Z1100⟩,⟨(R Z2186 u122 122),Z5619,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2947 57),(R Z6080 u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4961,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨Z2348,(R (R Z5692 u63 63) u127 127),Z2348,Z2348⟩,⟨(R u126 Z3304 126),(R Z6428 u101 101),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z605,(R (R Z5028 u63 63) u127 127),Z605,Z605⟩,⟨(R Z1656 u94 94),Z5473,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2581,Z5764,Z2581,Z2581⟩,⟨Z3524,(R (R Z6805 u82 82) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z803 76),(R Z5123 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z1862 104),Z5549,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2717 u84 84),(R (R Z5846 u63 63) u127 127),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3754,(R Z7217 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4587 u63 63) u127 127),Z7639,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5234 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2240 u99 99) u111 111),(R (R Z5637 u63 63) u127 127),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨(R u57 Z3020 57),(R Z6196 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4978 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1433 90),(R (R Z5309 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2386 126),Z5709,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z6500,Z3351,Z3351⟩⟩,⟨⟨Z654,(R (R Z5046 u63 63) u127 127),Z654,Z654⟩,⟨Z1729,Z5492,Z1729,Z1729⟩,⟨Z2626,(R (R Z5782 u63 63) u127 127),Z2626,Z2626⟩,⟨Z3613,(R (R Z6847 u28 28) u119 119),Z3613,Z3613⟩⟩,⟨⟨(R Z885 u26 26),(R Z5146 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1962 104),Z5570,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 Z2780 62),Z5863,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3786,(R (R Z7359 u28 28) u111 111),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z267,(R Z4911 u84 84),(R Z7732 u119 119),Z267⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5252,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2269,Z5653,Z2269,Z2269⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6284 u111 111),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4994,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1509 62),Z5434,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5728,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3413,(R (R Z6560 u28 28) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z680,(R Z5069 u84 84),Z680,Z680⟩,⟨Z1757,Z5513,Z1757,Z1757⟩,⟨Z2670,Z5803,Z2670,Z2670⟩,⟨Z3654,Z6937,Z3654,Z3654⟩⟩,⟨⟨Z980,(R Z5163 u84 84),Z980,Z980⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z5964,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3833,(R (R Z7471 u99 99) u111 111),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R Z7531 u82 82),(R u1 Z15 1)⟩,⟨(R Z1074 u69 69),(R Z5185 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2157,(R (R Z5607 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u104 Z2924 104),(R Z6048 u82 82),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z335 7),Z4934,(R Z7780 u99 99),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5275,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2302,Z5676,Z2302,Z2302⟩,⟨(R u62 Z3193 62),(R (R Z6376 u82 82) u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z588 76),Z5016,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1620,Z5459,Z1620,Z1620⟩,⟨(R u121 Z2542 121),(R (R Z5749 u63 63) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R (R Z6672 u101 101) u119 119),Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z5109 u84 84),Z758,Z758⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨Z2695,Z5832,Z2695,Z2695⟩,⟨Z3719,Z7032,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4405,(R (R Z7590 u28 28) u99 99),(R u1 Z41 1)⟩,⟨Z1112,(R (R Z5221 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2194,Z5623,Z2194,Z2194⟩,⟨(R u121 Z2956 121),Z6108,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4966,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨(R u62 Z2358 62),Z5696,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3318,(R Z6448 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z621,Z5033,Z621,Z621⟩,⟨(R u1 Z1668 1),Z5478,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2586,Z5769,Z2586,Z2586⟩,⟨Z3545,Z6814,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R Z5128 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5555,Z1879,Z1879⟩,⟨Z2726,Z5850,Z2726,Z2726⟩,⟨Z3759,Z7261,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4691 u63 63) u127 127),(R Z7689 u28 28),Z160⟩,⟨(R u7 Z1149 7),Z5238,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,Z5641,Z2244,Z2244⟩,⟨(R u57 Z3033 57),Z6220,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4982,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1459,Z5418,Z1459,Z1459⟩,⟨(R u126 Z2393 126),Z5713,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,Z6519,Z3357,Z3357⟩⟩,⟨⟨Z658,Z5052,Z658,Z658⟩,⟨Z1740,Z5500,Z1740,Z1740⟩,⟨Z2635,Z5786,Z2635,Z2635⟩,⟨Z3617,Z6861,Z3617,Z3617⟩⟩,⟨⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨Z1969,Z5574,Z1969,Z1969⟩,⟨(R u62 Z2787 62),(R (R Z5867 u63 63) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3803,(R Z7384 u101 101),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z290,(R Z4916 u84 84),(R Z7737 u28 28),Z290⟩,⟨Z1235,(R (R Z5257 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2273,Z5657,Z2273,Z2273⟩,⟨(R Z3119 u122 122),Z6308,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5000,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 Z1520 62),Z5441,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u104 Z2491 104),Z5732,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3425,(R Z6576 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z696,(R Z5089 u84 84),Z696,Z696⟩,⟨Z1761,Z5517,Z1761,Z1761⟩,⟨Z2674,Z5808,Z2674,Z2674⟩,⟨Z3663,(R Z6961 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z989,(R Z5168 u84 84),Z989,Z989⟩,⟨(R u57 Z2095 57),Z5591,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,Z5980,Z2832,Z2832⟩,⟨Z3840,(R (R Z7491 u28 28) u82 82),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4079,(R (R (R Z7546 u82 82) u99 99) u101 101),(R u65 Z21 65)⟩,⟨Z1079,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨Z2162,Z5611,Z2162,Z2162⟩,⟨(R u57 Z2936 57),Z6057,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4953,(R (R (R Z7820 u99 99) u101 101) u111 111),(R u7 Z340 7)⟩,⟨Z1355,Z5281,Z1355,Z1355⟩,⟨Z2316,Z5683,Z2316,Z2316⟩,⟨(R u126 Z3198 126),Z6404,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5020 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1637,Z5464,Z1637,Z1637⟩,⟨(R u121 Z2550 121),Z5754,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z6773 u101 101),Z3500,Z3500⟩⟩,⟨⟨Z778,(R Z5113 u84 84),Z778,Z778⟩,⟨(R Z1843 u40 40),(R (R Z5541 u63 63) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2703,(R (R Z5837 u63 63) u127 127),Z2703,Z2703⟩,⟨Z3733,(R Z7072 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4425,(R Z7595 u28 28),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),Z5225,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2206,Z5628,Z2206,Z2206⟩,⟨(R u121 Z2960 121),Z6127,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4970,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨(R u62 Z2365 62),(R (R Z5701 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3323,(R Z6468 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z635,Z5037,Z635,Z635⟩,⟨(R (R Z1706 u99 99) u101 101),Z5482,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z5773 u63 63) u127 127),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3575,(R Z6829 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R Z5136 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z5559,Z1924,Z1924⟩,⟨Z2741,Z5855,Z2741,Z2741⟩,⟨Z3763,(R Z7297 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4727 u63 63) u127 127),(R Z7704 u119 119),(R u76 Z182 76)⟩,⟨Z1195,Z5242,Z1195,Z1195⟩,⟨Z2250,Z5645,Z2250,Z2250⟩,⟨(R u121 Z3048 121),(R Z6240 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4986,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1472,Z5423,Z1472,Z1472⟩,⟨Z2408,Z5717,Z2408,Z2408⟩,⟨Z3375,(R Z6532 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z666,(R (R Z5056 u63 63) u127 127),Z666,Z666⟩,⟨Z1746,(R (R Z5505 u63 63) u127 127),Z1746,Z1746⟩,⟨(R (R Z2662 u99 99) u119 119),Z5794,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3633,Z6879,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5154 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5579,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u126 Z2800 126),(R (R Z5871 u63 63) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3823,(R Z7437 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7744 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5262,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u76 Z2277 76),(R (R Z5662 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3124,Z6320,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z576 76),Z5004,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1556,Z5445,Z1556,Z1556⟩,⟨(R u104 Z2498 104),Z5736,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3441,(R Z6592 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R Z703 u94 94),(R Z5095 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,Z5521,Z1773,Z1773⟩,⟨Z2678,(R (R Z5813 u63 63) u127 127),Z2678,Z2678⟩,⟨Z3672,Z6978,Z3672,Z3672⟩⟩,⟨⟨Z1041,(R Z5173 u84 84),Z1041,Z1041⟩,⟨(R u121 Z2117 121),Z5595,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,Z5996,Z2878,Z2878⟩,⟨Z3859,(R (R Z7500 u82 82) u119 119),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7568 u28 28),(R u65 Z32 65)⟩,⟨Z1089,Z5208,Z1089,Z1089⟩,⟨Z2177,Z5615,Z2177,Z2177⟩,⟨(R u57 Z2942 57),(R Z6064 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4957,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z5285,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u101 101) u111 111),Z5687,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6411 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z5024,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1649,Z5468,Z1649,Z1649⟩,⟨Z2563,Z5758,Z2563,Z2563⟩,⟨Z3515,(R (R Z6796 u28 28) u82 82),Z3515,Z3515⟩⟩,⟨⟨(R Z783 u12 12),(R Z5118 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 Z1857 104),Z5545,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2713,Z5841,Z2713,Z2713⟩,⟨Z3739,Z7143,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4435,(R Z7616 u99 99),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5230,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2236 u99 99) u111 111),Z5633,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6176,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4974,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),Z5305,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),Z5705,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,(R Z6492 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5041 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1720,Z5488,Z1720,Z1720⟩,⟨Z2613,Z5777,Z2613,Z2613⟩,⟨Z3593,(R Z6838 u119 119),Z3593,Z3593⟩⟩,⟨⟨(R Z859 u82 82),(R Z5141 u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1948 u40 40),(R (R Z5565 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2770 u101 101),(R (R Z5859 u63 63) u127 127),(R Z2770 u101 101),(R Z2770 u101 101)⟩,⟨Z3780,(R Z7337 u101 101),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4906 u84 84),(R Z7714 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R (R Z5246 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2259,(R (R Z5649 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3071,(R Z6256 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4990 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1495 u94 94),(R (R Z5430 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2427 u39 39) u63 63),Z5723,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,⟨Z3386,(R (R Z6544 u28 28) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z676,(R Z5063 u84 84),Z676,Z676⟩,⟨Z1753,Z5509,Z1753,Z1753⟩,⟨Z2666,Z5798,Z2666,Z2666⟩,⟨Z3647,(R Z6922 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z973,(R Z5159 u84 84),Z973,Z973⟩,⟨(R u104 Z2068 104),(R (R Z5583 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 Z2809 126),(R Z5942 u111 111),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3827,(R (R Z7452 u28 28) u119 119),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4925,(R Z7764 u28 28),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),Z5266,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2281 76),Z5666,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6340 u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z5008,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1579 u63 63),Z5451,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,Z5741,Z2507,Z2507⟩,⟨Z3447,Z6615,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R Z5099 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨Z2682,Z5821,Z2682,Z2682⟩,⟨Z3706,(R (R Z7000 u28 28) u119 119),Z3706,Z3706⟩⟩,⟨⟨Z1049,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨(R u121 Z2125 121),Z5599,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2900 u64 64),(R Z6020 u111 111),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨Z3863,(R Z7518 u82 82),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R (R Z7527 u28 28) u82 82),(R u1 Z12 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2141,Z5604,Z2141,Z2141⟩,⟨(R u104 Z2921 104),Z6043,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u7 Z309 7),Z4931,Z7774,(R u7 Z309 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5271,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2288 76),Z5672,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3183 62),(R (R Z6364 u28 28) u82 82),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u76 Z585 76),Z5013,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1606,Z5456,Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,(R Z6660 u101 101),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),(R Z5104 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z5533,Z1827,Z1827⟩,⟨Z2690,Z5829,Z2690,Z2690⟩,⟨Z3713,(R Z7023 u101 101),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4343,Z7586,(R u1 Z38 1)⟩,⟨Z1102,Z5216,Z1102,Z1102⟩,⟨(R Z2187 u122 122),Z5620,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2948 57),Z6087,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4963,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,Z5293,Z1373,Z1373⟩,⟨(R u62 Z2351 62),Z5693,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3305 126),Z6436,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z606,Z5029,Z606,Z606⟩,⟨(R Z1658 u94 94),Z5474,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2582,Z5766,Z2582,Z2582⟩,⟨Z3528,Z6807,Z3528,Z3528⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5125 u84 84),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u104 Z1863 104),(R (R Z5550 u63 63) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2718 u84 84),Z5847,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3756,(R Z7238 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4619 u63 63) u127 127),(R (R Z7667 u99 99) u101 101),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5235,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2241 u99 99) u111 111),Z5638,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨(R u57 Z3021 57),Z6200,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,Z4979,Z473,Z473⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5310,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2388 126),Z5710,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,(R Z6508 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z655,Z5048,Z655,Z655⟩,⟨Z1731,(R (R Z5493 u63 63) u127 127),Z1731,Z1731⟩,⟨Z2631,Z5783,Z2631,Z2631⟩,⟨Z3614,Z6848,Z3614,Z3614⟩⟩,⟨⟨Z917,(R (R (R Z5147 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨(R u104 Z1963 104),(R (R Z5571 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2781 62),Z5864,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,Z7368,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z268,(R Z4912 u84 84),(R Z7733 u28 28),Z268⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5254,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2270,Z5654,Z2270,Z2270⟩,⟨Z3114,(R Z6292 u119 119),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z523 76),Z4995,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1510 62),Z5436,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2477 u64 64),Z5729,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3415,(R Z6563 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z683,(R Z5070 u84 84),Z683,Z683⟩,⟨Z1758,Z5514,Z1758,Z1758⟩,⟨Z2671,Z5804,Z2671,Z2671⟩,⟨Z3656,(R Z6950 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z982,(R (R (R Z5164 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨(R u57 Z2086 57),Z5588,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),Z5968,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3835,(R (R Z7473 u99 99) u119 119),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R Z7535 u82 82),(R u1 Z16 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2159,Z5608,Z2159,Z2159⟩,⟨(R Z2926 u119 119),Z6051,(R Z2926 u119 119),(R Z2926 u119 119)⟩⟩,⟨⟨(R u7 Z336 7),Z4935,(R Z7783 u101 101),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5276 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2304,Z5678,Z2304,Z2304⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6380 u82 82) u101 101),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z5017,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5461,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2544 121),Z5750,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R (R Z6708 u111 111) u119 119),Z3472,Z3472⟩⟩,⟨⟨Z762,(R Z5110 u84 84),Z762,Z762⟩,⟨Z1838,Z5538,Z1838,Z1838⟩,⟨Z2697,Z5833,Z2697,Z2697⟩,⟨Z3725,(R Z7058 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4419 u63 63) u127 127),(R (R Z7591 u28 28) u101 101),(R u1 Z42 1)⟩,⟨Z1118,Z5222,Z1118,Z1118⟩,⟨Z2196,(R (R Z5624 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u121 Z2957 121),Z6112,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4967,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R (R Z5297 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u62 Z2360 62),(R (R Z5697 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3319,Z6452,Z3319,Z3319⟩⟩,⟨⟨Z625,Z5034,Z625,Z625⟩,⟨(R u1 Z1672 1),Z5479,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z5770,Z2589,Z2589⟩,⟨Z3546,Z6816,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),(R Z5132 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u39 39),Z5556,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2731,(R (R Z5851 u63 63) u127 127),Z2731,Z2731⟩,⟨Z3760,(R Z7262 u111 111),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4707 u63 63) u127 127),(R (R Z7690 u28 28) u99 99),(R Z162 u12 12)⟩,⟨Z1182,Z5239,Z1182,Z1182⟩,⟨Z2245,(R (R Z5642 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u57 Z3034 57),(R Z6224 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4983,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,Z5419,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z5714,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z6520,Z3359,Z3359⟩⟩,⟨⟨Z660,(R (R Z5053 u63 63) u127 127),Z660,Z660⟩,⟨Z1741,Z5501,Z1741,Z1741⟩,⟨Z2637,(R (R Z5787 u63 63) u127 127),Z2637,Z2637⟩,⟨Z3618,(R (R Z6863 u99 99) u101 101),Z3618,Z3618⟩⟩,⟨⟨Z940,(R Z5151 u84 84),Z940,Z940⟩,⟨(R Z1975 u101 101),(R (R Z5576 u63 63) u127 127),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u62 Z2789 62),(R (R Z5868 u63 63) u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3805,(R Z7413 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z292,(R Z4917 u84 84),(R (R Z7738 u28 28) u111 111),Z292⟩,⟨(R u57 Z1248 57),Z5258,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,Z5659,Z2274,Z2274⟩,⟨(R Z3120 u122 122),(R Z6312 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5001 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,(R (R Z5442 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2493,Z5733,Z2493,Z2493⟩,⟨Z3427,(R Z6580 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R Z699 u94 94),(R Z5091 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1762,Z5518,Z1762,Z1762⟩,⟨Z2675,Z5809,Z2675,Z2675⟩,⟨Z3665,Z6962,Z3665,Z3665⟩⟩,⟨⟨(R Z992 u28 28),(R Z5170 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2105,Z5592,Z2105,Z2105⟩,⟨Z2838,Z5984,Z2838,Z2838⟩,⟨Z3841,(R (R Z7494 u82 82) u99 99),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4081,(R (R (R Z7549 u82 82) u99 99) u111 111),(R u65 Z22 65)⟩,⟨Z1080,(R Z5190 u84 84),Z1080,Z1080⟩,⟨Z2171,Z5612,Z2171,Z2171⟩,⟨(R u57 Z2938 57),Z6059,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4954,(R (R (R Z7822 u99 99) u101 101) u119 119),(R u7 Z342 7)⟩,⟨Z1358,Z5282,Z1358,Z1358⟩,⟨Z2318,Z5684,Z2318,Z2318⟩,⟨(R u126 Z3201 126),Z6407,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z593 76),Z5021,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1638,Z5465,Z1638,Z1638⟩,⟨(R u121 Z2551 121),Z5755,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,(R Z6786 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1844 u40 40),Z5542,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2704,Z5838,Z2704,Z2704⟩,⟨Z3735,Z7073,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4427,(R (R Z7596 u28 28) u119 119),(R u65 Z63 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5226,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2207,Z5630,Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z6136,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4971,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1421 90),(R (R Z5302 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2367 62),Z5702,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,(R Z6472 u101 101),Z3326,Z3326⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5038,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1712,Z5483,Z1712,Z1712⟩,⟨(R (R Z2610 u82 82) u122 122),Z5774,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3579,Z6830,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z5562,Z1931,Z1931⟩,⟨Z2744,(R (R Z5856 u63 63) u127 127),Z2744,Z2744⟩,⟨Z3775,Z7298,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4729 u63 63) u127 127),(R Z7705 u99 99),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1197,Z5243,Z1197,Z1197⟩,⟨Z2253,(R (R Z5646 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u121 Z3058 121),Z6244,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4987,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1484,Z5424,Z1484,Z1484⟩,⟨(R Z2423 u39 39),Z5718,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3382,(R Z6533 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z667,(R Z5059 u84 84),Z667,Z667⟩,⟨Z1749,Z5506,Z1749,Z1749⟩,⟨(R Z2663 u99 99),(R (R Z5795 u63 63) u127 127),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3642,(R Z6883 u119 119),Z3642,Z3642⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5155 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5580 u63 63) u127 127),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u126 Z2803 126),(R (R Z5872 u63 63) u127 127),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3824,Z7440,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4922,(R Z7746 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5263,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2278 76),Z5663,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6324 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),Z5005,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1558,Z5446,Z1558,Z1558⟩,⟨Z2499,(R (R Z5737 u63 63) u127 127),Z2499,Z2499⟩,⟨Z3443,Z6595,Z3443,Z3443⟩⟩,⟨⟨(R Z704 u94 94),(R Z5096 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1787 u39 39),Z5522,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2679,Z5814,Z2679,Z2679⟩,⟨Z3674,(R Z6986 u101 101),Z3674,Z3674⟩⟩,⟨⟨Z1044,(R Z5174 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z5596,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2882,(R Z6004 u99 99),Z2882,Z2882⟩,⟨Z3860,(R Z7508 u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7578 u28 28),(R u65 Z33 65)⟩,⟨Z1090,Z5209,Z1090,Z1090⟩,⟨Z2180,(R (R Z5616 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u57 Z2943 57),Z6067,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4958,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),Z5288,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u101 101) u111 111),Z5688,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨(R u126 Z3301 126),(R Z6412 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z597 76),Z5025,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1652,Z5470,Z1652,Z1652⟩,⟨Z2566,Z5759,Z2566,Z2566⟩,⟨Z3519,(R Z6797 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z796 76),(R Z5120 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1859,Z5546,Z1859,Z1859⟩,⟨(R Z2714 u84 84),(R (R Z5842 u63 63) u127 127),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3741,(R Z7195 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4467 u63 63) u127 127),Z7628,(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5231,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2237 u99 99) u111 111),Z5634,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6184,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4975,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,(R (R Z5306 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2380 126),(R (R Z5706 u63 63) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,(R Z6493 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5042,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨Z2619,(R (R Z5778 u63 63) u127 127),Z2619,Z2619⟩,⟨Z3595,(R Z6839 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z868,(R Z5142 u84 84),Z868,Z868⟩,⟨Z1949,Z5566,Z1949,Z1949⟩,⟨Z2772,Z5860,Z2772,Z2772⟩,⟨Z3782,(R Z7346 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4907 u84 84),(R (R Z7715 u99 99) u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,Z5247,Z1205,Z1205⟩,⟨(R Z2264 u12 12),Z5650,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3092 u64 64),Z6260,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z493,Z4991,Z493,Z493⟩,⟨(R Z1496 u94 94),Z5431,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,(R (R Z5724 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3388,(R (R Z6548 u28 28) u101 101),Z3388,Z3388⟩⟩,⟨⟨Z677,(R Z5064 u84 84),Z677,Z677⟩,⟨Z1754,Z5510,Z1754,Z1754⟩,⟨Z2667,Z5799,Z2667,Z2667⟩,⟨Z3649,Z6923,Z3649,Z3649⟩⟩,⟨⟨Z974,(R Z5160 u84 84),Z974,Z974⟩,⟨(R u104 Z2070 104),Z5584,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z2812 126),Z5955,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3828,Z7459,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4926,(R (R Z7765 u28 28) u119 119),(R u7 Z303 7)⟩,⟨(R u121 Z1277 121),(R (R Z5267 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2283 76),Z5667,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6348 u119 119),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5009,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5452,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z5742 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,(R (R Z6632 u99 99) u101 101),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),(R Z5100 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z5529,Z1820,Z1820⟩,⟨Z2683,(R (R Z5822 u63 63) u127 127),Z2683,Z2683⟩,⟨Z3707,Z7005,Z3707,Z3707⟩⟩,⟨⟨Z1054,(R Z5178 u84 84),Z1054,Z1054⟩,⟨(R u121 Z2126 121),Z5600,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6024,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,⟨Z3864,(R Z7520 u82 82),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35464 ok35464)
