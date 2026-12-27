import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s24308 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 100067638165556) (lf 548871) (lf 548871)) (node (lf 106114751783085) (lf 8486367067296275890234) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406084) (lf 7231862344203410636812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523735135)) (node (node (lf 5435957261) (lf 126458065109076) (lf 5435957261) (lf 5435957261)) (node (lf 35737953542185) (lf 8855464095949909688410) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810589) (lf 882786897804951572) (lf 1810589) (lf 1810589)) (lf 3309867)) (node (node (lf 6375612447) (lf 1026920777309929512) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1103483074916057126) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 8781559996377811468324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681)) (node (node (lf 57728186064937) (lf 1116987274044571692) (lf 57728186064937) (lf 57728186064937)) (node (lf 12175256455500754599946) (lf 7969786148149640167432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856913457) (lf 1071967769371410506) (lf 62129856913457) (lf 62129856913457)) (lf 1080966172666970123))) (node (node (node (lf 1613973) (lf 112162400469046) (lf 1613973) (lf 1613973)) (node (lf 3557187619) (lf 954868682575216704) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881943) (lf 972854492306014220) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 46732801187861) (lf 15301853284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 1103478674856214536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038111) (lf 999881587628425238) (lf 14967038111) (lf 14967038111)) (lf 3473717)) (node (node (lf 10625612834976808796176) (lf 1117002666804314152) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 134703328591940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 828753597881057318) (lf 57731139051561) (lf 57731139051561)) (lf 3457381)) (node (node (lf 26941055082509) (lf 963869284760207412) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 7969885227341442498568) (lf 121509793849485) (lf 121509793849485)) (lf 1666396739890462770) (lf 1117012562409111563))) (node (node (node (lf 352267) (lf 136351925076026) (lf 352267) (lf 352267)) (node (lf 1098979476296319124) (lf 918844283602698312) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882121) (lf 828743699054985236) (lf 66526426882121) (lf 66526426882121)) (lf 3195157)) (node (node (lf 12215107735) (lf 819740902544556060) (lf 12215107735) (lf 12215107735)) (node (lf 69823216705591) (lf 134699570495500) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 882790196339834906) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 15369347237) (lf 126452293746728) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 5682263782215928414216) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857723052202) (lf 882802290967740464) (lf 130857723052202) (lf 130857723052202)) (lf 3252619)) (node (node (lf 1062946280693858444) (lf 9150422830154240180278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (lf 2023543) (lf 119857237147676))) (node (node (node (lf 647179) (lf 125357748158536) (lf 647179) (lf 647179)) (node (lf 105015642841239) (lf 8855473095452583051340) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 8781388850795878055956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211553)) (node (node (lf 119859250954395) (lf 954857684640038952) (lf 119859250954395) (lf 119859250954395)) (node (lf 864796144030826654) (lf 134700510019610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 7969741127546529169444) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)) (node (node (lf 26940786663461) (lf 9150449846254446313516) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574767) (lf 104460584615998) (lf 69826572574767) (lf 69826572574767)) (lf 15435874315)) (node (node (lf 11745452199) (lf 8043744286519220420662) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (lf 16577650871) (lf 15435874344)))) (node (node (node (node (lf 286739) (lf 112162266251316) (lf 286739) (lf 286739)) (node (lf 132504104607917) (lf 8486421110491804434490) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 7231871351402665394188) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1040505)) (node (node (lf 3288604689) (lf 119861129461846) (lf 3288604689) (lf 3288604689)) (node (lf 11511056563710617616424) (lf 1117012562812010586) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1826911) (lf 81370840432660) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 4228112407) (lf 900825483422728232) (lf 4228112407) (lf 4228112407)) (node (lf 11953868503918762827842) (lf 1103489672657010736) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 57731273498665) (lf 1071946878650482724) (lf 57731273498665) (lf 57731273498665)) (lf 3490139)) (node (node (lf 89464347826474012186542088) (lf 8855256909476329340980) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14698537163) (lf 7305739390291907379208) (lf 14698537163) (lf 14698537163)) (lf 7583965233) (lf 105561572507659))) (node (node (node (lf 188423) (lf 125356540198966) (lf 188423) (lf 188423)) (node (lf 12550856883) (lf 8855419045659984740416) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 675621313334919188) (lf 122609976631495) (lf 122609976631495)) (lf 3326217)) (node (node (lf 1243039680132513813) (lf 136355548954736) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 105015911276715) (lf 134699302060040) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967087321) (lf 828746997589868570) (lf 14967087321) (lf 14967087321)) (lf 3408183)) (node (node (lf 2885984291) (lf 1026937269984591912) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 134703731245130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 7969876236634862157862) (lf 66527500509225) (lf 66527500509225)) (lf 3457383)) (node (node (lf 1351104630041640972) (lf 8855464075059188760628) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 990904631520952460) (lf 972852292208951304) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007219) (lf 1117024657037197323))) (node (node (node (lf 9887652997286160605194) (lf 116561118134336) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 31339772698647) (lf 8855464086054305038408) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043093) (lf 81369229426708) (lf 136903762043093) (lf 136903762043093)) (lf 3211543)) (node (node (lf 117659959279767) (lf 9150449837458353291292) (lf 117659959279767) (lf 117659959279767)) (node (lf 96114251522628260181950494) (lf 1103486372243030036) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603336999258325028) (lf 91264834125856) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439)) (node (node (lf 56628003282983) (lf 6715425585324827770924) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 6789068426640514777096) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941733) (lf 882806687403638840) (lf 1941733) (lf 1941733)) (lf 3506553)) (node (node (lf 4228259887) (lf 8043645207327418089526) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 7305577262904345001996) (lf 14966972619) (lf 14966972619)) (lf 8121147447) (lf 136349911810076))) (node (node (node (lf 81605370723245044590002182) (lf 13422805064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 1117004866230616140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 747678907372978196) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 18143888236557) (lf 94566456066088) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 16442523680) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 7453250307880231714852) (lf 131407143526599) (lf 131407143526599)) (lf 3211601)) (node (node (lf 31339370061863) (lf 9150503889449974857772) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502125765) (lf 8191093033839028895752) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584177088541343790) (lf 891820485338775620) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 131948911853575)) (node (node (lf 16040452263) (lf 9150566945342316298294) (lf 16040452263) (lf 16040452263)) (node (lf 119861130461395) (lf 693631313797922828) (lf 119861130461395) (lf 119861130461395)) (lf 66527500640313) (lf 98967589650476)))) (node (node (node (node (lf 1155209) (lf 125356405981236) (lf 1155209) (lf 1155209)) (node (lf 1080969475564880044) (lf 1026922978078392378) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106488855) (lf 7010591487311040937996) (lf 48934106488855) (lf 48934106488855)) (lf 991297)) (node (node (lf 11879456909) (lf 136353804124246) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184565) (lf 9150666049822886068324) (lf 136902151184565) (lf 136902151184565)) (node (lf 12913148743045081579550) (lf 999881586956828694) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211569)) (node (node (lf 12819095707) (lf 1080969471201902632) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1103486374658949176) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 792724800862027814) (lf 66527500755017) (lf 66527500755017)) (lf 3277151)) (node (node (lf 10994520702000933650442) (lf 8855301945472603127860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 7305766411889671651336) (lf 44535388921869) (lf 44535388921869)) (lf 132507124990128) (lf 1080973869248479243))) (node (node (node (lf 40134926016521) (lf 12214845494) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363446580124630417428) (lf 8855464081656258527296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976533143) (lf 6789095454835348815892) (lf 122609976533143) (lf 122609976533143)) (lf 3260685)) (node (node (lf 14295670933) (lf 810733698323644444) (lf 14295670933) (lf 14295670933)) (node (lf 104466155454634) (lf 1103472078054785036) (lf 104466155454634) (lf 104466155454634)) (node (lf 1818840) (lf 84667764310042) (lf 1818840) (lf 1818840)) (lf 3391803)) (node (node (lf 29140078370853) (lf 117656200593448) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570236615) (lf 134705073422430) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906660523) (lf 91266445082662) (lf 15906660523) (lf 15906660523)) (lf 3260783)) (node (node (lf 95119232770189) (lf 9150666023434607001652) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 999873891047030792) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 94568469331996))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104703966975552176150) (lf 1080973870188331080) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368585) (lf 6789140490831622602772) (lf 14564368585) (lf 14564368585)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 954848891365916700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372719) (lf 1103503964429336596) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260036) (lf 107759119400992) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293511)) (node (node (lf 88859811084653856798556166) (lf 9150395803058917769260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 5682272789415183171592) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177933) (lf 972878680488017976) (lf 16175177933) (lf 16175177933)) (lf 3416479)) (node (node (lf 7449468971) (lf 9150449851752004452406) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 8191020978444014092300) (lf 16040845519) (lf 16040845519)) (lf 7986798679) (lf 12214255656))) (node (node (node (lf 1433759) (lf 125358016593996) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 1026937271729553492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867210) (lf 7010591491709087449108) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227943)) (node (node (lf 86321998758028) (lf 981883680853491752) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953567416) (lf 1103483074781839396) (lf 12953567416) (lf 12953567416)) (node (lf 135805726941351) (lf 7010591500505180471332) (lf 135805726941351) (lf 135805726941351)) (lf 3342673)) (node (node (lf 57728185999399) (lf 963864886713696300) (lf 57728185999399) (lf 57728185999399)) (node (lf 118760746303684) (lf 6789149491433807593480) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194319) (lf 1071964470836527172) (lf 16175194319) (lf 16175194319)) (lf 918828887084204043)) (node (node (lf 35737416605737) (lf 1035927978309894198) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522516036) (lf 828739301008474124) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 136905708437688) (lf 116559775957036)))) (node (node (node (node (lf 1220749) (lf 12080627764) (lf 1220749) (lf 1220749)) (node (lf 1080969475564863632) (lf 900825487046672448) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110882003) (lf 882782499758440460) (lf 122610110882003) (lf 122610110882003)) (lf 3318163)) (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 1117024657439916144) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070935) (lf 882787997316579350) (lf 14967070935) (lf 14967070935)) (lf 3326257)) (node (node (lf 14966841503) (lf 954873077803057192) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 134702523285560) (lf 15369674949) (lf 15369674949)) (node (lf 62129454227529) (lf 7453313359374526644262) (lf 62129454227529) (lf 62129454227529)) (lf 3514795)) (node (node (lf 1417261) (lf 9150503893848021368884) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 882780299124572168) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974899) (lf 1117004865827602443))) (node (node (node (lf 9740205152083120300038) (lf 117660227125306) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101716973740181) (lf 1080969472141819968) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 693635711844433940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 10256777031044682629126) (lf 774704906270769180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244535) (lf 1103489670241091596) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 7453223280784909303834) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 10773132750418941878306) (lf 1117018059967332392) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 126458200178887) (lf 630578716770140168) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040681643) (lf 972870984980430890) (lf 16040681643) (lf 16040681643)) (lf 3482023)) (node (node (lf 130303739076749) (lf 7822257256844736544822) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 666609712812425228) (lf 7449747535) (lf 7449747535)) (lf 2040053) (lf 109961632350236))) (node (node (node (lf 918828892453732493) (lf 112163608428616) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015777091751) (lf 963882478899740748) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 738671708118220820) (lf 1794139) (lf 1794139)) (lf 3375389)) (node (node (lf 120409073901723) (lf 9150666010240467468316) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 1103483073842315286) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 130849266532384) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 15436464295) (lf 819749698637578284) (lf 15436464295) (lf 15436464295)) (node (lf 48933166948361) (lf 738665108095631368) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 882809985938522174) (lf 15906480301) (lf 15906480301)) (lf 12885426187)) (node (node (lf 11879702699) (lf 9150503894947532996662) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540187664) (lf 6051225687487578062860) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16712130775) (lf 14227767336))) (node (node (node (lf 1187857) (lf 13691240524) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 1117009264277127252) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 828743702276407316) (lf 14832853197) (lf 14832853197)) (lf 3408169)) (node (node (lf 1302559) (lf 98964502642728) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 134701180911652) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 7969876235535350530084) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473749)) (node (node (lf 31338833158153) (lf 9150611975841031946284) (lf 31338833158153) (lf 31338833158153)) (node (lf 118760746287240) (lf 8191102041038283653128) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911023) (lf 972886378143219782) (lf 16040911023) (lf 16040911023)) (lf 1080962874132037643)) (node (node (lf 62125695639569) (lf 7379562422871689527354) (lf 62125695639569) (lf 62125695639569)) (node (lf 1531272257522401300) (lf 76971182915596) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007277) (lf 126455380754476))))) (node (node (node (node (node (lf 155659) (lf 102266661453876) (lf 155659) (lf 155659)) (node (lf 132503030849709) (lf 9150449853951027707962) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406036) (lf 7969732107153134878732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523735103)) (node (node (lf 2214731785) (lf 131955623329876) (lf 2214731785) (lf 2214731785)) (node (lf 66524816023605) (lf 9150612001129799385178) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832804045) (lf 891794095449096212) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 2080595991) (lf 100064014286888) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 134701315129382) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 999889283538616356) (lf 62129454243941) (lf 62129454243941)) (lf 3359067)) (node (node (lf 57727649128457) (lf 7084369478396991160372) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416455883) (lf 792708308187611144) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 118754235842640) (lf 62129856716849) (lf 62129856716849)) (lf 1116994970222805003))) (node (node (node (lf 1613989) (lf 116560447045686) (lf 1613989) (lf 1613989)) (node (lf 3959873587) (lf 963875881829974080) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 1071933684510949388) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 1243022086335799314) (lf 131956831289446) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1414164371814563866) (lf 1103483072902791176) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099727) (lf 1071939182069088278) (lf 122610245099727) (lf 122610245099727)) (lf 3506485)) (node (node (lf 1297071879269629968) (lf 954875276826345512) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217785703672605851654) (lf 134703462613062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 8781478932684030279718) (lf 66528037642313) (lf 66528037642313)) (lf 3506533)) (node (node (lf 11068262641749675245580) (lf 8412697181293080428596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871693) (lf 8191246156226359771144) (lf 130305886871693) (lf 130305886871693)) (lf 2023669) (lf 1080989262411497483))) (node (node (node (lf 614411) (lf 12483280954) (lf 614411) (lf 614411)) (node (lf 1098977826827436180) (lf 9150539933640156676168) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865737) (lf 855765297221861396) (lf 66526426865737) (lf 66526426865737)) (lf 3227925)) (node (node (lf 14362591383) (lf 7084387479601361141788) (lf 14362591383) (lf 14362591383)) (node (lf 96111964126363120197550110) (lf 1103472078591655956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727339076) (lf 84669375315994) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3195205)) (node (node (lf 15369412773) (lf 1117024657037197352) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 666607513789169672) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757540335786) (lf 972874283515314224) (lf 129757540335786) (lf 129757540335786)) (lf 3408249)) (node (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 6789068428839538032652) (lf 7449731143) (lf 7449731143)) (lf 8523817079) (lf 125354795368476))) (node (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (node (lf 100617327796375) (lf 1035940072937799756) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 6789149498030877360148) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244321)) (node (node (lf 119859250970779) (lf 1026915279751708712) (lf 119859250970779) (lf 119859250970779)) (node (lf 860289795624386718) (lf 134701180551200) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798918) (lf 8191102056431446442020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125)) (node (node (lf 31338833174565) (lf 864785694911365164) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745161) (lf 6789140484234552836104) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291535) (lf 999903577860980798) (lf 69826438291535) (lf 69826438291535)) (lf 1032203)) (node (node (lf 12819226795) (lf 8486466144289054965814) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 7231817308207136849932) (lf 14430150867) (lf 14430150867)) (lf 1117028512710705334) (lf 16107044904)))) (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (node (lf 132503030833297) (lf 918836587021303866) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 7453250294686092181516) (lf 1761367) (lf 1761367)) (lf 1040497)) (node (node (lf 5436088337) (lf 125358687682646) (lf 5436088337) (lf 5436088337)) (node (lf 106115288719541) (lf 8855473108646722584676) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451415) (lf 972858890352525332) (lf 69825364451415) (lf 69825364451415)) (lf 3506477)) (node (node (lf 6375596055) (lf 981890277923356712) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512800755778) (lf 134701986218032) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642343) (lf 6789167522324991524902) (lf 66528037642343) (lf 66528037642343)) (lf 3539291)) (node (node (lf 89464347826477860678582280) (lf 819754096684089396) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119860593524939) (lf 828737103596027912) (lf 119860593524939) (lf 119860593524939)) (lf 132507192107185) (lf 954873077803057163))) (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 9150566950839874437184) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 675621314945531924) (lf 122609976631447) (lf 122609976631447)) (lf 3178765)) (node (node (lf 12147990677) (lf 16107159664) (lf 12147990677) (lf 12147990677)) (node (lf 105015911276699) (lf 1103463281961631756) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899970264) (lf 855768595756744730) (lf 14899970264) (lf 14899970264)) (lf 3522871)) (node (node (lf 2886000675) (lf 1117009263874179112) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 16442523728) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 882796793409601574) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539303)) (node (node (lf 1351106279510409228) (lf 9150611980239078457396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062962225558880396) (lf 999873890375827464) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023651) (lf 131949851967499))) (node (node (node (lf 9887797112474236461066) (lf 117660629778496) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 34638307581975) (lf 9150611991234194735176) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 972858889278324756) (lf 14564384969) (lf 14564384969)) (lf 3227927)) (node (node (lf 1269787) (lf 864776898818342940) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 1103489670777962516) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603338648727093284) (lf 96764002959392) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211591)) (node (node (lf 56628540153895) (lf 7084360466799689891884) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 7305577260705321746440) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941709) (lf 882806689014251576) (lf 1941709) (lf 1941709)) (lf 3539321)) (node (node (lf 7449485359) (lf 8412580088802280210486) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 7453151215494289850380) (lf 16040714443) (lf 16040714443)) (lf 8523800679) (lf 10470015004))) (node (node (node (lf 1302673) (lf 116561923440716) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 8043744303011894837332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 7969741118750436147220) (lf 122610245066907) (lf 122610245066907)) (lf 3309861)) (node (node (lf 15944730714125) (lf 819754091852234792) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953509409) (lf 1103473179177041956) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143526567) (lf 6789194542823244169252) (lf 131407143526567) (lf 131407143526567)) (lf 3244369)) (node (node (lf 26940786663433) (lf 918828890439909420) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 738665112659066888) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332299202606) (lf 972885277557784644) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 131948911853579)) (node (node (lf 16040583343) (lf 8855464076158700388406) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 7969687071156861091852) (lf 1744981) (lf 1744981)) (lf 13872496543862660726840) (lf 102266124582956)))) (node (node (node (node (lf 1220745) (lf 126455917625396) (lf 1220745) (lf 1220745)) (node (lf 1080961229026328720) (lf 1035930177333149754) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 7453340366678639755276) (lf 52232641372183) (lf 52232641372183)) (lf 925761)) (node (node (lf 11879456905) (lf 14362329174) (lf 11879456905) (lf 11879456905)) (node (lf 105565532897460) (lf 1080989263351119972) (lf 105565532897460) (lf 105565532897460)) (node (lf 12913288357382577569822) (lf 8191093041535610290198) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244337)) (node (node (lf 14966579355) (lf 1116998268757737512) (lf 14966579355) (lf 14966579355)) (node (lf 14295834821) (lf 1103489673193881656) (lf 14295834821) (lf 14295834821)) (node (lf 66527500754985) (lf 7010591501604692099110) (lf 66527500754985) (lf 66527500754985)) (lf 3293535)) (node (node (lf 12550774955) (lf 9150449850652492824628) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 855758701360300040) (lf 42336231399437) (lf 42336231399437)) (lf 16175186096) (lf 1117002666804314123))) (node (node (node (lf 1188972292932182022) (lf 105565599039546) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1387137825643986964) (lf 1026926276613275712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 7010456383720266088468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326221)) (node (node (lf 116560313417877) (lf 1026906483658653724) (lf 116560313417877) (lf 116560313417877)) (node (lf 104466155454618) (lf 1103475376589717516) (lf 104466155454618) (lf 104466155454618)) (node (lf 1802456) (lf 972862187813208090) (lf 1802456) (lf 1802456)) (lf 3506491)) (node (node (lf 55528357437477) (lf 1117012562409111592) (lf 55528357437477) (lf 55528357437477)) (node (lf 126457663258823) (lf 134706147213416) (lf 126457663258823) (lf 126457663258823)) (node (lf 15906463915) (lf 972868785957175334) (lf 15906463915) (lf 15906463915)) (lf 3285391)) (node (node (lf 97318390243469) (lf 1080962875072053300) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1071931485487693832) (lf 5436465227) (lf 5436465227)) (lf 1859763) (lf 98966515908636))) (node (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015777091763) (lf 1117002667207360584) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 7010501419716539875348) (lf 16711885013) (lf 16711885013)) (lf 3162395)) (node (node (lf 102815008792731) (lf 8043744272225569259548) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372703) (lf 134700107366420) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820260004) (lf 111057654333472) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342663)) (node (node (lf 88859811120685952419553286) (lf 810742499382820908) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729796874309) (lf 675614717875765256) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 101162049732664) (lf 16175177901) (lf 16175177901)) (lf 3383707)) (node (node (lf 4228243495) (lf 864791192469504054) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 666609717644263436) (lf 62127843418185) (lf 62127843418185)) (lf 7986798647) (lf 12885426216))) (node (node (node (lf 1695903) (lf 126457528238156) (lf 1695903) (lf 1695903)) (node (lf 1515577) (lf 1035944470984310868) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 7231952420594004721684) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260711)) (node (node (lf 120956816408724) (lf 1026919677798285352) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953567408) (lf 1103486373316771876) (lf 12953567408) (lf 12953567408)) (node (lf 131407143297191) (lf 828752498369429540) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)) (node (node (lf 57727112241161) (lf 9150566939844758159404) (lf 57727112241161) (lf 57727112241161)) (node (lf 972888033719779464) (lf 7231871349203642138632) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194287) (lf 972886377069412422) (lf 16175194287) (lf 16175194287)) (lf 1080958476085461003)) (node (node (lf 62125695672361) (lf 9150666024534118629430) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522515988) (lf 855760899175350284) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1121531563521802424) (lf 117659287601196)))) (node (node (node (node (lf 1351821) (lf 102266795671606) (lf 1351821) (lf 1351821)) (node (lf 1466419) (lf 918839885556187200) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 891789699013197836) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 3422724115) (lf 14630764634) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261812) (lf 1103458883646619656) (lf 136352328261812) (lf 136352328261812)) (node (lf 14967070927) (lf 909809595080851478) (lf 14967070927) (lf 14967070927)) (lf 3375413)) (node (node (lf 999903581552459926) (lf 1026930672914726952) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276964864197) (lf 134702925938750) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 62129454227497) (lf 828753596270444582) (lf 62129454227497) (lf 62129454227497)) (lf 3375461)) (node (node (lf 26941055131685) (lf 918833288486420532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920055308) (lf 7969876220142187741192) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 811091) (lf 1080980466318344203))) (node (node (node (lf 13422952585) (lf 125356808634426) (lf 13422952585) (lf 13422952585)) (node (lf 99517816152213) (lf 1116998269160849472) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 7969687075554907602964) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 10256777044239291965446) (lf 8412526031313100505116) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823350956091) (lf 1103492968776024076) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876195) (lf 6789149501329412243482) (lf 1876195) (lf 1876195)) (lf 3309887)) (node (node (lf 10773348923201055662114) (lf 125352782102568) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1646665) (lf 6124949611188743929864) (lf 1646665) (lf 1646665)) (node (lf 15235375275) (lf 7010591507102250238000) (lf 15235375275) (lf 15235375275)) (lf 3359091)) (node (node (lf 1062946280693907620) (lf 7896044233139708969014) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 6051198665889813790732) (lf 5302214727) (lf 5302214727)) (lf 2007269) (lf 112160655638556))) (node (node (node (lf 385041) (lf 116561655005256) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 9150566957436944203852) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 7969732111551181389844) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 102265185861787) (lf 1116978477951549468) (lf 102265185861787) (lf 102265185861787)) (node (lf 864796144299327662) (lf 134700241584150) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029942616135) (lf 6494001601647080685604) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 15436529831) (lf 837764097147093036) (lf 15436529831) (lf 15436529831)) (node (lf 57729259970569) (lf 747672307484590088) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 882809987549134910) (lf 1957999) (lf 1957999)) (lf 14227767307)) (node (node (lf 11879702695) (lf 918834387998048310) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226405969936) (lf 6125012663782550487052) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16712130743) (lf 14362001448))) (node (node (node (lf 1140957193) (lf 117661971955796) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 8412697199984778100822) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 7453367392674450538516) (lf 14832853149) (lf 14832853149)) (lf 3457321)) (node (node (lf 2214846491) (lf 837769590141796392) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1103503965503078436) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 882795693897973796) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490133)) (node (node (lf 57728185999397) (lf 1026915281496997932) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 747672311913824264) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 999907975907491910) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116991671687872523)) (node (node (lf 91880723694654925561987088) (lf 7822284280641524072506) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 972854491231813644) (lf 119311307530437) (lf 119311307530437)) (lf 2007261) (lf 131952938975276))))) (node (node (node (node (node (lf 286731) (lf 105565196386356) (lf 286731) (lf 286731)) (node (lf 132504104607919) (lf 864793391492759610) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 738667311682322444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523604031)) (node (node (lf 3288473609) (lf 136353669906516) (lf 3288473609) (lf 3288473609)) (node (lf 66524279119913) (lf 1026940570264436826) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832803997) (lf 891794097059708948) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 4228112411) (lf 864793387331960872) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 134701315325990) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 90166933454884) (lf 66527500755045) (lf 66527500755045)) (lf 3391835)) (node (node (lf 57728185999369) (lf 7527091336166825705524) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893214411) (lf 7010591485112017682440) (lf 13893214411) (lf 13893214411)) (node (lf 7584161873) (lf 122052770775120) (lf 7584161873) (lf 7584161873)) (lf 102263037575179))) (node (node (node (lf 882795696851353736) (lf 117659958689846) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 12282405043) (lf 8412697187890150195264) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 6051207677487115059220) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 1243039678521843730) (lf 136354877866086) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1414162721943142426) (lf 1103489669972656136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099679) (lf 738675003700281370) (lf 122610245099679) (lf 122610245099679)) (lf 3522869)) (node (node (lf 1297071879269613584) (lf 1026932871938015272) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 98531217821732469624815622) (lf 1103500669249847366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 855775195645329446) (lf 66528037642281) (lf 66528037642281)) (lf 3539301)) (node (node (lf 1351106279510458404) (lf 8486484157588052852788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886822541) (lf 891787499989942280) (lf 130305886822541) (lf 130305886822541)) (lf 2007267) (lf 1117018059967332363))) (node (node (node (lf 1155085) (lf 109964048269376) (lf 1155085) (lf 1155085)) (node (lf 1098979476296204436) (lf 954873080621727816) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1549304248486510664) (lf 882786895388737556) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3326229)) (node (node (lf 14362787991) (lf 837755301054070812) (lf 14362787991) (lf 14362787991)) (node (lf 96114251527134608856891438) (lf 1103475377126588436) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1603338648727339044) (lf 747687700647411744) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3227973)) (node (node (lf 125356406571173) (lf 131949851967528) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933703852103) (lf 6051198663690790535176) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857051963562) (lf 7969849224932702535736) (lf 130857051963562) (lf 130857051963562)) (lf 3449251)) (node (node (lf 3288719403) (lf 7822284278442500816950) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 126454307012636))) (node (node (node (lf 647199) (lf 131954818023496) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 9150666036628746534988) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 7231871355800711905300) (lf 122610379350171) (lf 122610379350171)) (lf 3277089)) (node (node (lf 1286173) (lf 1080958476085461032) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 134702522892320) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 747687705076613156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539277)) (node (node (lf 22542605918217) (lf 9150485875051465343020) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 7231862342004387381256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826438291503) (lf 891820483728162884) (lf 69826438291503) (lf 69826438291503)) (lf 1116978477548142603)) (node (node (lf 16040452267) (lf 9150548930943806783542) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 7305604284502109274124) (lf 14698586323) (lf 14698586323)) (lf 2039929) (lf 16643981352)))) (node (node (node (node (lf 548899) (lf 117659824472116) (lf 548899) (lf 548899)) (node (lf 132504104607889) (lf 954865384040333370) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 792710505600253964) (lf 52232775721031) (lf 52232775721031)) (lf 1040449)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (node (lf 136901614297269) (lf 9150621013826612281444) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418591) (lf 1071938082557460500) (lf 69825364418591) (lf 69825364418591)) (lf 3522861)) (node (node (lf 6375858207) (lf 1026926274868150312) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565911115726917) (lf 1103500667773452336) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 62129454243913) (lf 6789194543922755797030) (lf 62129454243913) (lf 62129454243913)) (lf 3162463)) (node (node (lf 1400875) (lf 837768495193604148) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 828737105206640648) (lf 1679437) (lf 1679437)) (lf 16175186156) (lf 963880277192015879))) (node (node (node (lf 581639) (lf 131953610063926) (lf 581639) (lf 581639)) (node (lf 1387139475112869924) (lf 981890280339488832) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 118211661586583) (lf 6051225691885624573972) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 14295474325) (lf 16644030584) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 1103466580496564236) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899970264) (lf 882790193923620890) (lf 14899970264) (lf 14899970264)) (lf 3277113)) (node (node (lf 1351717) (lf 116556688949288) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 134706147213392) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487591464) (lf 7969885243834116915238) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3228009)) (node (node (lf 97318390292645) (lf 1026919679543509044) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464460) (lf 74773770665992) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023635) (lf 136347898544139))) (node (node (node (lf 9887797121270329483274) (lf 119859653066816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 65424633159703) (lf 9150620998433449492552) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885015) (lf 6125057704176870785044) (lf 16711885015) (lf 16711885015)) (lf 3277079)) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405487) (lf 1103492969312894996) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307497681093) (lf 107757508788256) (lf 130307497681093) (lf 130307497681093)) (lf 3227975)) (node (node (lf 56628540203047) (lf 8043591158634331406380) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 666607517010395144) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941677) (lf 891813886658396216) (lf 1941677) (lf 1941677)) (lf 3187075)) (node (node (lf 3154468903) (lf 8486367065097252634678) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 666609716033650700) (lf 14966972615) (lf 14966972615)) (lf 8523800663) (lf 11543085096))) (node (node (node (lf 1433745) (lf 117661435084876) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 9150566961834990714964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 747678908983590932) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 18143888187405) (lf 864790088797028392) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1103475378200330276) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 7969786163542802956324) (lf 127008828350631) (lf 127008828350631)) (lf 3260753)) (node (node (lf 57727649128487) (lf 8412670155297269645356) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 8781388844198808289288) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538181550126) (lf 107759119499332) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 136347495235595)) (node (node (lf 1450033) (lf 1026920779055136822) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 738667307118886924) (lf 46734814781461) (lf 46734814781461)) (lf 136905775325369) (lf 105564659515436)))) (node (node (node (node (lf 1351817) (lf 131953475846196) (lf 1351817) (lf 1351817)) (node (lf 8855301943827497320592) (lf 1116994970625966138) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 882782498147827724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162371)) (node (node (lf 96766755176584) (lf 125358956118106) (lf 96766755176584) (lf 96766755176584)) (node (lf 1116998273120780468) (lf 9150666050922397696102) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12913288357382309134366) (lf 6789149499130388987926) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3260721)) (node (node (lf 12819095703) (lf 105561572507688) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 1103490772705525816) (lf 15369576645) (lf 15369576645)) (node (lf 57731273269289) (lf 7231952430489609371686) (lf 57731273269289) (lf 57731273269289)) (lf 3318163)) (node (node (lf 12550791339) (lf 864790092957876276) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 855758702970912776) (lf 44535388872717) (lf 44535388872717)) (lf 16175169712) (lf 1026932871938015243))) (node (node (node (lf 1188989885118226438) (lf 109963645616186) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1387139475112755220) (lf 1035933475868033088) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061571222) (lf 7231817312605183361044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 1103478675124649996) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 999883785980084250) (lf 1859683) (lf 1859683)) (lf 3162431)) (node (node (lf 55528894308389) (lf 1035953265466703912) (lf 55528894308389) (lf 55528894308389)) (node (lf 126458200129735) (lf 5460866824533992112136) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040878283) (lf 1071947978162110502) (lf 16040878283) (lf 16040878283)) (lf 3309935)) (node (node (lf 130304007577765) (lf 1116991672091082804) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 100066027552796))) (node (node (node (lf 112711552868493) (lf 136352327729216) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 9150539935839179931724) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 7231862348601457147924) (lf 16711885001) (lf 16711885001)) (lf 3195163)) (node (node (lf 120407194837147) (lf 9150566931048665137180) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309487) (lf 1103512760522489876) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099004218327990436) (lf 6979977248) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408201)) (node (node (lf 88859811120685952352403462) (lf 8412535047308448284716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 693629111553441800) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 972878681561825336) (lf 15906676941) (lf 15906676941)) (lf 10469212171)) (node (node (lf 7449468967) (lf 900819989488533558) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 8781316788803793485836) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7986667575) (lf 13422362664))) (node (node (node (lf 1695919) (lf 131955086458956) (lf 1695919) (lf 1695919)) (node (lf 35737953558581) (lf 9150666041026793046100) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810651) (lf 7305739396888977145876) (lf 1810651) (lf 1810651)) (lf 3309863)) (node (node (lf 120956816408716) (lf 1080962874132037672) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115624272048) (lf 1103489671851704356) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805189808295) (lf 7453340379872779288612) (lf 135805189808295) (lf 135805189808295)) (lf 3391829)) (node (node (lf 26940786647049) (lf 981879285223211052) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514207752328) (lf 7305658325498614562824) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192058063) (lf 999907975236288582) (lf 132507192058063) (lf 132507192058063)) (lf 1116987273641295883)) (node (node (lf 62126769446957) (lf 1080963974583681078) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 882782497342226444) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1121531563521802424) (lf 119858310889516)))) (node (node (node (node (lf 1613965) (lf 105565330604086) (lf 1613965) (lf 1613965)) (node (lf 3691421747) (lf 8855392024062220468288) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 8781559983183671934988) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1103472077786349576) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 82470352060438) (lf 14967070879) (lf 14967070879)) (lf 3391797)) (node (node (lf 10625612834976808796176) (lf 1035937872303685672) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 134703328395332) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 7969822193439333613606) (lf 66527500738633) (lf 66527500738633)) (lf 3391845)) (node (node (lf 26941055131661) (lf 8412670159695316156468) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 882780300735184904) (lf 121509793849541) (lf 121509793849541)) (lf 811059) (lf 1117009263874179083))) (node (node (node (lf 106507) (lf 126456320278586) (lf 106507) (lf 106507)) (node (lf 101716973625493) (lf 8412634141893413404744) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 738671705165398036) (lf 48934106603593) (lf 48934106603593)) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 6863008536317934354460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 134699570298892) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892579) (lf 792718203792261146) (lf 1892579) (lf 1892579)) (lf 3326271)) (node (node (lf 12148121765) (lf 1080990361923141672) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 630578719991365640) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723248842) (lf 828759095439196208) (lf 130857723248842) (lf 130857723248842)) (lf 3506547)) (node (node (lf 1062946280693907596) (lf 8412553067204515938358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (lf 2007253) (lf 116558702215196))) (node (node (node (lf 253963) (lf 117661166649416) (lf 253963) (lf 253963)) (node (lf 101717107859607) (lf 8855464088253328293964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 8191093040436098662420) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522845)) (node (node (lf 119857371906203) (lf 819749693805658152) (lf 119857371906203) (lf 119857371906203)) (node (lf 864796144299327646) (lf 1103472078994309146) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029942616103) (lf 6789149506826970382372) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 126456052433063) (lf 8043645201829859950636) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333810761) (lf 74773770272776) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574823) (lf 891817185193279550) (lf 69826572574823) (lf 69826572574823)) (lf 14630469643)) (node (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 6272586616372495335436) (lf 1728595) (lf 1728595)) (lf 16577781975) (lf 14630469672))) (node (node (node (lf 2214731789) (lf 119860995244116) (lf 2214731789) (lf 2214731789)) (node (lf 66524816023607) (lf 8855419057754612645974) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810645) (lf 882786896194338836) (lf 1810645) (lf 1810645)) (lf 3522857)) (node (node (lf 2214846487) (lf 864791188308672552) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 134701181108260) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 8191246171619522560036) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539285)) (node (node (lf 57727112224777) (lf 9150666019036560490540) (lf 57727112224777) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 8781397851398063046664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 1071965570348154950) (lf 1974385) (lf 1974385)) (lf 98964502642699)) (node (node (lf 91882494582086001678942224) (lf 7896071256936496496698) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530389) (lf 76972793528332) (lf 119311307530389) (lf 119311307530389)) (lf 1941725) (lf 136350985551916))))) (node (node (node (node (node (lf 548875) (lf 109963242962996) (lf 548875) (lf 548875)) (node (lf 106114751766673) (lf 900822188511789114) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 6789149493632830849036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826438225983)) (node (node (lf 5435957257) (lf 14228111444) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023593) (lf 9150666044325327929434) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832738461) (lf 909808493958610964) (lf 14832738461) (lf 14832738461)) (lf 3440941)) (node (node (lf 6375596059) (lf 102263037575208) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 1103478677137915946) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 972867686445547556) (lf 57731273498697) (lf 57731273498697)) (lf 3440987)) (node (node (lf 89464347826477860678582308) (lf 8412535051706494795828) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14698520779) (lf 7231952413996934955016) (lf 14698520779) (lf 14698520779)) (node (lf 62129454063665) (lf 130849266532432) (lf 62129454063665) (lf 62129454063665)) (lf 918839882200645643))) (node (node (node (lf 73735) (lf 119858981978166) (lf 73735) (lf 73735)) (node (lf 12550840499) (lf 8486484164185122619456) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 7305586274501646270484) (lf 135804250415255) (lf 135804250415255)) (lf 3293449)) (node (node (lf 1243039680132456466) (lf 15436071014) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 11584834533905444192282) (lf 134699301863432) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1004422578034032798) (lf 747682203089240090) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359031)) (node (node (lf 2617548835) (lf 1117004865827602472) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 134703462809670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129453998121) (lf 7305793449980110340134) (lf 62129453998121) (lf 62129453998121)) (lf 3359079)) (node (node (lf 11068262641749675245580) (lf 9150566944242804670516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062970472097464516) (lf 909801898499457032) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007251) (lf 125352782102539))) (node (node (node (lf 42334217805837) (lf 112163071557696) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 8486529204579442917448) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 891794094777696276) (lf 14564384981) (lf 14564384981)) (lf 3162391)) (node (node (lf 117659959279767) (lf 8486367050803601473564) (lf 117659959279767) (lf 117659959279767)) (node (lf 96114251527134608588390430) (lf 1103483073708097556) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134550210374361710628) (lf 828753594659684384) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342661)) (node (node (lf 1368103) (lf 136347898544168) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 6124985639985762959368) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974509) (lf 7305793459875714990136) (lf 1974509) (lf 1974509)) (lf 3473785)) (node (node (lf 3288719399) (lf 7896071254737473241142) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 7231790286609372577804) (lf 13893198023) (lf 13893198023)) (lf 8121147479) (lf 131951865233436))) (node (node (node (lf 647215) (lf 136352864600136) (lf 647215) (lf 647215)) (node (lf 7010591510958326464662) (lf 1080976069211586636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 7305658332095684329492) (lf 121510733373595) (lf 121510733373595)) (lf 3326241)) (node (node (lf 18143888236565) (lf 1116987273641295912) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356228129) (lf 134703328296992) (lf 35738356228129) (lf 35738356228129)) (node (lf 108203214755541699262988326) (lf 8781397866791225835556) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178833)) (node (node (lf 57727112241189) (lf 8412634126500250615852) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 7969732104954111623176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13503521126143398363182) (lf 7969885260326791331908) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 100059182333963)) (node (node (lf 12819226791) (lf 963870384271835190) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 7453178237092054122508) (lf 14698602707) (lf 14698602707)) (lf 8121032761) (lf 1032232)))) (node (node (node (node (lf 9518817198302440800262) (lf 119858847760436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 864788446912544912) (lf 963872583295090746) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 792710507210866700) (lf 52232775720983) (lf 52232775720983)) (lf 991345)) (node (node (lf 9731940489) (lf 131955757547606) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 1035953267077333092) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382577635406) (lf 693636812966674454) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3178801)) (node (node (lf 10671579287) (lf 1035933474257109032) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 134701986414640) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243881) (lf 7969786164642314584102) (lf 62129454243881) (lf 62129454243881)) (lf 3244383)) (node (node (lf 10994466657705893576714) (lf 8412580087702768582708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 7231979435594699227144) (lf 44535388921925) (lf 44535388921925)) (lf 132507124990128) (lf 1026930672914726923))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (node (lf 1387139475112869908) (lf 8486529200181396406336) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804653068487) (lf 6125012668180596998164) (lf 135804653068487) (lf 135804653068487)) (lf 3244301)) (node (node (lf 117110136348821) (lf 774704900767809564) (lf 117110136348821) (lf 117110136348821)) (node (lf 102816351084699) (lf 134699569905676) (lf 102816351084699) (lf 102816351084699)) (node (lf 1818844) (lf 891797393312579610) (lf 1818844) (lf 1818844)) (lf 3359035)) (node (node (lf 55528894275619) (lf 1026938369496236072) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 134704670769240) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960171) (lf 972868784883367974) (lf 16040960171) (lf 16040960171)) (lf 3309929)) (node (node (lf 97318390292621) (lf 1035926878798266420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097415308) (lf 972852293282758664) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023603) (lf 10469310492))) (node (node (node (lf 10537279629) (lf 125357211287616) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407855654) (lf 9150666034429723279432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043081) (lf 6493992585651732906004) (lf 136903762043081) (lf 136903762043081)) (lf 3293463)) (node (node (lf 85232590831888008332066826) (lf 900805695837372444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 134700107169812) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307497681061) (lf 972885277557686304) (lf 130307497681061) (lf 130307497681061)) (lf 3260743)) (node (node (lf 88858040197222780681601030) (lf 8855247897879028072492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 666607518621007880) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 891813888269008952) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 4228243499) (lf 8855301946572114755638) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 7969660049559096819724) (lf 16040714439) (lf 16040714439)) (lf 8523800631) (lf 12080021544))) (node (node (node (lf 1695889) (lf 119860458373196) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 9150611997831264501844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 792714905257377812) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 1279038238836817932) (lf 918833285130780712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 1103478676735262756) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941383) (lf 792723701350400036) (lf 135805726941383) (lf 135805726941383)) (lf 3293521)) (node (node (lf 31338833174537) (lf 954857687458938924) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 6494001586253917896712) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 972885278631592004) (lf 16175194343) (lf 16175194343)) (lf 8456044555)) (node (node (lf 62126769446959) (lf 9150620988537844842550) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 747674506507845644) (lf 48933972254741) (lf 48933972254741)) (lf 136905708437720) (lf 109962706092076)))) (node (node (node (node (lf 1613961) (lf 136351522422836) (lf 1613961) (lf 1613961)) (node (lf 1080969475564880016) (lf 9150485886046581620800) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511405016791359471638) (lf 7969876222341210996748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3187075)) (node (node (lf 1543675923) (lf 131956025983066) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475188) (lf 1080990362862747750) (lf 136351858475188) (lf 136351858475188)) (node (lf 105785658223678075989245982) (lf 747680008495218710) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873)) (node (node (lf 14966579351) (lf 918844280247222312) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 134702523088952) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642341) (lf 7305739406784581795878) (lf 66528037642341) (lf 66528037642341)) (lf 3342687)) (node (node (lf 102266259734699) (lf 8486421107193269551156) (lf 102266259734699) (lf 102266259734699)) (node (lf 1495239061920104460) (lf 7305793433487435923464) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974947) (lf 1080976068271767563))) (node (node (node (lf 9740205152083120300038) (lf 116560715481146) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101716973740197) (lf 9150666030031676768320) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 7305604288900155785236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 10256632915856606773254) (lf 8412490002516081475612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1103483073171226636) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 6272631660065350516762) (lf 6913040483) (lf 6913040483)) (lf 3244351)) (node (node (lf 55528894341157) (lf 1080989262411497512) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865450695) (lf 5682227753418909384712) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040878251) (lf 7010591503803715354666) (lf 16040878251) (lf 16040878251)) (lf 3342703)) (node (node (lf 130304007577741) (lf 7379535399074901999670) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (lf 1108019663920054450) (lf 105563585773596))) (node (node (node (lf 112711552966797) (lf 12885934144) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 954875279644983372) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117012018962530504) (lf 7305649324896429572116) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244315)) (node (node (lf 120409073885339) (lf 1026906485403975708) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 1103472078725873686) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099008066820014244) (lf 118754235842592) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457353)) (node (node (lf 12215238823) (lf 8855256905078282829868) (lf 12215238823) (lf 12215238823)) (node (lf 57730333745221) (lf 693629116385280008) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 7305793463174249873470) (lf 15906676909) (lf 15906676909)) (lf 12885426183)) (node (node (lf 7449600047) (lf 8855355989767643299894) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 675616916899020812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130791) (lf 13690830888))) (node (node (node (lf 113261375897744) (lf 136353133035596) (lf 113261375897744) (lf 113261375897744)) (node (lf 31339772813353) (lf 1080980467258097748) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853205) (lf 828743700665794580) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 120956816359564) (lf 1116991671687872552) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953518256) (lf 1103492970386636836) (lf 12953518256) (lf 12953518256)) (node (lf 1108016365720846534) (lf 855774096133701668) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424597)) (node (node (lf 57727649128485) (lf 8855464070661142249516) (lf 57727649128485) (lf 57727649128485)) (node (lf 118760746303624) (lf 7969741112153366380552) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911055) (lf 108858631127110) (lf 16040911055) (lf 16040911055)) (lf 94566456066059)) (node (node (lf 62126769446953) (lf 1116992771602710582) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 891789696731185164) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905573990584) (lf 125355869110316)))) (node (node (node (node (lf 1351829) (lf 109963377180726) (lf 1351829) (lf 1351829)) (node (lf 3959857203) (lf 9150539929242110165056) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 76972793921548) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1103473177297993736) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038159) (lf 972859989864153110) (lf 14967038159) (lf 14967038159)) (lf 3424565)) (node (node (lf 1297054836638056464) (lf 1080973869248479272) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630687899719) (lf 1103500669115629636) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738601) (lf 8191183122324250886182) (lf 66527500738601) (lf 66527500738601)) (lf 3424613)) (node (node (lf 24741897609229) (lf 954862085505450036) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 891787498379329544) (lf 112713566560397) (lf 112713566560397)) (lf 679987) (lf 1080983764853276683))) (node (node (node (lf 221195) (lf 131953878499386) (lf 221195) (lf 221195)) (node (lf 1098979476296319140) (lf 9150503904843137646664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882133) (lf 747678904554356756) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 118209782210711) (lf 7084369465202851627036) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956087) (lf 1103503963892465676) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 7969876230037792391194) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 125906229502117) (lf 1117019159478976552) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 630578721601978376) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857723248810) (lf 7969876242132420296752) (lf 130857723248810) (lf 130857723248810)) (lf 3539315)) (node (node (lf 1062944631225090188) (lf 8486340043499488362550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 6272559594774731063308) (lf 7449731147) (lf 7449731147)) (lf 2007221) (lf 117658213859356))) (node (node (node (lf 385035) (lf 119860189937736) (lf 385035) (lf 385035)) (node (lf 105015642841255) (lf 9150611993433217990732) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 738671709728833556) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178785)) (node (node (lf 981886983952629915) (lf 864785690750451752) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144299262110) (lf 1103483074110750746) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 7305658340891777351716) (lf 57731273252903) (lf 57731273252903)) (lf 3440973)) (node (node (lf 126456052433063) (lf 8412580083304722071596) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933703852041) (lf 6125057697579801018376) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897103) (lf 891817186803892286) (lf 62129856897103) (lf 62129856897103)) (lf 15301640203)) (node (node (lf 16040468655) (lf 954863185017077814) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 6789095450437302304780) (lf 5839167571) (lf 5839167571)) (lf 16577781943) (lf 15301640232))) (node (node (node (lf 3288473613) (lf 125358553464916) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136297) (lf 1026938371241181270) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810637) (lf 7969876226739257507860) (lf 1810637) (lf 1810637)) (lf 3195179)) (node (node (lf 4228128799) (lf 918834384642424872) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1103478676869480486) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 891802893152731172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359063)) (node (node (lf 31339370061833) (lf 1080958477025542188) (lf 31339370061833) (lf 31339370061833)) (node (lf 12175202411205714526218) (lf 6789194527430081380360) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856913489) (lf 999910174259544138) (lf 62129856913489) (lf 62129856913489)) (lf 1116992771199516683)) (node (node (lf 91882494649641645491159056) (lf 8412580091001303466042) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 6125057699778824273932) (lf 119311307415701) (lf 119311307415701)) (lf 16376496348) (lf 11543756844))))))
set_option maxRecDepth 524288 in
private def p24308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f472e473381fa3932396c3b51cc91c7e1af8dba8bef16e42fb4033804e00ca01ac027006900e60138038829f00ac0a7404d807a01320c7c041031d033e01f80ce81a300fc0684325805a0c92191c02d0645012601e804886ff010c1bf4321805a0c82194c02d06510c9e016832682ab00ac0aa4151805605420a9c02b02a502f601480bc817300a405c40bb805202ea05bc029016d0df6021837c809700f40254191808206421c0c0430701113e2dc844e8e331d1438f46858ea21a1236cc7410e59190e3a086428c6b1d3431a400f8e9a003a360c74d0db11a9636086a48d1b1b04346467d8d8219f232ec6c10cb91c2638c87088df71c6437d46e38e321b8a32dc7190cb51ca639c87288dc31ce437046d78e721b5a390c7390e411c9e3a987268d7f1afc39b47178d7e1c5a380c6bf0e011bc635f86f08d8f1afc36347158e2a1cd2397c7150e5d19ae38a866a8e231ccc38846ad8e661ab2332c7330cc91b0e3a786c28cd31d3c33445a18e7e168230ac73d0b41003e30a800e853f020c0138e42820b0a7c08281cf05853a0601380fb010a05ac0738e429ce700ac7394e01813a00a470045f58b7217d2269c5bb09a5090e2df8242880716f420144d18b76134226bc5bb09ad13562dd84d4881316f420444058b7a1012200c5bd0801101e2de8406848316fc12042458b7e091211fc5bf047d17ce2dc85f29cff175c6e54db58b7e36d2311c6230e82198c08f4e439c8600ca72ac35f1ca939f62a585fe9ca31a84344c7390d11377e2a385948bdf15542ff444f889e17642f746bb8e2a1aea338c1d30056041472886711bbd39ee12486749c3b074c082829f1bbe0b24338c6710e821ada6f8c62b0ca71d3432948bd8112010c6f888bc9187025c05b463b8c26048a034c63b00d122f61d98e1c8cdb19b4026464b917a0afc4614639804e01a401386390e82192c72d80b69cf3160c1eb4e7785d2047273ac6c90c3d39ce0e68dde8db71d3c36d4e7183b201da737c20b00ed125e30384969c1701a470580b89cdb076c03b4e6b86aa0f5272ace55007139a612586749ccf01bc10b4e638766009c17e8e629ccb009c731c3490645398637383d68c7f18fc0344e5f8c0e0b2272ec0270171396e12381569cb3388c3754617804e185a31ac63500d1395e1b083d89bc337840a848fb857623ea323c6470e9a197c0914e558c461d0433181229ca7009c0b280329ca30a7c1614e4f9c461a4a726c08302d6071c33a4e4b8e66199408f4e49804e0d6c01a4ded85d207fa33ac0271c921c5433a814f001237b2724c0270c4e00ca35cc7330d7137e60348df90245195e70686568d031c543404e47822e391621080c28d8b1d0436246d38d7e1b4a467c609119d19b633680688c6f18dc0344da380d20f646d186349c87389408e4e418c122a4a71fc02700f6012401a8e3d9c4618ba358c7510d6138ee37886bf0c6538e604881b3041d19ee39c867a8c37186c37d4e3783b6055a71ac29705e11c163a887048c7b18f403446f58ea21bd2719c21f045d38c610f82a09c5f087c1164e2d82220b8a715c3d1095d378e08a8de29c5318444b14e278e8219c2712c6631c471d043114e2185ca048a70fc02900d2382c05e4e1d811a01a2357c7530d5d1a4603982e28cff19fc34881fc8c5b1d3c3164e1b9bba07f270cc4c50e77168439d871a9c2f1d3c33f4e138056384a336c6350e9a18aa01bc0370cd9385631c80688c2f01a431a80378c2e187c01b46cd8e821b32709c12b02a1384602481fb0c5a1a463a786909c1f382c03446978d2e01a2706c7410c95382e32587410c711a5e31d8db7016d186630c86969c131d343234e078052020c6edc03300d2376c30f4e0583ce09640ab4e03823212ba6f4cde90cd9380608180b69bff1d343364def9bde191a32ac74f0ca91b263a686c89bfb1b9c1ea4dfb823a01a46fccddb0cbd37de17181dd05ed37d6035820e9be701a46f8c6351bdf185c32f811e8c9b193439986729bdb02dc0198deb8c8e37a63a6861e9bcf1984320c74f0c811cee3a9873a9bcb186433a4de384b603026f0c67500d2186431e4ddf8256053a6eec0690d1e376e3a686349bb3079c0ab4dd183ce05624c0c9810c1625f216ec09304250b6e16e807105b51aae03982de8c3b187435547499ba21aba30dc61b0e91375e3a1869d8ea21a726eac5bf044a09026e9c5db0b720a3c2f946a78ea61a9a6e8c7530d351c0e1f083f28def1d1437b46598e061d4c32c45f18b7217c26e7c7090e321aca6e6c7530e05372e2dc85ee882b105437986ff8ea61bfa34fc7450d3d37261798dc7841a081403b4dc58b4a36626e1c1e3032d370621e8dbf87be0fc260bcc17034234fa1a5c34b17520d1c5d0434b9b762eb41a58b9e9b7b19b43a6868e8d6b1d3435a4dbb86ba0d145d24db98d9e36de399864c9b6b089c11f4db3878e0cc26d8c5ef0bae176419c4daf8b1a16540ef8dad87a201da6d5c47f075910d62d585b1086917d62eb85f48e1b1d343864da988fe0eba2fbc4550bed369e2dc85f69b4b1b246d1c74d0dcd36860ef857a9b3f0f1c1c54d9d8b6a169c0a1823e9b3715642d38d99890e17fa6cbc7430e3b1d4438e4d958ab2364e23f85fe9b2313cc0af4d8f8b6216b427e84f71b1b07a40ab415f83c2057a6c5c14b04f6061a6c4c31f06c9) (q (ReplayFast.packedGroup 6 0x10da657cfb516f52fde2df8d9889ff074c73444fb89fe16ac27d4be597ca32bc0758bf697cb03b40738be49ebf382405b4b55870e14f25a1c2fd06f92ce60818f5e966f2cdc5a18b3501d22d0259bcb37167203ac5aa4b3781da039c59b4fc5826e132a7e1c00d1dcd3f062a784d09f7f12dc2614fbd84120bda7ddc5db051e17c27dcc349068e2ec276cc2f91db12e060b0816517013ede7858f228e77087409a84b71e46174c39d40bd82aa193405e4fb582c22e0a66ac47b01ae03ca666cccd06b633525b0c16d16c13ece0b5816519d53ec63128349006914ee29c853b09ed00de01b81509f47043c21280c29be3020408380eb08b63a146f88fa29f5f11ec07b4fad824e07540a84fab9c7e1baa7d4c3cf06653e9e2bb84bd09ed3e961cf838a9bf703fc1738dfa9f47026407580ce88d711ac0714e5f821a075c72f4fa18052042c31e4f9f88da367a32bc103013a039c32b45358a6a16da7cec0e301e93e6e061827098b720443e18c57814221fa612cc5718b610446124f998bc216da7cbc30507f21be437e87210d4a13242ce82309f2b12042574f9381ea00640794f91897213427c7c6e30e453e36269802309a13c2e78587249d833b0401c4f8b8266132a14fc0fb053d3e262eb85f09f0f11346194f85860e185630a86fb07e13e0e37d86149883153c2ff4c31988230c40748bc29f0311442004f7f898a3df639086a0845f08741174f7b88fa111c7824f79987a03a45dd4f7785c60bca7bac51b09893dce2ec8dca9ee308bc7b5c6a50df932ae2fe80f498871c842614bf382663c8a5f0cbe11ed6310c0758bf28d631ac43544be197c232aa7b7c5bf0bfd3db601a8e3d009930ce2ec85f297d303b40738be897c330cc0768be09ed7039c0748bc497f703ac5fd4f6983c205627b3ce491ecb37ac05b492383b6056248cc92912460c0c48c4f638082071431e4f6189c20c9a7afc09d1c153d7602183bd0c693d6e0e9810d1c2904e60b2812702713d6613080c09eaf044415680da9eab0f3c19b4f5383b206b40cb416982d22e0c0b78d1082d306040b4817f16f52a5e304860f152d3d46307860914a13d3e51c8f4f0c16183451b4f4f9532184c51d4a398c1e18243088a389e9b0e441c78bc69daf3b5c1904f4b8a8a152c1c54f498bb211346e54e75876a0d2473a83269e8f0e440254f4588b60df27a1ce3d00913d060f180769e7f152c29f4f3d85560b6a79dc097013a2eda705c0291c153ce62ef85b69e6f081c2ac805503793cd61e184db06453cce03a81589e63160c0ff4f2f821e0322796c41f1e570f3419b4f29878e0cca707c0fd1c1e02ea793c111055a078c16c4219855a370a108c21900da08424d4c2cb04520ac2479c9a911e623dc28d89aa91e7149428b88f2935326c447a851f13513c960ee82e29e4712dc2624f218e4e1c6a78fc71d0989386625b8e189e3b11f42ff4f1b88fa100278cc5db0be13c5e0f182e09e2b151c2ff4f138b7239f2788c54d0bfd3c3e2ac831a9e1b372c2d584d29e171a941164f098dea1c74261859b07e13c1e2f0826a9e0b0f8c2014f038e9238ca780c4bb0a791c1e23c838708e11bde01f804308c20f8438386f707e53bfe0f182de9cdf080c7374efd815e090a077c0a101dd3bee10482f29df3064c29f4ef783260ac277ac2090b213bce10f82a49de3154c2ff446187c21182716c1e3055a38b2777c02b0da21b346f28e15000a0542776c043077e18d2239c47908e53bae1b483309dd318b43654c0d810e01ec0428c0c9dcf0c8c73ace7500713b96014807d1dc21cdc771ce090c553b8607680489dbf02140c1835b00713b7625e853c9db7120407b4ed986860c8c76bce7500693b5623a80dc8947128c1f384709da7043c06d4ed188d6037272ec06f097a3972767c57f09b6159a766c22701b53b2e084824b016d3b261f38475093211c2763c081072a0132746c35d0bd214b2277c5491d19063e0cd8129031d13a627484ef0b6d3b1622c84a69d8712142ff4ec19bd2054275fc1271ca637a40a74ebd844a08fa75dc3cd06713ae61db86349d6f0d541ca80351d6b38f40254eb38c523ac637883d89d5f045c0604ead8a96150a755c6231ca53aa617682d89d4f12ec2684e4d839a04ac020802b1c2a18f471386811c993a9625b84c89d470b3c03b4ea1823236b274fc57b097a150a74ec2f906413a6e2b880769d33188c0194e97823e012c3168660853f03a414f4e9584923802749c151001a0c8a748c3d11cb93a3e0e384dd0b02159a6d6c1eb1b593a3625d85429d1719340a94e8981d2047a743c3cd06610a261448e729d0b0e540254e8380da01ac16f4e6b8b7217fa730c6351cc139961f780a49cbb07ac2bd46578172195c0674e5581ce047a726c14f0322091c14e82d89c97136419c4e43890617fa71fce230071387626f86ad85f20c8a144c6730d5a0a22708c1eb0cff0f3c03b418f838a19fc0c74e0783d60b826f6c0491c9618c20dcc1b90bfd378608386349b7700cc6d8cdeb1c011a6e353869a8ea7071c0b0807f03421d4a137c0c30bc209a2133c2670b5e09ba461c0271ca91d4e01e8e108cdb00f433647518056378201bc02d006d1d3e07e8e068e9b00ac70e4745810e39aa3a0c3b707b11cfe0e48dec892f0f1424b473d807a38fa39cc5b91b611cde07e88c28e6b) (ReplayFast.packedGroup 6 0x21a43048866a03f413c828901ea0b7170c2e485c513e141660ec90578122084a4cac995050e23e282ac81d04ee1f4a829c07500de084a828c28304ea20ba80fd01f13a1413e13c8283103941360528de7023d412e2a78e6a9f370b2c1148f9aa09304c4116504789fa13e4822c3cf06613c2e2cc8f0aa08717f42c6504184f20a14480503f9436011c4b1503d826224a277ac5531de940ee2ad81ed0b2140e609b813511bd40de2d785f0a06b09dc1164f09860e3c22107c06f00ea083a819c5a30b4a13da818c47f095d3dc67b883f891d304d4474502f843a08b27c7c281128d0e661cc8f8f099140b622a8dcaa05709cc2f850298bbe13da813c047073140963528232a04708a416582b28d37093c34d822e919323247b0c6111ec1408639187250d4a1bec119859f07ed407e13b89129193236c30688c8a03b04d4791501b8bba13da80cc371002e0dda32cc65908c11bde05086f68a2314a4288893494f301cc1704a2d945a18343048a2a945b28b43088a8894eb29e4305860914e929e653b860f14f1287e80c860d143d4066510861114f1264e4c990178c223a5a4c9c9b50c1a264a80ac47f1cd53f2637d87229f67043c06e4fb189723e062eb84f68e3f02843e5434b86961c7a7b0c60911953d6e05087b69cc3023473046598cb203ba779c3cb0b212b5610381c08e933bcc3a48e2e943b2b54510860b14392b56306861314ed2b461828dc095932b44564860715a926ce304860f13653cc6767860b0c1e26d2707c0291c1d3c0613c82850fa13b567ee83f8943f182450f4ed18c1228ca767c9b30c1226c275bc8171d33182440c498b8b8617244c54e978c122652742c0831d3139ee2408f9c9bdb01f46f648c3810e230a45bc087116d39d603e8e969c0f021c7d84d0182de39ea67ac08d1e6133a60158f5a9973020c08f4cb7876e125260ec0871ce9304e1e18ece981705bc7d948b1869e3f223d1c3c31ec11e7e0408e848f37120476a479781023ada3a0c08b0e811cfe044873e892f043424b479588fa3e023c9c3b311611e460898ffa8f03140c79147798232381a39bc0290e6d1dde03d804c8ee7089c15847678a923c02235c11308d5180e0898ed088bf07840cb43978ef200fc021803d00820e5c2a3854d0a921dcc3d1813703521a0c357878b0f02117c3b38c0b17ce14bc1568c1d0c06304a3b3c45f0a8e0e5c2a487a30ef2010c020854d0ee604dc3b3801b19d11d9e22f8547072e15243d18779007a010c020854d0ee604dc0d486830d5e1e2c3c0803f0a5e006c6808cb9055a33d4301c6030f55117e2a383970a921e8c3bc8767007a010c020854d0ee604dc0d4868b0dc60e641818791060e1e6c3418dcd007e14cc3c98bdd0eee1224236845f0f3d1e4e2998547072e15243d187790ece00f402180410a9a1dcc09b81a90d161b8c1cc83030f220c1c3cd86831b9a00fc3bb848908be1e7c236801b196d1e3e2fe84ae8f1700fc0208ef28eef17f4255477187a2079403b46e5879a107c77546df87321a3437243978a9215343bc83970dca1a343058776872f17f43bc87670a9200f40218399072e0f4c36f84b30f161dc4307879c8dbf17f436f84b28f170c1c3af4777807a01043bb87a70f0f04dc0d446df8ece010c01e845108a615243c3854d0f1e1e4c1e98303072e1b7c38c878a8f27183c3c9478f8a32145c3c9478b899604dc80a47878c1e1e92255c45109551dc622a84530f1e0c1c3c547678a921d9c2a587948ecf1d9c2a585470f2d1d9e3b3854d0ee11d9e01e8041026e06a4343869f0ece167425b822d0ec2183c1398f89202d1d9e020803d026e06a434387190d3e3dd426285030a2e1d8480b85d70be209cc116821d0c261e1c7dd8766a02f152c3cc47718a961dc280ac60f0ee9404611482689eeb04d47ba47878a961e1a3bcc54720221de2809c5ad1b954046305877c97e714245f9500f83b60572806c509026606260c48f230e3a19e2053c3ef014d3f0e12a815a9e9712ec2a484d299673d2c29f4bfb9bd600d201bcfc3006d2fae5f58bfb1965402e23e8402a013227443a83071105148e28c85229f9f17842ef83349af30d247e5434b9af20d2a38fcd79175a1c7c5d74d799f9e35e26d6c5231496149448d45238a4e148c49c4917860e0c1448b48bb811e36b245bc35f07b1193632680ba916b044c06d48b39062206413c88ac91630bec1c7837c915f22bc45888b5026a22da458c131026622ea457c8af116604dc4585007841e154c10b4ef189023bc2802c1c9011a400e2c38da2a00300ec03783309fff120c2034ffd87c20fc27fdc46d01b93c9e1238f269ff30d0c6b6465788b6195a7fbc3e90b6d2fae07680e717d53fd60858ff3882602e27e5cfcb06aa0d6c6bb4ff1821213fa7f7c4810bfd3fb6076807d00953fae2f082709d2f03b474b4fe986a62e7a7e4c3471f913f9e0d0804c9f973f2c6b24fe589221c5c3284fe38db60dfa7f0c347169d3f7e093814e9fbb1bf435282349fb702140b581c71bb53f6630f80329faf0d3c1a68c8a9fab04ac3a84fd3846a3f467be84ca9f9f0d341a783491b05384e0e68e129d7f059475f4fcd81fa048a7e5c3611ad135e67e5835f06c235e27e5cd7306c635da30dc61b0bd51b3e36786cd1b6e385400180b89f930d045cc4fc78972134a7dac5b10b56))) (q (ReplayFast.packedGroup 6 0x43dc6138c28969b12bc25986e51d0a1f242948c8906923212467c47d002e2594259845108a6233425786e5169923360228edb119e233208ec0fd0239454e23e91529c9f393c0fd5153895a180c201514f839237e28a4c17500653896304886894a311f42de85fe947f3894091496588fa16f4259845108a629442ff914914a6154c2a88965008e28fa8a4c47d002e12cc1ff84af0dca03b407480e5008a2d04089914908fa12cc2de845314a217fc8a7855122a322b47f0c60b11512d365a58fe11699453e43b914d808e1ff2613c349184d294623e85bd0bfe182407680e9002e11f425983ff08a212bc372860f0a8e29442a58b4102260394022914d2293452406d514d92fe011c5334b41986e30e41a48b408543088c150514b9ce21dcc4d48296a293044c06e849b221e025416682f2a28f045c06351458c321cfa6eec1cb1bba33d28a0c0972281450e3e4860f0f8d450607e80ed21fb43f4091464781fa191c05b513f8d8e18ca89ec54d21a544ee045811ea27307840ab51378126076c10b5135878e0ce2899c14522630894145912f803e0902896ceef06461d46003800d0ea144ae0be8b469ccf077c7338da0a2530d141ea456d878a15b2893c1e902b93c2e2cb8f0aa24b0ecc1eb5037a06e08fa255c47d0955448e1e4838aa24312f427c4ef39de615c429e511f8516375288ec28b1d79373e6e7845c9b33152c6cc4e79811a39e2885c09901ce020c067910b0069446e085840f199d44661dd82fd0641445e0808cb89dc70be419f83ef06111cde7f68ee30e6d1b5637a86d4a22b021401c511381062fec39b4713897a3be235dc6bb0e250476041811d1c4b389401a4f219e42139a888c2230572093a77cc54d1df143ee27990dc99eb072c67a509b8a8e43ea7f3c47f213522ee08c88ba9dc301fc7f34eab80fa3b8234bc0290d2d1b3e0418eaa875700a436743a9875617f41d44ed781fa333a703c35500691cd670383491b6e1cd40058ed6967300fc59c510f840e080403b510d8e3a132a56ac05115a9117e29f845f0a0109ae2d985ab04d5442e32a862089e313c42db51098576206a883c5df09f928ee00f80f693a3274451d51059a0e2ebc0b28d32a2071f4c13f881ca20315cc0ec8590a1ff18243088856a1fb379c0524ceb853633aa3a5c6a50e9617aa87dc56f0a7d430e08c82b29f3313ec8618db287cf0f9c7cc41d983b2077c29f50f983b2065a87bc10f018543d625d8f8ca1e734ec60881a119e137d60388df4a1e3153c26950998c124262877c227048143b608880e2a1d70b2c14b5099a1322062874c5690d7e1af2873c0b91d03000c31a4ccf812e02e265fc209038131fe6678d29173634fc63f8e81197d426614287e6981704540614a1580d642624fbc3cd0665274650a82b913ed0a1e14387e684df09bc13349c1850e09f448149b793822742482c2bb136d23f648189070572245247dc90511f623f25bfcb7f16c6302c66e4d85826238ba6bdcd7b1f723612872c34706c22e22871c4d30b6608fa870c5430ae6065a86fc299047d095e12b85b6a0bb01cc1994d3d932a182482e4b7f9a7a2dfa482c2bf0582241286ec1e902b13f6e2dd854f1fdd280e0158fda93a3280c16089d09f1f09141218225053134f60ba816116e126d65c68d3d02d634824cfca0d1c5e267a4cac857132a3e3c4da4995850626524ddc2bb057e26ea86dc80f091620326c4c3d31b11436615c884296ff34346058b7ea0bb205c82e8854a1af2154417827b0fc927ee13e82870fa127164fd82c11389270615f82bb138105a60b48185030205c45b750d5a0aa1f3a869c4811cd517362e185cc9d473a8c686817316fd413e02880f49d4705b40c18b709307413c4c142cd859a3a8a868c54d1fdd433e0288207037943360ef8212a197432c309860d1155432e429860b10ad43261e68376a17f42fc44250c78a3e2392862c44310f5430e2ee84f8a18321943058868a17f219c21e88909fa33f44116443784ee1f92219c4371d5e10ca4fac5c30b9227d285ec481096542ee036806b05c142e609b813511cd266624084ac92d325a409b8998a16f147428f8517123d42d63a185eaa16712247ca50b183ba0b82846c44b211942be28f8910a12b0c1c84a48e1826a2382856c5af1b95294e529860b149d2a268518a88942f294c3068a16a1571204854c44b0965305e60b8cf8a14f176c81650a58902426a851c60b150d428683d81aa8b9b17342e789e4a13f0a44178509d8bae40b284dc4550965426603784a6a12f182c5145095860a28fa820d0411021424e6e382f6a1230a5c1774f0b9e161312847c0d705653e3e7c78a3a834b07b40d2508d865a0dc2845c551075d422671d83d4a10f3dac1fb48e9826e23a27c1cf8307ed421603487110921420e06580f291d323a44a95081890e41f252bc30514ad41fe2ed828d0be1415682a827505021f4283ec5511cd541ee3468724a0f304cc3e750778296403283ac14b09c941ce09b902ea0e32574099890aa0df3f24265506d803203d2835c143048540d610e8131206941a612c82b09e2f0ad478b82b2a0cf0c5426a506586023702831c4b909a9406e196901a9e7316ec25c8f38a0c3063402281a89307260c13e8804930723ac1438982a0bf07cc0d2505d85021f9280fd01f1002201413e8816a0a3) (q (ReplayFast.packedGroup 6 0xd141ec4abf957e16e42df8209053606cc2d185a90b7216fc104819904da407c5518ab715b23b940098ac6957f06cc2d185a904122afc1368acb80222a8a55fc5bf0b72082414d473d812e1a5a0d9c5b90b7e082414d85fb096616fc2de873d003208242dc8d3d15ca45f40d98adf0bf612bc0898e4715b203f455f833b08ae127c7374abf810616ec2de85bf006a1894332811f01ca316c00e8b1309822c6255dc5b90b7e082469e473d84122ac4662820903321cf407285b90b7a16fc14d8d3d016645f40768ae4957301ec7b64ab18b7216fc14d8d3d156d2abe2dc85bf053634f45784aad9fc61ba20d9c203041206cc041807b15c638e455741b3998a2ab40cc81b31562008c5738ab90e7a03b400f8aca95632b8c57a8ab10e7a03b40108ac283672ab40d9801d15e92ab6104857d23062ab40d98af906aa00d471186290dd62aec8928af6957706cc57c857d0de21d0457d83c915760e2c1c683da957711642368add01f6442c00c8ac2955b08248c182ff0bf6154c2be83af186e2af45588355035a00d431486f10e822afc8bf83d1224a2aec1c5845908da2ab407d910b003e2aaa892c38f224930de0cc8cc5230a2be461b8ec6a30b00d439e862101da18b400f8ec7159d460e2dc85bf053634f457251819b6614f2520c607148145fe2d2853e986f18bc711803495bf2b7c2dd85bd0b7e2b9461b80e718b61ecc09a87aea2fb16e42df829b1a7a2b1a8bdc7cf0fb202843d75165810e0d7c1ec91219cb200d2751c43f125d2a8e2dc85bf052a407c5514ce59c760f5a662d17b1d464484662833b0bf616ec2de85530b1a2a9c58e916506360074672517b998a2caa890c5b90b7e082414d912106b608242dc85bf1a7a2c62890c2091d4616e42df829b1a7a2a8a884c5b90b7e0a5480f8b189d470cec105803a998b0cec662835306aa382e7e58aa8998b3314008801d16420d845524cc58aa6163419d85fb0b7616f41058cc50636008c672c3ad0a7206fa662c33b16420d8401d8aa4995f15bc8904bef9c160eac5b1c00b06412d7e5af8cf31a4205945c64b5f96be05cc0b38b6296bf33740be8b70936b26d4672818516bd26d60bc817b16f50ad615a8111056105a60b48ea313692dbe884881c96db1c7c40c4b5b82ce05cc5b64b5996b633140b98b5896b705f40b38b5a96c332bc5b78bef16c145e630687ca920b0afc4824a2393be283415c8a20941f283c4f382b9144523b6476903912192dbe657817702fa059c5b751018a8e44028bbc5b91e3945d6434860d108945ce13b87d4a2e30d2419e8b9ca2df16547e5c09300753e367c6831a9aeb1f4c30687e697572eac1a78d7497d70f7c21f83f297bf2fac5ef4f7988a212ca66dc5af0b6613da652c047073530f61a78fca985b3de46164bed97da32940758c3c97df05cc0c1817d19b52f960758bee95232f94548516d977613045e34b6196c22d7a8b5c6cd064515562d7823e89a3155426843838ab2443c1c18daaa2d336d4877c01f21dd457e554915f165541ee0808122835706ac83d84c8a2cf1834456516586b60d840118b1ca28f0d548a347b59002208c05087b4870b0e1429e5163850a1f7a8b0c6091155457e1a48b26a2bb025c08580b8a2b7021c0428b0a8e571674116461d8c3a1caa8acc0d72045455e14d8b18a2ab183442a5153902a182c40c5149832626a28a3c0231641450609381c702a1449e21891349c0f021c7035111887643f62fd84b2a18720343df80a110f537760468ddca137177c13850758ba641d2807d127201e163a761c5bd1d85413620f8db29d0b155c2694e4f87a20f2476e4dd78226430a688c14b0446093a657cd11195e2daa688cd1102d605946774d1199ca05d46884cad9f1e0a6a648c10301f6041c6484ca9804e02140e28068989745240ba8e4e88ef16f423b85fe988f025c07e904c988b3dec23e84470803008420044159b7e0f7c20a4c35897a426a4d5cc35135603ac6544c3f890a101a61dc56f1db930de2fd80f2986b03b44d54bdb81da039c5ed4c2f8c12215a500c1d302a5273651a8a01058227325fac5d3029644425bfc16916fd1026241840889870c0c2614bf188a6372a5f1cbe301d6039c5fa4be397c603b46564a9195222f22545ca8b17792f7e5e78c3b01d2312a54acc3501d23112548cc4701d230da545cc2f01d230fa4d5cbf101ce2f7a287c50b0a1e24e44a18503127d261e49c88f7026e239a4aac131026626aa285ca8b152224dc2858934929325244c3813112a9252609a813312912a46282851712792a2e289851f0a4a2a2a287ca951522143c5464a958a12146c54a4c298a422a425a8c23d05ed2d360c1803892cb199434a48cf8c122282466c60f1155198604e80b8824b15242ff409b813611f41ff84b281530f24236838a813701f400b8965008a3b6c46683eb05ca45045a68b511ef61efc09287c90cc61984321862d014a02a4024809b184e11443dc88cf0f5d309e23e84b296a33dec172847d07d6114c6e984ad22a6451c5a880fb013243f25a6c3eb05ca01f446680451db63dec4b2847d0f7e049433186611c46190c31680350066029405480490136233c3e48b4188a612ca467c4410b8e14a414285eb1bae4122466c0171ef6259423e84b308a2114c46688cf095e12cc37280451db62d3407d80fd1682) (ReplayFast.packedGroup 6 0x37ee01f869697f70eac7078041000e2efc19484d91ed1016e59a808300e2016c5ea815721f6091c5e4834f1bf62f440898bb717f638023a7ce090c7338045db405b966a020c31c8bb702262f441e2805b01f201c4013874f02fa2eec0ab824700462f1c7248f671d02187a3a7cbc517a2181c1e2876f0e9d37ee041841307821cd45e6463980b62cd4754809d007e03e4038863880b701c459a805b03a2075c0e58bbf178a2f0408a8111176a2edc6fd8bbb02fa396c6dd4dfb9c6e0b5c7a94cb780ee3d040e181e703ba2efc5de8bc1025632dc0a886770d7e3a3a659c3b1179a0d8404383d88c2f021c30b475f88d232ca29dc3cf067104a60e88bd5038a2f040948ebe81930454064437184b237ec5e1420387922f420bdc1db02b2177c5da8bb9183a2f4c00a801722da418c0bd8259178a2f1c5e98bcd06a62ee404580290126076c01d820306da2f241da82f91e6a1b2c36686c322fe0c2c5df853b1545080e5e68bb917a62f3c1b884f306561d7c5ea807709620ee42bf811304062eda0bdc017002a45b45dd8bc302f61f7a83dc08720f53cbe1d9918a9cc32f1c1a883b90116398433386f11d160f62730c08b178e0d441dc8fcd1cc22cd48b28e8b8afe2f4a730c2e501160ee40968e8b17820ba42c18bc507b2079c7304e8b825a076c89b857d07b2398637586d902b22f4c26c916d0a5539160bd8bd29c433a2c05d4e1186760cca65bc4df09ba2f247088bd48ad72f542c183b9011a13640e1807508160cb42b58bb50052042470f8bbd03c22efc65b8f629c3f0424014824b017a385470f8e270012055205ec003000a02f270dc5831cc1307607e80ff176a09945e24129808213cc5e4802d17a601e4037806b00da04a459a9185179a2ee45e083b50b0e07140cd81771c3607f4080869917a21bc47228adf179d04a62798bc917a601e41a7817d0072187c5e68129076a0ee45e484f317a904a65dc8bcd00f201ac70486c909b201040948bc9069230743968f6d0816002c31286651e5e018c0e781d1178a2f548cb8bb5082602dc5e882471c421de28cbc26501913cbe013874f0c6a2ed407d80ff176e2f141328f2e82532ee45e6807900de009c02084f317aa2f4c0e883610e9e18d47b68bb50202464c26c812d0c3e189c3148dff0e5e1bc40948bbd09e62f545e9817d06c215fc29588b722da3bac5e74129825207340b281509bd337a401c4ebf80f2024c59a8bcd17723afc5de919580da056275fc04101fa07340b28ebf0e9e340427f8247076e0ee45e18bc517a22f546c8c2ed0ef117ce3648e090be6091c13280bb176917ce6c8815f17921364193834f17a517a65e78bc30be617a43f2418183da060404a519388622f426d1c3b71b4546465a68bd29d530ee45e648bd855a11ac08c83cd1e8201e40f18aab117a2f040498f53166a2eec8c88bbd1d7e34041238ea91785464689c8f690bbe097c27685b68303024c5e0918f17a605b40c08bbd1c0a2f0a8c7cbcd01262f041b68bd30b0e1f8c2ca918d8bfa12ca45ec2ad023222f45e5846d01c5462e17d837e917b00a445e80e51ead462626e8bd2a30f3f2c5e050e78dd61b9c70690e6a30b024c03b51839db61e42773c63b0e8137ee1a781851dcd041617380ff0082073c0348dfb0d72039408282c3176e0a7406d517f8082073c70a41539bd2054a87ec17902ca2f0c12e8bbca1b306145e94f3586463cd426c84df17aa43745de4e4581f203f47228bb4a03f09945de5005822e030a7f1c33d1d613f5617581229f57137c5e94f6d810e00e2772c08d0b0e0f62760c2fb1d63005c5e34e6f80823f52734c73f177138e6044810119e938c61da8bcc9bdb02245dc4dd58aa2163a662cdd5177e33147094dd5879a04640f18f41055a2ee407e8bb501c63b4c2328051032d33d62c084dd02da071c31e800502a2331633b86bf0acd18f60e3802b0c7a32de38a8566990f04045dc4c7d9772025407f8ea1178930de0028ec09863010c1d98616982739a45da4b6d8da22f4a57acf69177d1b461da802d068e2bd45b68cf5030205b45e18bbd1c0a2ee45e280ff0da23cd400390048da3072c368871518252db65b6818102da2f0c5de8e0517722dbe1748bc496db160c0468347076a2db437583d896db160c26d83470db218442964af5868e160c04683b51d621a6256ccbd31467059c398c015177515ae0eb83b906620ccc205843109b22f44303810d0ad632dc3888730942715fc5e64a119e0638c2028c05101ed27fe4ff8b9b069235aa4ffc33d06862ea24f8c23f003e37524d5c9ab186127364e68a13057227c24e5c9ed14660ae450849bd937a272c16089fe937b0afc15d89bc937f273415f82bb137d2b2e211841b0b6d2b1e4e890d910ad27465b78830936f26dc4e8439d873a17fa55fcb6d110d2aee1d78025090e02ca3d8c7f10f6202843f44ab79e9a31f2551caa3190e0e4c5e64aa3872a0e3c5e546ed810e3eac8924203811600a41ae83d90dd61b9c3768e0d0c6a199470082bd1f9906ce2dc85bf04120a6c0d98abb15c906ce0d982090406091c5518013041216fc2dc8203048e407c14a8ac703322afc55b8acb15ea2b62565c0ed01fa37b255fc2090406091c0d98aca84072afc101855302b22bde2b7858c957f2afc57ad0fd0bf6391c2574ae781fa104405d4adf876a)))) (q (q (ReplayFast.packedGroup 6 0x3da426c84f30e5a2f22380c17b227102de0848029029a1ce430f8e230d92382405b800300161c045ea90fb17920ed4396917f09b22bd239cc14d00be00d2380c3b903ae385236cc16b22291a665e4869909b62f4a34ccbc905f20ed419d83230d9a1bac74587408d2f2f1c5e482f9076a00b419d814d00b60f2434b8bd517720dd404991851cda39c40ee8bbd177e2f1427080ff22d645fa34bc3c900b6077c8c283748d2b0ba48a7464d9dca2f4a222c33b08762f4c1bc8ee507722f5422287308c8f05345e58aa30c730ecc1ea444583da18e463e84448c732f4c0bb812d06760dac5e3916d0c722f140c08ea08c73161c0a682e90e7e1a4c34a86990db21994378852b1f9a0f6c26c8bb5224e2a8a222c1ed166a02540ba8ea116de230a208c3cf00b60eae0ef91848643071c04480fd024e05446f2832117a20edc7d08e6f0c710c861e7841f06610556041803481730eac1904069879a2ee44fb83310816107c2188bcf176a01a45de84f317aa2f4c0a48bcd077202e20a4c05b0386072c0a440b981fa00a40a6857f06ba439c1ec406997a602e45e683cd1772016c51980690386071c0a4d185178101a64fb84d9079a0cc42058431176a03f40348bc5029a39bc59c8bbf117a2eda05ccbcd17720f341988431176a03f4214841f081627dc26c805b1556019c1dc8bd509d22f4c5198069178a07ac710824704920b8c5e182270e720a5a034c24b0c9a280202dc069166a016c19d8e8080d3016c5e6805f86c22f4a02dc05b177a2f3402f83b717a204645e28117176a092c5dc81131e7610445e483b317960ee45ea814d1d96191c32886970de215f41ed838d1b3e15bc252853a80bf2f3407c8bb900be2f1408a811102322ed479d8bd100d22f3c20780b90ca21bc438087410c1e1112034c75f166a10445e4836d1d01017e5e6814d02921d7c59a805f1772016c5de802b01f2074c034866502aa2ed408b8bd11b4615f4091869780d601c417282e9042e2f020aac05b177a00ac5e6814d00be03e40e98e151c4e092c0aa80090d2d017e5e6814d08222f2402d8bbd00e600fc02f8bb7021e04440898bb5178a2f4470f840b081e0cc41b68bce8ebf2ee45e6814d00b62ef407c8bd302e62fec5e880390c4a18a433286f11dcd193e3098740829b022c5dc414989b210445e4805b177a052459a814d06d62f4c5e384dd17aa193c2088bc9179a016c5de802b01f21d7c89a840b15ce01a431a87110dce0f541c68d9f08b212942488bd095cf016c7078bbc8ebf2f345e58aa305f6095655683d4829b104482e8bc882931d7c02d8bbd03a605340a48bc51bd609523afc05b177a2f4c0b9875e8c9f010431cc0430c722efa208c05b177a10445da8115178a074c5e68bb90116193c59a8349076a2b9c01b8dfb82e62f4a327c64f1d011e8e19e8e9c8c9f2f341da8411176a043c5db803f01f2016c5de802b1772022c08a8bc503a63854366811717a201cc038833b1b4615f43278bcf081a0c9c3d184d90af62f52208cbcd076a016c5de80f91772022c208841317a204640898bc5176e3cec0e9824b1bf5193e19d836f17a638745e34411979a2ee404583b500b62ef401580f900d61cd459a864f178a04445db803f15ce104470a86cd064e0cec01d441195ce2f345dc83b501161cd459a8411179e016c5de81d5039a071c5ea8bbf17823afc19d836f064e2f1c36686eb07aa14e45514ebf979a2ee41da808b0e6a3f2c59a4ae780b63eac5de464f979a2ee41da808b00b62ef40e98fab1c3d10465dc8bcd01f2022c20886511c1a1bc4331863b15bd104602d8bbd15ce10443274e8180d600ea72dc083177137ae6f580389c1f073429c8bbe8ebf016c5de802b01f2376c01f8bb7021e04443af4e01897a14e427c4bfb80b62ef407c811702322ed427f8bc48ebf304c5e2464f84962f1231cc5391795104607c8115022204645da8f3b1fe62f4212ac115022218e45da405b80b6095408a8117178a2f447408bd50c0e1f9a163c3b7179909ae5e182e702450956208825517f62f2212acbd31c1e091c5dc8e5b17aa2ed4014805b01f201c40ac817b0bbe13b45e080890396160412a8bc304d60bac05d81ff0c32193a12acbd503962ee4044824700b603e40398aab04b209545e285b705d21cfc34786b51dda0b1c5e5860717a210a43af8469066214cc6cf836b1b512fee70782471772396c5ea8bb501f20f0c0bd8bc10112072c7008bfb178a09641354e6186c62f4a72dc05b1d0110465dc8bb500b610447408bd488232cd4754805b1cb6020c07c84110066000c7b24411804e016c07c80831cb636ec6ed8bb703ae04445e2426b80b609ac5e784111792005400b90fb17762f347308bd484d7383c05a840b00b601c47228bc908262f4408c826b02b23a048144e4580e60db4198405b80e2055c02d8ebf176a09745e180151c8a2eea75fce0f00b602d45e9817b1d1f2f040bb873080b72f4c59a8071030a2f0c0ab825d04b2016a740c07102b22f4c87d8bc902ae091c26c80f91d1e2cd41a78ebf17a20f0479a8bb508263a046dc80ba9e6b045412e8bc517722f0c04182e700721894332907b17993afe08b811900b72ed402d8bb89d1f2f4c00b801520c645b43ef4e8188260c9a72dc2471c1f01c40ab4e0181f2075c1e18bfb08262f440898bb71e76) (q (ReplayFast.packedGroup 6 0x1845e4814917aa2f4c02d83b5068e161c0fe81e900ee0f2c5b68bcb0dd60bf48b5418197a6024c5e08bcd00c22f241a383b500d2136477286eb0d9a1ab4758406980c22f245e98181177a0744036806f01262bd45e08069179907460308bc917a606045de84df02922f545dc805b03a207f45e081df07562f3403b8bcb076a0d1c1e882fd17a20c8c6d2874083fb2ef40308bd300b605b40fe807709e22f320fecbd302da01845e484df02922f545dc81e503d62efc5e28e131b7a1cfa0e8c06117922f4c0c08bbd09be066c0e88bc0833701845e4814917aa2f4c02d83ab179a2f2c0a683b5068e0bf419186cd0dd60bac1ea4181829243745ea406197a605245ea8411178200545dd817700c205245ea819b079e463c19940bda3262ed2030cbd302922f542088bc109b213cc5de81c702da01843498e2702a2049c398406182922f542088bc117a613cc5de816d038e13640cd8bcd0b0e2ee439f80bd178a2ed40c0801517760c840308bce833705245ea841117820f3c5e98bb900b601dc0e181e903ca07ac5de8bbf178a05b4095819b09b2054471386930e7e07462c38bcc83372ee40a48bd503d62f1407f81e5177e01042088bc117a607a45de816d0056070c6f68bcd0b0e1cfc349868f1c4e18d473983b704962f445738bb482931cc45e9814909ba2ef426c919517a6052426c84db17922f342bf83b9029a13745de8f69177e074402d820306760dac5e383d905f61bbc1e386191cda2f040bb819b03f9080e799833282932f341648bc917a61b445e08fcb02922f3c1648bc917a61b445e083470afe05345dc836f178e1ab434c86cd17a21bac34b84448293080c3b082c917922f4c1a3857f029a0f0c0168adf0dd61bc43668323064e0bf42068bcb17a238fc1e481490c7d080e1648bc917a61b445e08093068e15fc0a683c30ab6016c27d8e6d06e215b45e3836f179e2b7c37586cd06460c9c17e840d04062f2a2b6c2c91792156c27d837117a6016c3688bc1012639b41a3857f029a2ee435686990d9a2f4437583c9088b44945e5437197a61b448c342c997a60b241e38bcd17960dc41958015002e2f1c1d48f4d20c645b41a98a3c86e3156c1648bd3179a15fc1b88a331e662ef21b8c3cd06e224f41c0d043095d0dc61e38bcb179a2f4c00a801722da0ea47a6906312490bae00b8f4c85932f4c1648e8f0592016c0498e6d15b22ef2164c05b05922ef41758bc1012639b2175c2c9177a2ee41758bc501fe0ba45e683b917a616040f6855b179a164c3b587691bb90bae5e9858103da156c5dc81e702ae2f342c98c1d04b21c041dc8bc30ed60bac6ee42c997a62ee41648bd107022f142228bc10b020dc439f444585922f441c08bc50c0e052402d80931ce22efc70986770d7e15b21c0c3c517a62ee402d8e39178207748c242c997a605245dc82c900ca03fc07d8bc5176e284c66242c997a60b245e08ded1d5233d21b8c6931c4e3eb439842c98292016c0498e71230a2efc0ee8e13178a19cc35c87110592092c1b88bb48593384c33986b90cde1b6c02d84450ce21d341c082c88ce3384c3378e1702560aec0c8444580b619c41618381976e0a74071845908da2f2c1df8ec1070102f66f68bb903fe1cfc1758739178901a60e383b5068e137c77286eb0d9a389c749406180c22ee407e81c700562f4c2c38ded06ba368c5e88069231e0dac05e83b917aa3a842228bc5228a1bba05ec1c70056400a030cbb901fa071c0158ded17a6010c030800517960f1c05e8bcf06ba3b9437590e71c4e102c7258150817b010c5e5803f176e01045df8061177203f40e38ded06da36cc794840b09b202f470f82471c5a2f12745cded1fa90eae1e583aa9c7f2ee408080fb17a2460c5db46ad876a0cf43564b6d876a3f8c32644f197922ef40e3814d07622db45ea83d117a213c46438fab225937ae75980389187248c4618bcf06be0f345e08339081610c45da8deb0c3e38240ad8159048e079c05d81091789230e1e6841f0671041660e8083048e009c02d8e3f17860b9c0828ea917aa2f3486c88c3076a0ecc1db8bcf17922f2c5e884f3083e44d271fcbcd1827091c12e8259176a02dc5e247399bc62f0a295c16b1bda38fa213cbb50212304a12bc0c301821074213825687f7396c59a437180b6030c060840b0862091c5e886071cbe125c3a6829d08b23a2a0bdc1db02ae05ec5e4815905f213645e98bcd029a0ed41b8417b83b6055c1328bb504b22f0c12f8159048e136455590fb09ea2f545e9817b1d52284c59a8185179a05341b087391b76189c3148bb70e5e1bc4746852b07ae2f3c25f838d07f62f1c55183c708de0e2a1fdc36907f60c6a745c0e3176d3a0623684a68ea33eac77787510651388622c8a149c3b2f341db8bd09c1f0db42584deb9bda4642659ccb317a937965e98af50ce932de1e683c717a2116c5e54cb3996e2f4a63ecbbd17f72bd45e94b6f8c16124a57ac05b02da05cc5e0918516692b9e218853a955b05345e64a01897a16da27ac4ed09ea16da278c3491fc62cd2275c4eb09e1191e02d80c285f70ee45e58aa30c8e0bec55648bd8202368a3afc4dd03aa05cc0a886770de232ca396c0fd17711c06014802b203e2ed2001c1091c4600a40a6917f177e187c36480b50006002c31a81d303922ef45e08701166a) (ReplayFast.packedGroup 6 0x2cd41db83b917a22f5427988c2800b018459a8005006e2ef402e81059bb209645e1817f02f22f0405ecbbb004605ec5e340b7844e090a02ec00d176a1cb400280b70012016c0208043007e2efc5e58bb7055a3d5c10c80e308ce014201bc00d176a002403c805d05ca00dc31286651f9a2ee201bc0370179017601b8005001a2ed402e872d006e02de05b800880bb00345da800900f2018459a8041007e01745df8bb71e4e19d205bc07900c22cd40138dda806f0024037806d17f500160068bb5001201e40308b35178a04240028037177900160028bc1016e38da002c0b7025600345da8bc50212018459a8027001201e46ed80b7178a00345da800900da001409580bd0c3e37fc082824b029d04ae004806d00c22cd40b5810582ae2ef205ec00900f201840198b34816f2f1405e8bbd179a018459a800d176a091c05b40bd801a2ed45e28109001201e40308b35006f37ec27f400d801a02f45de400d8c8e04ac12380370d6a00245dc8061166a2aac8ca826504ba098c60e8bc517860b9c006829d0586075c5ea84f309d643645e4841d06ee3f5c3ea400d80c22cd4004800d177204ac1328bc5020a2efc12e8bc305ce43e47a98207177643f43e9412b817a01a60348bbc817b191c05e8bc90862034621284b0817b00dc3648bcd0c8e102c0308b3506920ed47d5832680d300240368156806f003401b8bbd1c6e00245dc8037177a197c03c826504ba30741358bc4806f187c0308b351bf600245e6864700f2018459a8037179e10945e48349007100de1af8038801b191c0068bc9084a2f3c0308b351cc2018459a8bc100d22ef429586630c8e00345e4843117a22f04004807917720404745812317860b941748bc504b642ea006cbc100d22ef40e38061166a05ac323840b017a187c3648dff006e3eac0a8800d064900de05e861f178201a45de81c70c8e102c0308b35069a2f3c7d58421006e2f4205ec061166a2f040348bbd02d6191c205800900f202f45e88421179e0d3401c40bd838e018459a816b0782321c00480790ea101a65e0800900f2018459a805b018209745e1817f1fb201a45e48061166a2f0402d80c104ba2f0c0bf8265178a07240048bd3232a016c060825d0c8e178420584d9006e17a47238bd080d3016c06082630c8e0024555842d09ea465201bc3c10d92002403c8061166a009c1948007190e18d2004c05b006e2f240048069079a2f440858bb50186002401b8bc900d20f345e8810b01a22ed2034c00900d21cb45da40698c8e02f45e28009029a018459a806902922ef40b5805b01a22ed40858bd11d4232ca068cbcd029a00dc5e48149177a01a40308b35084a2f3c1af852b0dd6193205ec009006e2f24084810d017900260958bbf179a053401b8bc900d205245de81c700c22cd40b58ded004e016c0048e1500862f2c1e38f4100ee2f140f28bd501a213642b58c37067636ca068c149177a46243b0400982562efc5e68037179201a402d818100120ccc7a0807706622f140f2856a801306047138bcd029a00dc5e4806902922ef46f683cf078e2f545e585830086002419a84d90c7900260308b35004e01a46f6814d02922ef40e3803717920f1c5e580430c6e19540b583cd17a23d743478bcd079e2f542c181ff05ca01d40958bbf00b6102c0c78bc505c23bfc123829d055a053c5db8009196e03420c7c06902922ef40e38ded00c22cd4013814d006e2f241e38bcb008618fc38b83cd17a20f3c5ea8607092904ae5e6814d006e2f240348149177a071c0308b3502d637b4013805b008204ac7378f631c2a1364340871503023ea41998bd500ea160c6ee81910ad20b9415d8e4d178906060308b3500d205245de833b0a5505661aa8f6c829b2f341638bd100d205245de81c71bda018459a816b029a109c5e283b91d422f520a6c0371792016c06184311c3900de5e6806902922ef40e38061166a05ac6f68349076a3eac01b4149829207845df81e917aa01a46f68061166a2f4c0c18581029a063c5dd414d80d205240f48bd517a616040308b350306079c5e28023178e3b7c31386191cd105265e6805b00ee05640308b3517a60d840348587030607b40a48bc909e60cac2c9891e829313641d88061166a0d8403486d117aa0f2c5e58e630d9a1bac7724069978201a45e9413b86aa1bb2093c165024e3db409d866b0c4d01a603484d9029201a402d84dd09be2f545e4810783be19fa034c061166a016c034810702e605f40c28181177a2eec5e18e6d1c0a0ec472d8023178e0d6c0a68ed9179105365e38bc517aa0f341e3832b17a20ea45518a40820f01a45ea8061166a016c0cd814d177a13ec0838e7100ee2efc1fd81dd0082384c5e28e271bfe187c01c8061166a0d6c1b18bc7179e1b947548ce917a105360348bd500b639b41d88061166a2f341b0857f029a37aa0cdc14900d22f540308b3500b607540838e71177e0fec7098dff0c3e07445e483c303350746708806100722cd2083c1d500c22cd41d88aad03362f241e683c7179a2f445e5857f06c230c43af8107021a04ac5db8bc5177e0ab47a981271775066e1a7803680d3016c0ef806900ed06060308b3502e605264918bbc80d32f340308b3507962f2c1e78bc91cc61b4c3148361029a00d2030c06909b201840cd8bc080c32f340c0806909b2))) (q (ReplayFast.packedGroup 6 0x1b541b244c38a0e12dc261464d8cea1ac43264699920a281a34bc9f71f690a8606683e11b9e0a82349c98d118a0284506464b8ce6192a347c08903f6259409146738ce6232c16088be8d0321f4050880e8cff0e4433f43e387c63c6a33fc3b30cd919e644287c90142205a33bc0831fe119d615c82a08ce70aec15c88c085030a0442741cf83a6073c68546719ed608ca140c7df05022042335c9bd1395170e2e485c313cd131e07d84c68cd303ec885466181fa02ea32ac34722e1193613d8bf48c8f0104654463d810a2d3230ec3b91cf1186e2a38ef287770eec5a145f3871e3cba2f4c3b50f4504e60588138835f06bc82c45d580f600d22c5c553197d15b62a48ea68ad7151c61d454387c63112295c10f01c514762a390e08a2308ac4744495892a42fa21bc279086d13fe28e851089e33f9466744eb9b660eb2263c07d1d11040e081866080c301844ff834d068a0cfc5cc406180c2131c1ac8351173d131e6b2835f172d01860308d66889312dc282843f098d0f4622483d089c7174c68844c7898e36fa26fc33906ed13762638ad088bb0f84381845d013e420a26dc4b720e9131e62186f8890712dc28384e2850711fc259406180c235ca13ec4c51efa120a13ac275132226c413e898884eb09d44e7828313e509d613a8279146d07962a1853d03ca15ea24ac4950882431224ac85b087e21720f3c15d03ce0ac2241c21f046511ae1468ebc888b0a4481b442788a6369a20cc3c90a790f461f184011e090f0e2a484d686530ed41eb4309861244fc0254325826e1c7434e872b09890b7e01984f883c305940be8d2a82c707840b1425f84f62012129c42121ed08661e8811909020b7c07b8ea10432371c00980948433094c24080f7043217e4192421984a617e475081eb090203d416f80f707a2097c50a846d1d3e007c56a821884bf094c24080f50bf204640f583d10932038c156838b1d3d094e75081eb0232120407a80f707a2094c17180d70556129c19485ff0bba0f0c1d585b684a73a8408c848101ea0b7c07b83d1059611ac19485ff0bbe0f0c2db825f04a6089484982f70126443c2a48fbb028a106422281e1084d11160b184279286107630489448833051420e8163083110760a281e10833183c208c60b128d0fee25380d705c50ca678a8e9085bf07ac08c848101ea0b7c06b83d101ee0ab41948e911e2a151c76185bf0b4a007c01080130a860ef655d838a86533a843bc83d1023207ac24080f505be035c25385e101ee08a419485f907860ef42db43c39cba004c2c58094877b12040f5811901ea0b7c06b83d1094e0eae20c84b2875321141b8c61310c90ca60f58119090203d416f80d707a203dc15684bd0a860e2c192c021075d0c8e1da8734864303f408f43158b660c547e04317896e17442d042fb843e3f42173c5051f6d0b2616482e712490bae40f827b10890b9e48c82c90602246a164c91712310b1e3e288810142204a135c0a11da9099615c82c11431098e89d8de71cc9096e1de8f4484b3127c258424b9a22187483a41ff97fa0e4c66841fd9376271a0f0cb5f02e226d20b1cb5f136a05bc0b18b6a83ab035c8368cd483a3152c5aa40bd826a02f411a41cda14213120dfc54d032606fa0cdc48320f9064681d8186831f15446c94181830234d46848165176506065ad8b7d02fa339a0bfcce302e62da20bdc9a311e225345f989a482f315bc38941518aa608242ca414f8ae63a6a0a6cf1f0cf105262ea851f087e2fac13f861a827316d4835412b862e3ffa094c4b920cd0416898911c817b3df42634069a23a36d4741406786964142030c9ff06aa2e8202fc1a31ca208b202ec54d0326150a02dc13d006f02c412140338b6616ac134400d93a22b1c15f82c1106500260458eb8800b15ec1e585428007000c123805f00d1000e02e800d176a018459a8005001201e402d8003178207140e48037177e2f145e48bd3069e2d34082874f0c3d000e02f8bbd000a00345da800900c22cd40018bc500662efc09480bc8067000c5e2805d001a2ed40308b35001201e402d81051b762eda001c009179a01740068bb500c22cd4002806700c601e40eb8bd50066187c0018f5e820b0ab47ab821901c611ec028405f80c22cd45dc800500c6071c0e981cd17822f145df805f176e0ab47ab8f5301ca1b3c5dd405f801a2ed40828bc300122f3402e8061166a01e474a8db70c4a017c01c4105825600345da8061166a002403c81051776394c3108669000a074c5e281c717820bb40e68bbf00ba016c1088199027208ac14982471b762edc1568f571f5e038a095c061166a002403c81051776394c31486f1000a2f34033857d1cae2f4a082c00503a62f140e38bc105da07345df8009179a01740068bb500c22cd403c806d00b63d4c1568bb717a60b841b082471b6200e202ec00900de01b463e800500c22cd402e8bc503922f045e68e37182643645e1405d80c2041459a4037800a07245e281c5177e072c5ea81c7177a019c031800900f201bc0308b3509e60ce420580330be6187a002c061000a0254004400580ba0014032800d176a002403c806f00da018459a8ea9179a2f541db803717a22ef46808bc31b222f145fd84fe80bb0014032800d176a002403c806f00da018459a824700ba37945de405d979a00de7188bc900c2) (q (ReplayFast.packedGroup 6 0x305660f835b18291b3e1aa8ccd183e34146988cc301d21b3a623c23d080e16b42d88bc1066931161a48d8681372d7404d8b3e9887004c00a8017122d29a63058a68986f30dc621836106a62e1a621cb8d06aa352a61fc013002a091261ec60b114130ee30588868d2301d43484bdb860a41bc5684bbd977a2f6a61bcd5317160d6c6a44b9f85ee0bc479281dd173d30c61e9830106c930b61488f889857166c1fb4c29826a40ba60ec22d0b3217aa609c7d913961f5a607c011002603da5fdcf5b1091252e81c88ed0266252a376c6ed11052fe63048a1a97cf022c62348c18b7e3fba21ac4b908690b7e0ed82de89ff13fc46049a581162f9a090c08b02410c8e0418322822304444d2497d890a25f23afc03f0ebd032613080c897eb0b348a5424b8ba6092a4f8c22513e11b460e586d0801304040044bef83a6387a5f6c361228d02160428c4a97cf0ed48944121820204825f2c54921e92db63048b6c97b7352c6a7833d1aa504ae2da812a97b30c14181886a8f2b0c4c3ca4bd78886221a5eac609087d04ae058812a851334e46aa82891a652f4e0ee905697a3035c78b4bcf88a242f2547c82d04fe1f8a094c1430251273610e8bc2937f26fc4e64a8b95162f6c5f28ca693c717144f14513951e144a505c11101b510e678087ce8573276c50d82b91415045608a82f1023210e25e6c5b50865274e05582449383270448a827f13a52f2e13f8830979344bc11f4bc78b3613225e2c6110c12274a4f1c5c70b92278a5e1c0a11ee12f068238331177f01d40ab46978ab21a5a5cbca15095d22c661e88b11fd22e5a5ded0e517160d3c6a64bbb852e3ef25dcc21d0ce1015602a83ac9477006c51d4ba18bca29d256fcadf174214948b04bb78fce2ed630587e2974b18243f34ba195be1076307841c973f01ac1094b7d8bca34f25b6c611207e3d8256fcadf0a9f153c87a449d88ea12742574b6989722d6a5afcb5f20310c3e187856c96bf14ec2c64b5b8a9e3f0401184d289af005400b84d6951f14145474b598c223b425aac01d00220de2547c6091469243623a85fe8a2728bc289890c9237246c5474adf95be24725a8c5711b8d247648e8609151f24ec2898a8e923b182448dc5050a3e250206ac47b01aa3e4a27fc4ff123a13fc48d4b4da266447256fcadf15ef151c57b4b43a2c620421f2c5bd07ca16da1f4c3e909e90b5e16a82d700ed2cd62fc859495eb182430889148d63154435844fb9d0e13ea0dec1bb003606f2573c1b31be910062008402887f224c21f888695bf2ab456cc51f0a2e107256acaad0a2e18443954ac785960bc255dc47509650b7e2ef81dd03be0b7a518c60f0c2228c2556c60f1c812aae87b82708ce30f7c050867107e52a361f090871c65285e7128a1687c7111c1f149f988fa27e2533c2f705e2294e7928a4f82323e524fcc5bd1e29279e24089ce93ab44e47cc49c388fe279a34ccf5114a515e62bb857900ed099634c89c30d3209944fc49058aee3e9c1e38edc8d331a6415c890513a927464e88edc949b154c5284a47843a0b9a48dc91b148d07fe5ac81fe818341740604a4b8122085a524c0111db5290e08880f29483052c63649ff93fe1ee251ec457165d28ce0488058901f04cc5f981f10e4a19f44074a138b7e063a503c4811e2927fe050880693e70c1c42c49e78ab23dba4e8cdb30a01273e2df8f1493973c2485a445f897a117a4e3c53d0b4a3fba48ec51f0a0a247248dc513123526f600e801b078526d65219095149526c623c8e7c934b0ab406f49a3827e155c87149918a9611fc7b7498d843a08c248bc917048526260578efd0b6a30fa4bec0af1dfa16d4201496582c22a7a4a6c5511edd248e491824289bb0c1425b84dc928f0a442fb473b8a121cea49fc5091f7d249e2dd8124924716d4805491988ea3c52067cbf108a616b4805409d813a116406749178b6a101a489c55721a523c6080811e91d316d412048db8aa63dba46cc17516ed232e23e8f78918b16dc15781969187368429f48c19182230c54685211499230e28a85091495230649089390a0e24fa32ac655175a3fe46bb48bf8b6616bc27e8d8d19b522060a8876a8cab35e432a8ba4901f14246c544d58b5613523bcc779185903ae40780eb01d23122407c00301ce2fe23d1ccd11982039c640477997da03b40738bd88ed71dac85b8dad149214a449b476b8ed6293c61489428ed7148c6d6851b12411da60238002877f0ee41e283bf1afd02e65a8911e800f2fbc00380b88ebf00f40218be688d311a489147519996303c0748cbc83ff07fc669474f924e299428d8a5e8e9b07c40fb897c8b87171c2e1404d87660e441ea8e3b00991cfe2a985948e7303943c847358c12183c5334731993232745eb8c8f185632846f88c9a816b02d407e8c91021632d2396ca15096107d64a188e703ea244a395ca31215e28da18bd025062d1c5602e83cb1df11c4e2f48ee91d8d1c4601f8de08ce7044415580da8c97192c33988c48d2f16f472144358d2e10d2381c0290056325a380c51111f21bbe099813512a51bb63e380a110291b5646d860b11b11b4e411882f087e2092368c3b91c35045608a82f11be91ae602081c51c291ac623f86b0839b07c409981cc8d6b16bc2d984f88d630eb433ac01d074d10f605083df060e3e0a1b2c43d1b82) (ReplayFast.packedGroup 6 0x2602018c02500ce0304018892e81830094148806701821204257841f1892279c01240c1a17a0092057c0e301e1021644e83051105009601280850a963dba042c47f004b00940a18f4b004b019c06080250063111c18d402581820214148828b00ce16fc01282371c6e00c40da81ad20a219542198f291f521502018c0850516009471b823700ce03042df812b0caa108c018905308660cca018ccaf1f5213ba012c067010a0bb406082910516102c1028209040222048288655084a107c0ab8259004a3ca408d801904860ccc7d48c91228601cc1d88181172e3b340eb80af0f4600c41aa8b391985046e1458291010a0bb4102888120a2009406080670402055c32a8f29084a1c0c12c841f03320ccc7d48073088e10d42578475172e060406e810903ae07845ae8bad167e2e9c045867e804b0a2c0428205040216fc03380c105220bb410490510caa055c20f8425065e443c08d8025036e06bc00c85ff0ee6090c07086b508ce3a7a012c0670caa109420f82ed065e443c07c829111020a2c100841b02ae1c0c12c819905ca0d7424e8d9f086a2e5c01284d90caa102c2df823909d206040eb83bf08863054018803d0cda2ddc0ff444396f62d745d6808b17dd10d61648b9d1ab6334433b8d2a840b021414882050d32195421a9053066510d60428a33004a0a2c0428067018216fc71b823908650816033808501820a2c102812b0caa108c20f8157195e12bc7d4904286bb02c401240c186ba050c1ae828b00ce46342698fc701810d761488067086a0d747bd831a886b10d4058831a886b0a441aec35720a102d6250849f1b8d021605a80850522019c23f9051050612bc20f80230ca902be5d88b4f015e2d721abc435122e0d8c1ab835d173102d60428143016909665cf8b52816b021411e80671ef60c6c14582f31bb208dc14885bf0036378c6ef876b04b210cc34c8655083e3ca41998ec900e60ec406e875f0e6202d48a18a8b0ea2280c59b44338bba12f456584fc84b3096425984b1012a17f423a84a122463a847a08540849b2a8c55b8c7a815f2d5c5d3865716a502167a5899100ce0214223843b0522377c3b5828b063609cc1798b671bc62d841648b9d1a8232646958cd10e661f7c3f2824d182502161488ddf0ed6019c042824320a23dec18d82f3015e2362042c2911bbe0a2c2198084886b245c057c0af06b20d445d640af973a0d7c6b6408586360b945b38b61059202bc04287e508861f62219c54300cd021600c8084818316c42d58435018210ca46cc31b05ca19cc7028c7f11b20b22042cb9b1a5234fc60b8cf9038e0212057cf51124102ae88e8db505c5019e03380af052202ac2408a3b048902ae0558066815f019c4928457015e3b6c00e848514762622497c31b004625f2492d0bd00cd245e5c0891706a60d545d7491797520d6c6c148bf890a121c18d409b9e563e52033c067013611f462147798b7e11f478a409b96ea026a367c4a7095d117e2b7856b13aa30d2203c56f08bd026e04d840702570a44828409b922e008c04d812b06970cd41a5412b80ce101c14580b1048616bc2d98bc1117d026e03384070516245c14886cf0ed60bfc139843b07fe090c05b812b003a24bc0ad89250136450c3bc8ecd093a0382497c5b30b5e22fc8238bbf1dd524963f2892513c617aa3bcc77902ca2a2a492c7470dae1d0c38e89251f7e183c49e4925926a24dc4928d89125d1b3e48b831900cd078636781e119f52e7e64e835519312e5e67b8d2502ca2e5201bc5b5006d245e5cb8067016211f448b4b97880e0a44033828b08fa311c6244b73972e084a133d0f704cd101e03389f9080e44745b9894296eb27e403344078046019c23e80b1080d2dce03385bf151f153478e49439b6a2e7a1cec39d16e123a60ee82128ecf224444c848b11591d4e3078a8e880f23a4203413f96ea0cfc5b9406780ce04fc00a80130076447405b806d00d608347bb413f80ce00441728015187e004c00b9001007644741488243078601b4035809308ae1254828876b02ae3b34683813f1842350c5ef8752827f34b4694833d1a5d019e09f87670522115c277904500cd1d9e09f87670ade3d54461845700cd230e64785f08ecf04fc277c5470b1904fe2778457027e12547a5876b223a321c12444ef827e1112208c41112850e7668b83491a3504fe09f839d118608f434c8c4b1b6613bc8228766989704fc1ce84570695230e877813e873b0a448774005800a14fa124c41d0fc904fe4618249047a13bc09f839d21f2370c179439d8ada152425d85bf073913be24a84570ed6335c645914301da006c610424984920bdc2b68549097616fc7a9839d89de0e747c64249992e312c46184950ed62ebc17b8d5505ca08ac7a989f11c6e09240b78d32992f115c461c2910be23e247dd85ab0522427c64b8b9f0d223d4c2a688c2992f0a4417b4b819ade35ac1b08b9a96cf38dc6ec82f291b323645c08b6702d633b246ccd0f11b23382648cba50fc9323e2d78bc8853f33446608c19053e2e725bbc07d1bf10a261448b76990f2ebc683910502ea38dc6a14c819c6e37641774c7d8c1e45824bfc60f0c1225fa144cd29068634b2124cd55193e34cc1248288989727c40624c498caa1a62458c083024519564588654983f00840118244982b30541aa83611831))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec47c419f8a22291a08ac0d5016302c47a586090bca0a5c45086ef19e502c601284510162248a06acf4b123a2e9406a80250c12045421f90ab022a182406a80251e96228421d883103fa21e208acf4b0c12416c1ae81150c1e2a4a08ac5eb0e861c7408a819f14c50d7606a80250c12279c7a5905b0bd61d0c38e81290dea179403380b702b6027c5f5835d0896110a1aec35d14fd035682d8f4b0bca035414b868d09020bc422e850f1c0619fa22ed0bd087612047a585eb0e8642cc0bdc7050dea1c74304812908ba05ec542832512e91a362f282971e961824450870101661a0655f8c5083ab2bf45828165155103562f28475052e1a0406a82f105ee075479246818bca0a5c7a580b30d02143c34646a99466377a34cc01d0d1f008476d468d98f2183c3764681893a19fe2a38ddf16a2163229fc5e500ce089c29f466b8e5a085a078c5bb01e118561148aab05650136040804c8883224c22088688c0b182471445cd87f23ff434087c08b8701d435542678bc2099a2a0c47d095e12cc2238a1487570eac25745298fce20646c2884289e30a5c67944498aae3f1a21cc5c90e9640d213fc27f1309101e21c827f050a20021b9c5e511650c660e482e90d1d0c460128f4e857701c433f42b99ed241a215ac20f0b210a1e5eb886881570a1c42b40678c12134c0338f4b0c1221e40558ba5119e00943048831089618240fe82b50a7e42320fec15b114e1f2c3ff814b096e04cc02385b1201a2ffc18e802f003a0dca08ac9cb0bd6365c09440ab8c2218245ac8af511922f145b68f4f1436258c05585470266150c51083071f161c6c39187250e4e1b8c346902703520dec0c685410ad6156c26d8a348157246c294851f0a4a389415d8a9280cf02ac10d85af057211240fe811510820c4430585bf00ce246445443118c16173430282c1113e22a44f289d913ba1b4c1ef83070c2a105425b831d13de151c20341fd85720c6405585b306220b6c14c90d703fa26dc18a8457092a3512224c8ad05733d2c08a844909be182427885c3087e0ae428f835d110d178e3078a7713961cd215cc2b9083913c63078af71c81112622484df8c12134e5e587e68893170c4678609123610fc2f587430e3a04a41aec9cb10f1067e5f9896a822b02ac08a80250b6a1e5208acf4b015616cc2d7835d1e9e04547c7819f09a630d21aec9f91e9d0c46833802482ff05fc0be816716f1052608584f0825329cc5388733125902ae0558129115a0ae47f041298e06090c055809f21be009411f812904e618240a442b9897a30d488081968293170c21f87e7110e05244ed82b913d90526450851f0292272c52c42b98a3e272a0fec2db053208440fa89b721ae34ea09ec51f0a2e2512055c243015602c415c8021013e07f40128013027a0de421d835c827b16fc48c85c3047e09cc012850f06f210ec09e85ea83fb090c05882b9033f0b6c00c82990026056c0cf89b721ae33c46898b8502ca1f920cfc69102b60a6416d81fd19e2344c6088b8502ca1a64879819f21f234da15cc6a9048507f633581ff03fa182418382b883fb19ac4df81fd089207fa055c2430622437c01287030026008405580250bc616fc2a38ff70e62137a399cbf312dd1cc62a3853721f21642055c379087602ac1ae413d8e861bd409e4703a1be14ee465802489bf14ec1ba43118bc616fc38190df004a0c441e141f589be07d2381c4bb1fed1ad64848613123d1aa601083c28d33237c30888e68d2327ec881467f80d610d20dfc1bf016d19de25e89d089bf1d3451b874d09bd14ee89a853b0a81195e5e780248b63174c0a585091e422fca29fc0210046090a28ec6a90e3a24fa26fc1f312c1134e89c8e008157183c055431986320f0a251d0532309110e0099104827b183c09e443584260bca1aec35d113d10ce86484de884708e445441b5836a26d21dfcbe3152a000a1aec82f1082088c4178877114a224444285d3096e0f7c7c241bf803206fa133c26705650cbe0a7853e857715bc25e901a856b16bc1968bcc85430ac415a82e0853f2e546ad83551ac109267aa858c848b216c4f9886084830d6c1b08d588477146428388a2847322942ae88ac825701d453c411b8256046c6ab83531ab904ae6af812b1ac107f650781fd058226ec4fe420597560d847dc8ba283c32e546b083491abd06d60da81e114dd07fe51189c505760afc4dc41e186020c1452f41b586060c1452a416f8a9636a209ed00907f2220a095c33d1ab5046e1a383411ab104562a3851d0a7902ae804888f1146220c224889c80cf1f243b38899105e2214150884080630e242514025804a30fc00a801300760a2c05b806d00d6024c7bb4025822a019c01282f1149e046c17b803105e2077410980911db6007c055411b827a274a08ac105004a0bdc08d820900ce00941788bc90b6a16bc1138dc30d2230d408a411b804a0bdc0da80250482046c033801b1c6e3e1c0b78673049204ac8a141b58236009411d8bc88237009417b81b5138600941228db500ce3e1c00c816f1416150c4d1802505ca1dac18d811b05920a7a0dac025128505be01282f082c735f46228bb2825704ac4d5414382320b8a095cb3702de2a2a08dce3702c504561048dc706660452012c991004900c605a8f94804b00c401285bf01e315247f740c192fe) (q (ReplayFast.packedGroup 6 0x10e469e84d3015609cc28081350a8e144c13e82f709020e0c7f7820d1b8e16940a78419095d09f633c827d158e210213ec27d096e149657b88a48a2727e42694501887202ac3f244f196d63f2c67744d3815610e48a844878c1a2012239c473128a183448844738c16184c48a443f887e13c4472443f826604dc47a44398bb640aa1f1c7d7060e1f62173c2e70f9a04d43f4438588a6374a1c1c2d305e10dce25e85770a0219dc1e6878e85f7021c2b28d0083fb07f452b41ab896e06aa055c0ab020a4262173c13720f10b8e25f894a85c309cc4f84287957e182c37642858596404213fc13d04fe147c57a427f827a152c02a91091fdd09e61708dd71f29087e25e845e83d7053c2c6417b8a9636ac29e8ead00a61dc209ec05700aa279c63e405780ae179c02b84bf02f604f4058417b80aa17940f5817b04f107ae56c8057880e015a0f1cdf705e1050e19883cd1f29015e02b80550b7a36640a1417b8a9637140bd82cf03c601bc21f41e3859e152c166814f070905ee2438f150b524244159820d01a6152c6e2814f070a372202bc055028617940bd848700ae15646e280f51b3605340f5811303c6038c1c182f283d71c1c8768e3482f7015422e817b03d605ec4d941eb843e1d0c192897e83c7046417181e303d63cfa0bdc055028612fc141903108760a1413f821f02f61d0a10fc6090bd6172410f8958850b015c77d82191de909fe02a8143050610ec4c585eb0e8612fc0bdc283087615446e29031090e179473e91010b5209e46eb84890bca0a5c1439093041a1494727817a84f30a5c5334143828610ec85e805483a3433c1664143897e04a40a186090c1e27d406a85e2828717945dd84bf0253051405840558c12134c2f281431e9e01542df818f0251064651a891517e6258a02ac055028628e202ac19102521a5c094819103a201540a185e5145a287c4c986090c222f141f089150e7628d20e8c54b0ade16440d9818e8287050c4c88128833f115c14141438286067a0a6c55908fe17fc2d485a50299050e0a18c7c80ab156423c83871362169c2d2847108e607440898055029d050e094847f1e2a3bd42d485a50ae6053477d81432061087e09b8f0a833f31f40c8c60910322bdc453819f106105e63608dfc829b064c77b87151e6e0b32094c4bf0252182443c41298252053428b8512829b04a42f28f4f02521794033812d0a8e2944308860915ea2f1450f89c1060e132c38d872515ee1c9c33e8191146904a6094851f083a182414241298c12134c094853b02f104a60948c7d00ce008c304821f025a151c57b88a7096e3c8c0a6871b0e4e09e449681918296064426d4279860e019c0ad801b0ffe1f9c45387cb008e052c604421f8c1220c20bcc1790cfe087c0bc8734843f019c10f856f1dea051210fc17904f2087c0bc8067025a09fc10e82e70c12298a13fc60913b5087e0bc8609133505e630881790a2e09fc0bc8067027b04f40a2417985f6260c17d860900ce04b41b981450bca2f147a7821f043a05e41738a3486e73a5c17dc60906e61824340806705f603540a242fb80ce04b42f2814508720f8c4ef821d05ce29cc0bc82fa8d03019c0a285e502a23cc2055c60901550fde18383f68cff18445fc406780ce43fa10fc6090bca28147a7821f05ce2bdc51a45138c2209fa142caf7123509fe2f2851315ee1caa13cc27f050a09e447f432f8a8e01c40f1832e8b63156c77a4599826e011c600406780ce02c488e90988b1f21c443f830110c109165ec824484ff09fc47740678162019c3a94529826e110a292c475093a12bc24d807680cf019c05882731f79019e0588273080e17946da80668a3312dc2d844db8a12136a288c27718510fa619683e88957022c45e44418a32137221fc297212504f6304813c887329d41f1c22b060e132c39286a50a490bee1f182fb026a1f9a17dc21f05f60b9c1838af714e50f8e11589070d26283409a83071fa50a1e17990eb05ed017602e8715071504f648d813d034b15bc77a413d827a0692058c0b10253054463e40d58b7a2a3a058c609087204a42888f4b0162447406a8adf050e1ffc192874307c61c94352822d0b3211742f543e38996131417f859707c617ac201c8cb08810a1e7a580b1223a10e430480d508fa04a42888adf0ffe0c943a182870e4a1a9411682350b32027c2f5843b080610fc2558603204614a221fcf7b08810a1e56f84c50b2e17ac21d8c2682531824058911d1e9610e406a847d0b7a179478a8f3081ab21e406a88190a222b7c3ff83250e8604a439286a5045a16642f58287215610fa06ac81910f22b7c28880d50a4a1a843908129899604a4183892c8a4b2afc11a41299f160c1c0948af7174103564b788b9060e02847e940b181aa02c457b8ad901aa02c47a58af70c1206965498525127506360c681a50b1d14fe29f8517218d14fe471852512ed13c609a894e816302c45d2435d9efa3f12058c0b106b910e63048f4b11410d76304835d0872279c466443986ba3d2c30485e508721bbc2784439935a27b44bd843908bb10ec85e435d9e9618242f2835d00ce14fc05b801911421ffc099887919f60c1c4688443808e30121aec6091e96179414b80b311421bbc34041fd860e0c0c5224115860e132a06acf4b123a03547a58609022a24ec4a08903033e) (ReplayFast.packedGroup 6 0x2bf473e404f815a02ac8a48145016210e473e80ad15be26a4114804f05a606548a482cb048e2c6c58282bb03a6049435b8e271fbe05840ea84a3161d049656f82cb16360a7417282470c120b12056c04f22923eec05685bf0b76143c08ec14515fa02fe2208986815b10e42ff82cb009e26a411482d3015a02fc15c85ad20460a2c21c819522923eec2a4852f0a6604740a282bb01ba11c424d82f3230a060208ec2cb22b22dcc17940bf935208a402782d3015a408c16585e104e202fc08e8fb3024a14c42db825708562662092c4390bfd04764d4822908720f9c29885fe815b0b2c11482670509013e25e85df087226a48a482cb01560ef4056804f023a17e42dd814501620bcc0d783ac823b45242ef84bd015a013c21c80ab024a051473e80b0815b08a42df828b169a36742db404f87ca12f42ef843913520654114914920460b2c7dd82bb02f62f943b5811d0bfe0374297842309ee0fa419580ad009d04767dd914902f62f9447981b50ed60cec0a282cb057612f421c89a905ca02ac2de8af1075602cc009842301ca2a74571825d023a2b5a1d5c5bd158619e417981af01ed06d685c841882f70b2c811914905760f9406e82cb22920aec1de83e5097a177c21c89a9032a08a47dd82f3035e084c76d8541095e007c010817b142a0f0c85583ab036a2c842db404f80ee013c07b43bd935206548a482cb077a10d2220c41912aa42e44a843bd935214cc1f28439032a452403589a920460b2c7b785ff0b7a16ec0a280dd00de01ac17981af230a03dc01083bc87cb12f42ef89a90452452481182cb1f7645641f28441070e14e43c8846f1e7216dc082814500ce19e40598ac315921c0420c4441a04611048ac8603087212ba220c5df045212f41f29159087226a48a482cb1f763ce42db8b4d0bf2051405982f3035e0eb4033867915862b34567800308320e444b4443988ea10e42fe85fb1fdd108e2ef9107065a3e6a0c0c42303021f9221cc2cb2046452415d80dc883324e44aa897886e30dc40128807082345cc055881e86e30dc405582eb121107a623f8f1282af12e42eb904702ae01d40f483311f610f0614680ae87530b0427142b984520ae430a43738a8e064c10481bc865312f42b58db31f010c3e09a905f0d0e1a7c38c90490b3a3dd212fc80104be1f3a149c2930bb60a6a171c083007105860e381611fbd0b86055869121ad0b6617188ed131e04c44af41f183e211ca15ac96d207a2672155c48114750a7e09b8ea48533142425b84e684cb0ecc1c7874484830cf4194423d8556038a11bce090d92104c1e08b631fe9082e01a8e07010633220f8c20b03e21fb20bfc07102fd07c60fb81f10ff5082e0f981f110a5067e449860b111d05fe035821682370a7c1208b9306a62e3a075c8fb11f902be0128299015e175c08d80af004a0a642eb80eb046e16fc6c78a0081d702bc075817f004a432a0bfc5b308bd03ae1218025053202bc01085d701d6004c32a811b866201d40ab837281d7009457b83a8815f009414c817f08a616fc08d8335002a02bc0cf818f06361954075417f8236008c08d8015004a0d5c8ba414186c20d1c5c8411b815e1de4057811b02fe03ac057819f004a16fc0c7831b1e2a17f40a0865482ff03ac057817f015e154c0cf89c30636092432a417f8aa6004401d820b0381046e7e58dde81d700948ba40af81d6067c05780250532008445f85bf0bfe22fc067831b074a03da057c0eb0236009414c913d02b60c3c009801100760ad405b806b08f602ba075c0eb0046067c86080eb002e0094010817f0636056c11e8b611386084211ec7d90fb61f843ef84410fc505fe01280cf053103ae075811b866a430400a865481d708f40128411016e05fc008803b200201b403582d901b6099408d80eb0c95099613282e082ff05fc11e4411802605fe19a815b0caa05fa187c02504222d84239417f804a16fc18781bf1e2212a435a826505b62d84733818102fe0dc43008a1882ff05fc6b1430f8422104211ec23d061e00541ab8025075110168098404861f00941878298847b009414c823d0832372c2d58025096617f423a84390032070221cc1d90cd5106611e80250422004c19a815b00c210465b086b4861f42b4121419f8ada009414c85bf1e9608f406785490976067c7c642e197c21ee215ac01101ed0a0643488a7063e224a11ccd170782347a0b1c5bf1219050619b8f55056902ae1708163028202ac1408fbb047103ae1df8a91067a03ac65880eb17d230e2169cf691ba20ac20a0c1411e9508e65a1889e82c742640b182731e3234f20b1c16308723eec4568fdb1fc1058e0b1843916d23eec8a8416384e6058c2a182d3061e3eec11c430fa062128424f909285a7058c2a180b31f7619e421c841905a316ec0cfc47f0bdd058e7dd82730872058c8a8819f04730bdc1068058833f0c3c0cf4163887216ec23e8c411f7609cc17882d105a6232c20888a910ce149c26990531b42461419b823902c5134e13982f6887310e40558280887302ac7dd889e88331b5420c89bd000510664c0804714d2299202cc7fd10ee02cc33c80590ed21f22102c2051af50e0e46b89ad014229c213ec273179102ae13989f1015507ae2a381ea829f028449540ab829e02ac21c8816829f134c21c80ab029e1f942848524829f))) (q (ReplayFast.packedGroup 6 0xa458083b9076a0ecc6918d171a3210a42178534805302a460380291a3a05e45b88d1b012234341429164839700a40048abb142902a6663817916e200241c48d1b02aa188431286290c5a199437884c71976072c1c683910151072e1c48d1b00f201ac02583d507660eaa0bcc0090712346c03c806b011e301c66381cb1a2a0e5412d80e501d232ec15d80dd1a3211641d981790f25096e0478c071a36072c68a8395012634341c480790f3e18cc378828507b5072e0e58d170126343400483891a3601bc580836b13ee0cc42148d2109d2161c19141cb805234740e582c48277023c6038cc700f201ac025813b01ca03a422c824181ba32ea0e5ccc7011e301c68d8395134a1bac3628ee300c7004c63140298012346c03c80291a2e018c60381cb01263434663825b1a2a0e54690858704821bac37486cd0db618b42f4813b08163882191c59310c9096e00b81ca84ab102c2f441cb801200a468b8063198e301c5b88d1b076a0e2403c83e70cc61bac1ea84c7071a0e440b7ccbb015302a468c413b80f201ac02583bb0755018e1c4808f01222dc468683c31a3600a468b83b5071201e431486f100c60f6204ac40b08420c8c64a4063812234341428d1a805300241c48d1b0dca107c68a8d210052301c047809116e205a46868edf0b0e189c09d872f1a3244d426c8adf0a5900a603780091a421b9468a841f0712346c03c8395005234340498b710832013c6918063226a3464892857d1b41013e1dc804e80c7345468d8395008a00241c48079160213a403186391a31018e0b7846880530024022806f083e07b4198836d0129002668f80631a2e00246038cc7007a00b468d83b7071201e40808029095638541f38b7101260a1468640298396346c1db838904aa2dc40498d0d039207146898d0b00521bac37486cd0db614e468c82fd0722446412d837d082632ec22c8c95055a14aa12ac1011a360edc1c4807900de0f9c375870f07aa0f641c683911a320e2c22c8b6e8397346c1db838900f2072c68c82fd072209520e5cd23039634340498b71198e00b41c48d1b07ca0fa43a0841987ce1baa1f4c1cb1a1a331c080809316e2346c1db838900f201bc2b083e70dd61c3c1ea8493071a11641c543e78712388c2ea43e5998e348c01e8d1b071212ac1e2c57f1a41072e01e802d1a360e240e585830956331a004c0091a3d0eb6169801d1a290b4e13286e90db617ca142c5871a4100260488d0d1a360edc1c48009011e0b4a088c40b21ed018e68f83ad022234640318c0701220a12031cd1f075a044468c806316e2024c142cd0d039607141428d2280c7044468c80631a360edc1c480791602331c1e2861f0c4a18a438686650de20f541ec838d1b3e116424884930816158489a8d2309d211bc88b80e919750f161c485d48223346c1db8389077a1bac3748e230db618b40888d0d0122024c60385d516e1044668d81c9038a344c68583c5180e0e447708cdd02220f5e0118d1482231e4c3cf845908b603940888cba878b0e240478b71078718f469043bd8712346c03c83d50722301c04880091a190eb668d8d1f076e0e240008c07011e0244686800905a72dc41c48079224100a61c480091a35000668d8d1f076e0e2403c806f007a000464a8029021618d431f86e70e2e0f541c683950722345468c8d9f08b21244205840f01a33bac68e40018002331a004cee51a41000601e8d1b1a3e0edc068840b05a61b040048001075a34641c8837e875b009c5b88e0f1b650b4e1c48d1b00f2187c37383d5072a0e4468a8d191b660dac01a8b7081a3347c080803d1a360edc1c4807901a218d484286e708b20f541c6839105a503461c4802716e2383c068878c87570aec68c43899a3634841b08353058a2dc2169cd9f1a310b2e0768def1dad0b1600b8d1485870d8c69042bb81ca03a47fd8cba850b14e4685426795a617fa12bc0ab00ae410210cc5d70bba115a106cc5f169e059463641d580222d820dac4c9032b1bec615418185163ef20bdc0ab104a1f6c056827b004a212a0b0c0831be50496010831b074a3b6a06cc9ff10b502b63ed82771019016645d8218809f15fc1eb4033935208a48a480ab009e151c0828be5028a00cc29c80d902c2016481880b080b3013c06c89a920460b2c2a380330a7208a40b080ad229204145f281450afa3eec17280bf024a016452880b30cf23182092caf30bfe119c0c7838a80b30a74123812500b105866eb8dc70b2104960eb83c51cbe181c874405983ae0a741238afb0bfe119c7d98c9302120b0c35e86bf00b20ee4681405983ae08a42b3805909b244d41698fea81b302b4019902300e60e2406e40ad8066013c81182cb01a637241e48f9480b3075c2b485670c0e136467e82d309c2338a019c04f20460b2c01980d300b215c46e44059809e00cc2a389c6806726a4114804f0ad60b4c8a4810517ca05142a3902305963eec14e80ab048e01642d285ab0a6e00cc2ff827105723ecc205845908ee26c423280b3016202fc33c8c5318c2317472f86bb092d0166027854720460b2c29e857100b203646e44059809e15ac16580ad009e0b2c811822905a63ecc13885a317ca04142a391491f7602ac0a28a51031e02c402c40ad841a0bca027c04f051645a2027c439124e02b456f8439229202ac0a280b1009e) (q (ReplayFast.packedGroup 6 0x12e0258cbb013a331c0aa86250cca131c064404b80960134258404b804201340258603116a3c6c059801f1b69013e1e28d22809b044468d804d02de004c5b880a9076e0ecc68f904d1a310136026800100262dc400c8c0700f605bc19d8369006a346c6908d150c52388c06886f100f2013c1ed8d0d1a4615f4866404d8032301c0b7801316e2066468d804d06760da455c83951a2901360268d191a3605bc0098b71209a347c1db8120809b346c0cc801316e200646038093009905e658081b882df345c68d801316e20ed4090c0a90223008468a40a981a2381c72c874480970324072804b1a2a004c5b88cc71a3602a4081c07b0baa040c3128d1f0cca23c2054c48109663e54372839c80cb346c5b8835f073a109468e404b809601f4663404b8096325400980e516e2331c03283208097012c68e80e51c8e347c0098b71198e040408f80658152198a025c04b013a32ec1ac85d50c4a19942638cc6809703940258d17067e0484086809c8097331c0888c9501ca01941c6804b0c62199408f810101fe347c68984311815019666380e50242012c31586310d82199408f80650202347c7cf918b1a3104861ca8d1a8223039408886310f3e346a088c0e50cca0c84663410d8baa01ec75a41038116175431086250c5a19940258f47098e0e340b740db81164482068c3950193006460340a99c463924690409d80262dc204ac1690fc9024e1b08d20811f0204672804a80f30e5431786dd0dd61ddc30e819d1a46342c29c8f2f1a31018e1ca83088013005c68a8cbb18c6039c723800906760db468d823901160254014c011180d002601d800180c6301c0478b71004e024468680291a3e331c0808d1b00020edc004838900f201ac04e8d0b012606640d88b7f05c60c6430f86250c52344c33286f1047a048c3a08cbb03de1c4204ec02702020edc02081c50c8e1ae425586651c46048c0fb82e28127018c603808f16e2009c0488d0d0052347c66381011a360edc00485b30b5e16d403c806d1602065c46282a91976344c01f869480c700a468f8d1b076e0e2403c806307aa1ba4316804b198e000403580e501d20902031c0011a3601bc1c683910716346202cce3d1d8d000622c800100b232ec0318c0701d2331a031c45900b232ec00080a9198d016600080e51a3600a468f83b7001201ac33980db1a260abc0868d0b00b2301c047809116e23434663864705d2199445840598012000407286731a2601ac06d82af1a1600a468f810d1a360edc03c80591a1a024c5b8802707ce45fa02cc0090002039403580db055e342c02086731a26073c0148d1f021a07b40ce805916e2018c66340599a3600a468f83b7071201e401780270c2e19b45bf839507ad00066638059180e346c0148d1f076e00241c4807900d604040008d131eb2325404a8d15013a124438b8667023d02760148d1f00de102c209840f01a2345a04ac39521121e7a000c0291a3e040402c8c0700f2047c0148d1f0202346c01e83b7071201e432f86670e1a1bc424983d50c0e0e446918d190a72073c0008635005a345a02ccd1b0052347c1db800900f201ac047809116e234346638027020201647ac8d1305d20724090865f0e1a1c44248811119750166663808f00f2325419086631c460252014c009071201e40148cc702f2040c68a809d16e2082c3128665023e03246038cc700b232ec054c0e70032318a02cc1031a2a0e2404e8b710416187c36080591a3601ac06e8791015103260818d15071202745b8820b0c3e1b0402c8cc71a3601ac07482bb1976346406e84590f250276663808f180e0274031c0ed00c502760818d151a36023c6038059001200a466381790f3e18ac3298261019219cc50a8c95013a32ea130cd1b011e301c0818d150f3e18c433280931a1a00240148cc702f201e41304059820634540048029198e05e41c48d1b00f2039402c80e5020634540048029198e05e41c4807916e2188c10540598126023c6868c07072a1e7c31886330cca1bc430e8d2300b2098673b8d128207040c12dc01716e105e607f80fd1a26032464a4103998e01ac0178103192a03f404a86250c5219943788cb902f2346415d81cb803a301a0bccd1b07660ef209dc6691975040e0149004815311640e540299a36102c0148d1501522dc4703861f0c4a18a43648e090cca1bc42f48d17086232540bc81031a2632ec084813b198d072e3c98d18827732e413280e50f223462054c40b00f2023c0548c07198e345c2188c9501fa0b2c03140a9805234540478c071a360e5420585e90d961b6c316813a8053102c68d802900ca0ed41d98d171a3210c464a8017198e2dc404a861f0c4a3824332810319721ce465d409596e20e242ea82e3180e02440b440299a36025468e801716e200a46634095802e02540048b71039602a464a41cb9a36331c03c80fd02f2194470686f10cc618ec45b4179998e03f42058009071201e43308103048e32ec79e82e5147d02a61308eae812b331c68980a916e2024c17a80a916e2024c68682e9039203fc04a8c07007a1d5c5bb40a981fe0254603803d081600241c48079004e28fc0aa861f0c4a382431a8665039e0af42638cb9017632ec0728c95055e3b4a04ac38900f2023c0488b711a1a331c17480ff147d00a620f80951a2d002668d80090396) (ReplayFast.packedGroup 6 0x85a045c2e101163e541e68481181e1a641ba408b80de09cc85e8f95079a127c22b85bd1d86281c1b882f7217a002c01d81b70caa0ffc76d4079890202ac13985b91e9217dc6d38427025617c410c85ff1f2a3cac6078a0706e209cc17b8655024a155c829407184e602ac03c807105b6294c17b407180f2120413985f10b5e3d247358071059e0bdc7ca82cd094e024406b8caa80e31204055827900e22f443674079890209cc2f885af1e9201e484782b301a61b3a043c16921a901e613982f100c617c46d385f7084e08647a483370156003403282eb0fa901960f081411aba0d3c5c940638026292202bc07d00fe332a027c5e50156015c13a404d8b72063a025d05504bd00a67c880231f8d003e007860f005100d63fb881102621f7a014c00f14620a6c014402d88fe120403340299a7a00a421f814519e500a656a800f842207d40a280bf1a7a33aa005c2f711d20bc2004cd7118460e4c6c04001998e000468c8d1b006a301c00483ad16e1002601a80288003012c6318cc70002002c603400180020e8c1d08b010bfd000666380631a2a012c6318d1b0116000403983b1078e0f241e58d171a3e0024691833d0202047c07280e7002232ec5b88e071db2036c06e861f0e821164386855d0925000668d8cc700c63454007804b18c60134000840b083e108468b8c95076a0cf474e8db91dad00060268d1b198e003c0258c63009e000468b8d9f1b663e7c22c836d197619a45b84001800200445b840019a36018c68a8e070c4a19941da802d009a331c045804b18c6000403c8077038601947408cba80cb00fc07d80e702c101366638d1b0116018c68a8d1f02020024091801116e20d5406d864e8013018c68a800f0cc6197c711804d1c0e2dc40048d1706da36ca004c65f009a013c0318d150cc6388c7038b710d9a347c663800f009617a404a823700123252027c0631a2a0cec19e8db31a2d013620580631a2a003c3648e090bd2345c20f80c71a3d003e0268c070022013c68f837b001e346a027c065009a301c0258c631a3a0e7c68a83ef1a360d441c6804f197602640438cdd011e399432286c71a421304186408f8096318c0738cc6810f01940268c07010e0e840bc40878096318c0268c0700ca0e7c68a8d1b08120e340278cbb0132012c6318d1d07de0d44008801b16e2337470386210d86190418680a7010304dc47040658096318c0318d150792013c65d804d180e3474008838b16e211641ac8669198d018e02681ca809f013c68f87391a3634740268c07009e347c1e4846d1f4a34540258c6307de018c64a8be7198d018e0278d1f022611b41e480010a563abc11482d704dd013e0268c0706f6346c008800f96e2021c007404d8096318c0058cc6806b012c631800b81da002a007cd1d1a322dc468d83b722ca003c68c83cb009d003e68e8d1b16e20d7c1db80350c521bc41ea838d071611645b88d1d1a360d7c0258c63006a187c704911b192a003c31486f10e1a0edc8b2804d1a2e1034305848e809b0274690400f8096318c087813b198d002e68d800b001e347402680f9068a019468b404d801e34740058d1b1a320e4412d835f0219003e68d800f16e2013468c839101260432026c00f16e2002c05480c9073a331c0818d1a801f005c005cd1b0096318c68a87970f3e2dc431786cd0c86002c19e83511a2e34740688063014a0fac026400b9a3634543cf862f0c861b343cb8b710096318c07e8d1d00160fac1f680630146003c68b80d10099003e3cf862f0d8a1b343158395007a00b404782f90bd21ab4185800f0ba204bc28182211c31018e0258c63012e026464a8cbb1f4643dc12a8d1680171e7c31786430102018c00580a481fb1e7c317864301020fbc732800b00c503e668d8cc70206096a047c3b5011d034620f8d1f018e1924316879f0589023e1ca833d011d03261b48db2818f012c631840b084a457464a40a981520cec1b78b71018e346a054c40b0096318c0548065209a109468f8c950216333c6db86250baa096a054cd1b04b602a4063ccc70096318c07681028153005c1ce406580ca02a412d40659a3e0cec6d980c71b3e116468d840b0096318c1db806502923252063c33b1b66102c1c6839f180e031c64a8065802e0192063c04b18c6042c66786490c5a3fb466340a9867641341618d1c812b102c20990f7192901360268017009a346c5b88087012a0cc403983b11a420d84890809c812b346c5b8808700020cec1b480351a42189431486650de2025404e83b107720ce42bc8d22813b00041ec8ee50afe34340838d22812b12c403cc04b18c6045c0898c95198e32ec0738320809b346c0258c631a2a013403c80f91c8a2dc470380870c4a199404a83b71a3e044c6638e551975025668d8b711c0e18a437882d31a321d141c6849d1b3d01e60268d151a36012c6318001198e022c04e8b711c0e0b4c3128d190cca0f1c6d9913500ee11546908095018e325419080e7197601e43cd84ae812b0b7c56f8094813b012c1b68db3013a32547d18008813b345468d8d19071e012c63180fd1cea00a203cc3cd1d0101360258c631a2a346c68e804d192a025c66384b101fa098c0738cbb02261e6c259404da17a331c68a8d1d0096318c1f7804b18c643dc3de80e71975012e0108d15009a347402583590139)))) (q (q (ReplayFast.packedGroup 6 0x8d405e81950d45029671288670b7202a443088690c16183443288450a8e00947f7804d014a1fbc06a901512320dcc208885b01b2091442f8a8d1069029605488690c1a2114012804d10c2389443381371e9202b440f80a910d218344228025009a182c4328e2510ce21840528863019211f4229840107ba1cec05340c99c4a219c05488690c162194052886310ba18344228025009a02b440f821d0a8e16e47f7886110b603641ef8316815b21a430688451c4a3eec43340a98a9e4302053cc91014e1f64068843b01921f5c05b804d015a1f7c6e585c10bae17642ed87e10fb61f4425b821d087a42f43d740a7976e32442de80d1087603243eb8e7f0fc2029c2428f14814f02dc05687df0152029a068cc9101b6027c05b80d1019e45ea06dcc910006032405687df01b60f8c3ec83f90dfa1a9405b804d045e1f447dd8d7481b7036c0678c9081b72e943f280c9016e034405980db01522eda06dc0b7016602b400f87af0fae01343ef87cd006a00640238c0308a20ffc3ea83030b3103465d287e50b721f9c3058a070fc5032606487e68197156480a40c9974a1f942dc860b031e1f8a063cf490781026e04d8f88816f324404e8d74815b1f9c2a78bb48153154c8bb40a78a8e45dc25f80350f9a0e3402687d907c645ec810829e8147095c5be409d852217dc012409b851a42747a480ae813314845ed405180a2413c04f80cb142100266468c2319b2328c004873680f701ec7a18038812f3f741fa404da2a6025c74c804d102d025e04e880b1032202475b854f1022026c4098099101a025c051880708aa054485e87cf006a05143f48b550f66142422140a395a23f24261409d81462024465809c814b15bc19440a39d32066c40b409d900e20642a7847d1022026c74c8813102e172c25b84c30a0e0f4438d880d012e1c9c18f838509ce20040a587ce81373a6440b85d7205a025c7dd821e8133204474c8817089e201c26187230df61b8c38d87270d4e141c2e584b710160c1c2dc8f87089a09cc3e7860d100a374c40083a90296200c2738f15123212041b987b30b9a1fa41a28ca4812f121c40c4095806604f2049c0d9058e0c7c861408f90921834443408b90ee45343e4408780de01cc0f540858032006c05b4079929223ac46e8137120101c6380893b12f604c44d6403585ce00d2031c60d1141012e14d8268800702ac1398071000620bc7a485f71b4e109c2f885d71062209440f843b104616ac2e0882b063e0f7c02584151b82182c24686f90de620b436b87290dfe105c5ad88290a0e12dc241836506ce0bec273404b85fe0c14180882909a22082001c07100c609cc00187c91e9217dc6d384270be2175c3e587bf0f7210ec3de85ad0b821f1418f804b00f21f0c18284150912122c38387c080f3018c03880030f9209cc2f885ab0096134417f85f70f72175c3e28f490f7e0c7c2e084270f7a369c21d87cb0c1610543e3848b0d620e1c3e0404b80c6000c13980710f9217dc3dc85f10bae1f147a487bf0b56109c3de87cb0f76419437c860b0e421f1c2618b5b0f85000e139800300963d242fb84270be2175c2d5807910b221cc43c886d10d602143058b5b10e90216438850709b901e60f4804b800601c443b847f00ca021c305894d1151000e001804b00e209cc1708fbd1152182c043404b80060e3413985f7084e012c18d80791f7a45d42a98f4904e617c42eb85f7049216547e5865480f3000c02582730be2175c21385f71e920e341b8819f063601e4451889d010a0c7c11d83351ad101e61c683d3187a2f6411d8d6c809709cc2f885ab0bae369c2fb8f4913463a142ab804b010e00540568e6b066a3ef423a84a906e2081424590db04ee1f72001c07104e6000c3fe8f490bee109c2f885d70ffe1fcc3f787f10b561fe483286f90c161c843fd84c316b61fda001c047071a01c413980870c16183400180790fca1f4c7a485f71b4e109c3ed802508761f645dc87ce80f3021c306860b071a01c4031827304ee022c17088171152009413e85b5062a01e43ca889f110a0c1c0478a3305ed023e0478c1900463012047c171030a2ffc00a8b3a81170e3403180ab04e63d242fb85f10bae05ec047802510a20bac04590ca811f0e344098807102a022e18f85150d520cd460d400380e2018c139812d000609dc099808b0be216ac2aa881121e22052001c12d0fca1f8c3e984270be21aa422285ab0f9e02cc17390f118ae000a045c07104e60b8440b8025047e227c2d99066810f01c43f3827b04ee22b413985f71032009442b4079815609cc64040718156137a031c07905c2018c038404b8156012a03cc063090202ac13982f105ee42f40ee8f95023201dc8499185012203dc07a80752156107c1b880210ca901d608c83fa80cb02ac2038817086e20ba031c06f04e6022c2fb803b011609cc03c82f100ea1204735806f200e0194055808b04e617c42eb807905e201d42d780630542057c2fb8f4902d21f5404d865480cb022c13985f10bae01e41788075090239ac21385f70126307c0434063811609cc2f885d700f20bc40558f490bee01d4047806302ba05a407587d5066a0192043c0ab04e60574043408f8902023c257409380de01d42408093042a244c7874093a102412c18d408f811609cc03c82f100e601bc03a90071b5e) (q (ReplayFast.packedGroup 6 0x4072020c8ad22aa22b402088a50c162bdc4544041915a02dc26c8043223a182c45480410b1608240ad81d48083014444f80570086447441788ad016e142430588a90192088c2e585bf0ffa010409988851c320f8478a84751131010e028889f00ba21dc02b88ad0b7e010444283070086182c3e4801b004622a42a3890d01c2007c1df405d915a284c7f04057a2a2284c028889f016e015c3fe81330082221443b830722a2089c456860d10aa010c042808b17920a2c4178af7114a033c0a58bff0046302202bd151115a18340a8885480a3153c8a84043915a16fc2408f151fc10106456860d0a76215201fc06100ae2ff201ec3a5004203da00cc0190c22014401e8019007e0104021813d012a02ac30487850e9204143be405180ba006401e8051025a00f400c8609223a010c3be8135003218243b7405f826a1f8a02ec54f00b9010e02e854f0085017600c86090c1e1eaa021c0430031014609e80438c121e9a01ec0190c121e2200cc03d00321d6201ec60d0ec5006600c800708aa009401e8019000e11540128043009a001c22a8025087616e41cb890d0eaa1bdc3ae40438032001c229875a807b0e5c86940198f5a00642a380fc803300643ba80430ef61eb43b6803d00823dbc23e879d00be1a2c30581a90f5204cc2a787a4808708ac1cb80190eea01740288765007e010c01e85ff121a11f43d086590f39017601e80410b7e17e42de85bb0ef61e743d2805f0d161e1a00cc0510eca00f402080d50a9a1e7402f86b3018a1e0c0a6819300ba24342df8ab30ef600640508ac480bb1e643b2803f008600f43d084610e161974077877b00ba06fc25a84bb025a1e941838398818b014401f803d00820a743c582a3054a1dec15b82230b7e1dfc486828b1d7a0384177801b035a2f7202fc0510eca00fc021803d0cb61c2407784610ef6058c3d04051818a035c86885a501da1dec02f82b709023ef410482730c3603c43c180db00a2027c1978a4300ed03c62a6819303a1031606287a881db03b406bc76d0eea03c43d2805f090200f4020813301ae0bdc13980f50f5207cc28d830f034e1dec343865713221c643ce81150f3103d601f8041139e3c543bd814515da1d2456e82ad0f05035e07887a50eea04cc01e804103da069c343871917e61d8457b8041007a1dd409981ed034e1a0c3578dcd0d0e1c6402f81dd056e120401f80430f52084c28d8091098a3e5407a859b0b3a122415384630f06035c3d0405f8902010c01e804105e607b402f877b0b7e195c3b6879d01f61dd40788e7d0f4a1e6409983070dbe069a07ec60b0f5103ee02f877b01db16fc868405f81da1e0c02f90d10b523bda02fc0ed0f060bc413982f303da00fc021803d00821dd43b681310346017c341859f0436373484787a12166118a076c041007e0bc413987490eda04d407887a481b73c0c3c540c58c161eb2044cadf015617ac60e85971efd020e0268e330191018604180891705001e73f80c5000e102c19a80c5000e102c030801706960292030c0c5000e102c0528061096600ec23a872c818b12cc2fe80fd1e1a374c003840b1b4e03ec0628011005e0a4423e8481016611d484e81e9014e09cc25880171d76448c07680b3009a036c09a8c5b049903f600a80fb800e102c258909d086503e60b3912a81db30943da82c718b6052c08040eb981e02ca065c35d20e5001e0538e7f1b4e0a44026800701da42f400f80eb01961efc050887b06261012003c0f91ba6369c139829101d603ec076812d104a032c19d8145131a1a84394888b000e16c426d40f981d62232076c0fb01f203b407580cb217a369c14882731ba603f2080c509031103f619d804d0f7e2234436888b000e14242c585290fe503ee2a780eb033d03e67f380ca800f22344458509000d03b600e801106f2032a003c04d104a22344458007111d03ae22780ca81cf04d4098896681b7013409a8870819f057c7e181e681973dcc19a8dd31b4e09cc412888d0ba60a44026814b019e032c075885d01da036c00980e681d70adc412815f1f86224c15880ea81db374c41280cf111a052c42e851502b6005c42e8d3300422d1c1a68c66819f369c85e87bf013e0a4402680a1019e21ea075c2c10191039e6348c6b06a2319206ec135060e08c435086a30e4206d2003c14b043a174c25b81351eea1c6c39286a70e4e19f4127825109ca0a640c3810903ae157c0fc80068003052c13b800081b70a2409f8359069a349a06cd11d13410346304840317a902365b080a680ff3034046807f1679032e10e869a8193032c06488330c1a210a064c0a701a220ec421860b107e036441e80c908aa429c22784b102a210cc40d80030fd600bc83b40c981a220ec06c883d0a120294012804d019204d441b8f2317b61c9441c86a51f0e1444147881a81b3034441d8c2d213a013406480a51e9204d441b852117b620e2064c0c9107603462a7883f0c16210a064c0c901972104304884281930134421860d1066114c1c28e7f103620f405384b70a2204d42848f7e817b151c05280bd1e921fcc06487f90492141c18f80a7097e08ac09a814519fd032605e80030b7208ac05285d71cfe2fc421d87f105ce3e5c7f787b0817b02f423e8b40817b12fc05280cb0636154c39f8fcb1e9239ac82190450ca902b605080a9826a) (ReplayFast.packedGroup 6 0x16e42de850f127224a41968ea280832bf40028b0f0b7616e42fc85bf03822b0400780bf00c20e34770403f800a05cc0b68aa0806f00142dd85f90b7e097489c802b837a0512010c16b038e054c36c40058056001401085bb0b7213fc2b7876a8057008401b8e0a800b00dc01080050b7616e401f84ff066a00ac593403f804200142d285f9230240ca01bc005004200dc6d985fb0bf200fc33a84ea807f00842dd85bd063600fa01bc021014a00142dc85bd006e2c9c1a68a3c806f16f401080a5000a16e41b1834f006d00fe01080a5000a16e42de849508ae2c7c1ad8b2e806f115c592402b814a2cac554833d00bd008601580d1004216e42df80650b7616942fc803f1632076403b8037010e142a01fc02b01a200842dc85bf00ca0cec00285a30b520a6c14b82ed15be00cc57487430e8e1a7433d803f04e201247368083006e0ae201fc005018500ae2de80d10b7216fc19d85fb0bf200ac01f829705da2b7c0198ae90e8e19ec02080b304ce012408b84ae809316e42df8297048e01940f685a30b522b6c1389113028e062c05340418b7216fc14b80330e8e19ec3a1869d15be2ba4123802b05da01940f685fb0b4616a40208f93021e2b6c1388147014e020c889818a807f16e42df806515be2c6201bc5fb065638ac81940218b7201ac0378037040e008400085bf0b76014c56f8afc806f16e42df80650b760a6c58c8001014e147c450860d109d00c62dd85b90e9d00160608004804316ec2df910f0289001601b85a3004200142fd85a501ae13f2010c0370062008400285a30b5209b4176909a806f00c40a3824700420b9420581ed0b7200dc176825d007e2c6c5748adb01fe000405380bb006638343a386630cf622c40c5403f8b7201a201bc5b900d22c62018c021006216ec06780d0806316e42df82970b7616fc0d981450b720362010c5bf0b7234f40108037036617ec8548030806f00ac2df85b9052a34f42dd814515e20b6403c90b100e20afc588402b95ce05fa010c5a30b5216e42df802103ba076c025402181ba02ac00285bb0b7216fc0078a4b033200ac05584d9081616e42df833b065a0a6c5588ae5162e2c541da8713064e2c4c365862d00423aac8be40318b7216ec2df802b8ed6455a002c0db0b7616e428780ed01822c6457482ed163603fc2dc804f114a036c2d285f901de0664100803100e6368400281e516663da40d78b05158200ac03e80370abe158c54c403783ae01cc205866d007e0e3438b838b08b2129424b8b30806303b402780ef040206640608b1915d20bb458d80ff01b617ec2d285a90bf2443c1d880051dee00c47b481af160a2b047ce802b03a601f406f803715c218b4074804881df16ec2dc85bf023903b606080db0b7616e42df850f22ad03062dc85bf00c9013e06d8a970b76036c55685a501b617e40ec8005081614140278b330af60f3c1e58b2b07622c9c59482fd01821b2c36d837f072206bc56040c1964e2cac88c85e922be017e00b8b20809f16f406d85b914ea013c28285c500be44444e5405f80be1d0c019827f0e69017e28285f90b4a076400280c1035a2bf430785b90b7e017c76740c18e3a141402785b90b7e03b47678325018103b62dd85bf0aba01c43c0404f8b7216fc055804f027a15744ca40e1817e2b0a06ec1b30b7616fc0a28035155d036e2dc8001036616fc2dd814515be2bf40d985bb0b7e014a06ccaf100a602fa068c5b9000102d62dd85bf011300d457e4061814604a202dc60d1099014e3048070806743fc63e81510a9e016c0198adf015618240308447089600240948071028a02247ca8499093e128405a8e7b1b9237540298ea0811302cc55f8c5e80c3153c1418105015604a202dc0d100c202ac56f805b0c1217ac2e381811342022409a893080c302ac56f805b0a9e182406885eb0b8e25c4030913301b1018609b808880b7153c4674033806643fa00cc0190da100fe00c863e806f006431b40098012009483f8a16801300fc01b80090ca900fe01f828d004a037201fc009006e02ac5de80151d7900de01182250042090a004c009004a008c60f802108d632b2004c0e100c208942df800900de0ccc198841b083e13a4012828d07023d3a004c009006e0b5c1e782d500c20a3401285bf0622164c82190070bfd00de07080250012170c1988333044a16fc25e8aca8013036c800835701b60cc403980c300c20a3406d845706620ec46d99001066a41147e78225004a16fc123827109ea046c1fe805b0272083c2c9876b04b200dc00d8019021200fc00481f103ae1cf463740db9f9e0894070842504e2036c10140e180c20a34012835701bb00540098cac81b708942df8425159613b484d40d788621094256406995be0002030cfcf01ae00ec03783330662018400a806880c308942df8f0700c209a206bc0ab186d034e1838135000603742ce859f09923f241fb40cf827a2ab204cc13501310316305889a816f183444d408b88aa001a042c453000d018621684f480bb053c47b4051926602ac4f48277134d01060698f92800322b47f0916710aa0104026854f113e01440538065000200cc0648e2f0d421c84344805702a21ff202bc54717e6229461a856f031901462a7889f0082013409a87e48003151c020804d105e2bdc452900f014e0a5c00040438a12))) (q (q (ReplayFast.packedGroup 6 0x454308803117f1015e0168031005e019a025c031016200cc3a1869d025a012c02b8609012a267a02bc02d041202e2025c12d005a0604016803115be00cc3a1910d060e1a7438e8095034a3c8c5048e2f132d00c600e802d8c1200c409e80330e861a7405584bf005a02544ad804b00e238bc4a9404b8062041409e402d806204f40828031027a2b7c05580330e860c9402586850e3a12fc0a28071025200b479184cb135e0bfc84590611869012e4bf8031027a2b7c05580330e860c942f2860f020a3b3a018ca390096151c460803115be02ac02b9017064a1812018c4bf0061015e25f8743006600c2025c05500661d0c38e861114722bdc30481908043001c05285fd0042303c025405386020292028c05100a6153c455405388aa029422688a1014e0264449405188aa0294028830110f101460018455014a1134229843b014e21e4449852707a6419461886f905021b841cd804500a2027c76d8abe80a302a476a88a1025a04c422487fe8097195402584af0bfa0144226833b066a241419840518bda000c61b404b889a0cec025404f88aa0294025ce870ca900160028a06809300140c74047800a3fba020c613115500fe14b81e2807b020415a403988f2003a018c611006100de0fe80a4806330bc09e88ce804f00142ff4021800a00f47f74019800a4342007c005001e02dc00c80c5140e28a2007c0050042003c0038031004a006401380a5089a114c413804d10fa029c44490650dfa1a9481a90d10fe90086010886e804f003c7dd80268063003c8528018805f0014778402b8a1a0292011c0051b31002600480ae804300146cc80198032009a00fc3050149006600c800f801e000200ec0051b2900667dd80c5003a008400c8a8700aa2a0200cc021003e007400c800f150600744f4821d000a235453680a102a225cc09b82330d421a8c39086fb0046063c52d4023860e2f1c1fb4019801e008400f801d1506293400e89e9003225cc09b8051126640bc35087210d1204dc02b4021803a003c011401f8032007400789a6803b006402680c5000e1134229808b014a10ec00e89e111a629ac53e821d0006153c5e1830514f500760628007011610ec00e87c1104e225c10e854f0ce2225409b80bc803b001c229887c803300c404e802b0062427400f889b003200dc00e80310056008400180b71392289c4ae907102961464080831d005e11541bb4037a0fe00c200ec03100561154003801d006e00c4015844f0aa611545af4037806242740154031801e24cc01881ed006e25cc0f98ddf150d00de007889b2146003c05b8151145500c600780b7145600c40a88a888063003c46a801f150600ac44d89730c162a1c49981331322232c57b8a5b14da22940238307035500ae012802780b6226a011c54f150d007e007889b0a9e428c00f854f128e0072010c89b0c1a242a00fc54f004a007644d80b7212d00663068a24801f182444d4005801e0054002809f003a16e42de85bf0cf229240074005801e17ec2de85bf01d617e40028019038200742dd85b90b7e038200ec5bd0b7e0074304801f157d00762fd85f9003e007456f8266803f003c2fd8c0e80330044007c019001d00762de85bf016500660028b34801f006400285bb0b72009c26c800f003a1f8c00f8aa1160e2bfc8ad8e131bfe187c01c8523161d007e00780050b7617e42df802b006d007600c801f0042007200fc0050032008a007c019000a003c00f802395fe00fc587401f801e006400f8021830605ac582401f801e006400eca9f007e2aa2007c5bf001e006c011801f0b7605140cc8027003200143f1801d00fe01042fc85fb075e13642dd85b90b7a16fc0188b03157a2c7456781c705920cec01c802100f6189c12380e500ba186402a81fb0c1a0e0a018c58716420564310862d1d8e2b0200ec00516162a8455a8b0900b20562007c019000a16ec2dc85f900621f8c01b8b0b15422bbc57f800f161e06640e08523024e130400e8b08806f006401887e3006e01065538587155100de00c80310fc600dc5818587160900de01385b9003200c43f1803709b216ec8a0866f1bfe18b430f86d90a462cac0208159003a2c8201bcaf90b0e2bf2018c031006e2a740b58aea806f05d44b24031800a2a84577816515fd003e01384d9003200142dd85a50b4616e427c84fd16c21f8c05a8523001e161c5538b0315f2456c6f49140801f16e42dd876b0fc616fc00780050bf617e457780bf014604a428b8539074e01241b48b0c804f006400285bb0b72143c5548b0f16562c140b585890fc5006600285bb0b7217e42df80190a1e3da45548b0f004e2bf40dd8175083a02fa013c0050b7617e42df802a803300c400c804f0b7616fc0a280888033012c01884f315522cac59980270b061f8c001817516322bf45f680230036381401b8b2115822c6c56d839502120062027c031000a17e48af80a506ea008c00e81c0809700c40028b0e806300142fd85f900962c2c027802300362c241d780311569013e027800500962a84577817d0fc5013e002804b0b0a2c2a025c04b009e16042c38b2d09e62c8c1a780a506ea008c00285bb0b7217e42df8af9003a2af40e081a10a7e02fa027c04b03061f8a025caa70b0e17ec2fc87e302ee2a7400d8023075e2a6c5528031872a2b7c01840498b76) (ReplayFast.packedGroup 6 0x24059809500ba016c001801080b72afc3da82bf00e60132004c481181e000c02b801d012a01740418070800f016c00480068083010401d40018136000203cc0bd0001001e003829280ef001c0954073800e2fea006c007001901be00382d880d7001c0ff4065800e2872030c0072195017e816800080bb1154000405b8bb20002029c007118d01460038848809f001c4234049800e213a023c0070f6d00f600388528077001c42b4035800e2142016c007145d00ae003881c8053001c48740218002113c219401ba13a000200bc003000217dc00d8d510042353403b805d1716005c6a440218002008400d8c330669008600085f50037023400d8f951e5a35340108017009d0086046801b1f2a3cb46a68d4900c2354a00dc001011a3e1c00e801b18ee021c04983351a99006e0008f890002006c7c38334803b114c000401b9a9a004c02740199e320002007ce7f0001002e04780078002022c005800702a20142003c00b02a200741688001001e0074003800b0aae135c00d807d010a006401d86ed0166029c1478273013a10ec014815b012204b4135805313ae29840158a40803b000400d803b001e09cc04e800708760074010821d1786014c00f8a5c8043000403e8085003200ec00786ed014e0a3c010809c803b0074005401b803200ec3e3400b803200ec005854f003601443e38001014e00ec007828f04e60274003843b178609ac10e813112ad006e03e8085003200ec005854f0dda02cc00d807300be322200dc00100fa021400c803b001e002c2a786ed01660a3c7a480a3169e055c03083351695002e053803b013a006c0058135007a04c402989770092039a005c01b00fa051404280190166029c005805b00ca3162005c07d028a021400c80b30016317a00dc00100fa003c0a28085003202cc1478273013a006c0238017005a317c3da8c5b01961ec2016c001006a003c03e8085003202cc053828f00b600b40c18e37189d011e03e8085003202cc0538c5500b633ea01ac07d010a006405980a7168a016c5b5401b80020064007828f04e60274003843b00fa01e401e89cd115d0066000800b008e00640458007001e3d24053803b051e09cc04e843b003620b43fd88ab111e087411781310b9e0f7c35280970b420bfc029801f096a21d4268889c8037000400784810116303c00c8f49014e0a3c03e80850a9e420418d8145006a006c67d8b6500d605cc0a18b6719bd011e023854700a300ec0428882807700ec0428c3a807b027403e8085007900ee0008007013a01f43058051003a002c30587ff0002003c053860b000e09cc04e843b026208d435186fb07e60f7c7a48892804f005c01d8c7318ee01bc040833318e9003e000808b00023e2400085f10bb2003c03e80850016000c05980108043275c06989ea801f0aac00c82f105ee077405282dd001e021401080a906360bdc05290530006009c04c83308153029417882f717a61a3c00084d50be10086000808b0041029600090810002000c2a78085001e0c6c7c4800705ee3f2c7ca8f2d004d028e80080a3190a019464140a380c2020464440218002008480a409d80fa013204cc001089a001a03dcb4900f631d204acf8700010246106802d81f200b202dc05b00ce1bb42a78c5a80e3013c19a8b89009e353c0388d4c804b009402c82da811b3e2400040879186000203fc07d00ea0164006407d813a000203ad07f000101b67a4800080b30004063916880af369c000405597e2000201fc51d00a9009e01f8026809f013c035807f1715013e0438b8c807f00fc5c3807b1a8d00fe04080731711005600a82428067000c11a40279a922e2c03e8d4c803700cc2c7401198f20cd463a807f18ed002e005800f81160002005c00f02a2003c2a7800b010a012418d8025028a00d48bd8c5b00ce00cc67d400f810a0094143800b9f2a027c24080f31db6009c005806d00de024417982f70002113414780748017027c002800f1db612040058481181e3b6c176801b1c0a0232007c09f000a009c24080f30226006476d82f303da414c10981db03be011c008803f0116113484f84fb1d8a3cb400780a700ae0164027802b00b6228a02cc4cf0289013e2268059006a1334027405989e2341403d8cfe80af001404f8edb035e151201fc085000a00641798213013e1204079811320a6077c0ed8edb035e009c178825317ea015c2258ec5001e00fc2d58544807f027c079811305e6414c762800f035e016401f85450b66006c121405984e216cc2a240578226115c02c8056804f001c000400b85ee009c04881b7001502160428000805700ac03487e281131834453408780f6354a041c457043217c2040c33d014901fe1a380a480fb0d0c052407b8692029203bc34d014901ce1aa80a480e30d84052406b869e0292034c5150149019e29080a480cb0d4c05240618682029202fc35b0149017619f80a480b7149c052405988b2038a007c46d001d015e24c800e80ab000c271404b8006092a019c4bf048900c632a80a4805b2d140b98c4c80030004304802d0a9e2332016c609114200b401880ab006500c601880d5005900c601680310067006402a403180ae00cc3a1871d15be00c4016804b022a04b400c80668097012c018873480af2e84025c04b0bca287c56f80330e861c7402b812d0096)) (q (ReplayFast.packedGroup 4 0x1d4414400597ca0184002800a800f001c01b402d800e01aa014c0070635009600389de8047001c5384019800e2832005c0070046013400180250016028400f80610052003c21d8019026e01e2014c017011100968bc80028047018c001c02d004a00a400180230051000e001805d050500b657b8060805300a400b801b006900a60308017005210ec00780348053001c18d802500a2007c0028029000e0134028806f00e60062014c0250aa6000c036858d22de15d419880308007001c028801f002e0134014805300ce000a012c061002e2bdc0164017802e0094030854f114100963068be50092005e0128017009a00cc053809f0e3e010c3ff802f0081010e01d8509096e07340228eda802f013405380470046183409a80430e4a1a9400b859f0e461bec027830708ba0fc2023c04d006602843068046806701340538043009a029c09a87250d4a00ca01ec509096e012a013c00700c90096005800780aa232c003401d82b63492004c60d0aba00f42ad84ee800f001c0044003800602b200cc0031da9005e001822c802301d401240098032015c02e8095003a020c0018057003a021c0048011157e013430680728023021c02b801d001202cc02e8027010e015c00e800901660044638809500ba01dc19b807b002d00460438057003a) (ReplayFast.packedGroup 3 0x500022f9400140018002006c0448017000b000402f85af000a004c00a400580020174000800f004212c2000c00700c2001402c80750a9e000400580a7009200d4064803b001200aa005c07f0009001e003800180020012003c00701120184053854f0c1a22842a8800500b201d45fb80c90f9620c4407864d0ffe033401c88da8013002401e40078112002c013854f014e001402c8075005a183401180250032001c01f400b81120184002805900ea00342a78029000a004405380690016007c6ad400b80d2001400880750016052c00e400b800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24308 : (runProg 6 (evenMask 217) (s24308,get4 s24308 0) p24308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h66 h76 h80 h84 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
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
  have good : Claims4 f s24308 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4784 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1210,Z5516,Z1210,Z1210⟩,⟨Z2183,Z6951,Z2183,Z2183⟩,(R u64 Z3219 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z4863 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1405,Z5825,Z1405,Z1405⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7150 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R Z5096 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z6410,Z1723,Z1723⟩,⟨Z2665,Z7556,Z2665,Z2665⟩,Z3732⟩,⟨⟨Z988,(R Z5312 u127 127),Z988,Z988⟩,⟨(R Z1897 u53 53),Z6835,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2885,(R Z7842 u116 116),Z2885,Z2885⟩,Z4411⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z4802 u12 12) u76 76),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u57 Z1244 57),(R Z5616 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2222,(R Z7032 u116 116),Z2222,Z2222⟩,Z3352⟩,⟨⟨Z459,(R (R (R Z4893 u12 12) u76 76) u127 127),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z5986,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2434 112),(R Z7290 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3568⟩,⟨⟨(R Z782 u48 48),(R Z5136 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1787,(R Z6622 u116 116),Z1787,Z1787⟩,⟨Z2682,(R Z7595 u116 116),Z2682,Z2682⟩,Z3780⟩,⟨⟨Z1088,(R Z5389 u127 127),Z1088,Z1088⟩,⟨Z1959,Z6865,Z1959,Z1959⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4824 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1337 u94 94),(R Z5662 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2250,(R Z7072 u80 80),Z2250,Z2250⟩,Z3413⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u76 76),(R Z4965 u127 127),(R (R (R Z540 u67 67) u73 73) u76 76),(R (R (R Z540 u67 67) u73 73) u76 76)⟩,⟨Z1566,(R Z6094 u116 116),Z1566,Z1566⟩,⟨Z2576,(R Z7375 u116 116),Z2576,Z2576⟩,Z3620⟩,⟨⟨(R u66 Z909 66),(R (R Z5186 u84 84) u127 127),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1821,Z6732,Z1821,Z1821⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7710 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3854⟩,⟨⟨(R Z1128 u94 94),Z5429,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4843 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1379,Z5744,Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),Z7094,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5063 u84 84),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R Z1604 u127 127),(R Z6286 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,Z7497,Z2632,Z2632⟩,Z3675⟩,⟨⟨Z971,Z5245,Z971,Z971⟩,⟨Z1837,Z6795,Z1837,Z1837⟩,⟨Z2834,(R (R Z7789 u104 104) u116 116),Z2834,Z2834⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u71 Z1167 71),Z5473,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3060 121),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4788 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1223,Z5537,Z1223,Z1223⟩,⟨Z2188,Z6963,Z2188,Z2188⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z4868 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1415 u12 12),(R Z5837 u127 127),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2401,(R (R Z7165 u104 104) u116 116),Z2401,Z2401⟩,Z3531⟩,⟨⟨(R u7 Z722 7),(R Z5115 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u2 2),Z6502,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2670,(R Z7566 u116 116),Z2670,Z2670⟩,Z3739⟩,⟨⟨Z994,Z5324,Z994,Z994⟩,⟨(R u117 Z1911 117),Z6841,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u64 Z2898 64),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4807 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1274 121),Z5629,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,(R Z7048 u104 104),Z2226,Z2226⟩,Z3359⟩,⟨⟨(R (R Z466 u2 2) u12 12),(R (R Z4901 u12 12) u76 76),(R (R Z466 u2 2) u12 12),(R (R Z466 u2 2) u12 12)⟩,⟨Z1484,(R Z6022 u116 116),Z1484,Z1484⟩,⟨(R u112 Z2481 112),(R Z7297 u80 80),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3574⟩,⟨⟨(R u1 Z817 1),(R Z5151 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z6666 u116 116),Z1791,Z1791⟩,⟨Z2686,Z7608,Z2686,Z2686⟩,Z3789⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5405,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1972 u104 104),(R Z6874 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2953 121),Z4723⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z4828 u12 12) u76 76),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1349,Z5695,Z1349,Z1349⟩,⟨Z2271,(R (R Z7077 u80 80) u104 104),Z2271,Z2271⟩,Z3424⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4989,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1579,Z6134,Z1579,Z1579⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7418 u80 80) u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩,⟨⟨Z924,Z5193,Z924,Z924⟩,⟨Z1825,Z6738,Z1825,Z1825⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7743 u104 104),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3863⟩,⟨⟨(R u7 Z1137 7),Z5435,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6894,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,(R Z5752 u127 127),Z1389,Z1389⟩,⟨Z2332,(R Z7102 u104 104),Z2332,Z2332⟩,Z3489⟩,⟨⟨Z654,(R (R Z5072 u84 84) u127 127),Z654,Z654⟩,⟨Z1614,(R (R Z6342 u80 80) u116 116),Z1614,Z1614⟩,⟨Z2651,Z7506,Z2651,Z2651⟩,Z3690⟩,⟨⟨Z975,Z5266,Z975,Z975⟩,⟨Z1846,Z6803,Z1846,Z1846⟩,⟨(R Z2849 u53 53),(R Z7801 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩,(R Z4177 u84 84)⟩,⟨⟨(R u71 Z1174 71),Z5486,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6927 u104 104),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3091,(R (R Z4768 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z4793 u12 12) u76 76),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R Z1230 u84 84),(R Z5576 u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2198,Z6992,Z2198,Z2198⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4874 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1433,Z5860,Z1433,Z1433⟩,⟨(R Z2423 u48 48),(R Z7199 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3546⟩,⟨⟨(R u71 Z745 71),(R Z5124 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,Z6534,Z1752,Z1752⟩,⟨Z2674,(R Z7586 u116 116),Z2674,Z2674⟩,Z3754⟩,⟨⟨(R Z1049 u53 53),Z5349,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z6849,Z1928,Z1928⟩,(R (R Z2928 u104 104) u128 128),Z4503⟩⟩,⟨⟨⟨Z160,(R (R (R Z4812 u12 12) u76 76) u127 127),Z160,Z160⟩,⟨(R Z1312 u58 58),Z5640,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2233,Z7058,Z2233,Z2233⟩,Z3376⟩,⟨⟨(R u66 Z486 66),(R Z4905 u84 84),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6046,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R Z7302 u80 80) u104 104),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,Z3591⟩,⟨⟨Z875,(R (R Z5164 u84 84) u127 127),Z875,Z875⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6702 u116 116),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u117 Z2752 117),(R (R Z7625 u104 104) u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3822⟩,⟨⟨Z1108,Z5415,Z1108,Z1108⟩,⟨Z1977,(R Z6881 u116 116),Z1977,Z1977⟩,(R u121 Z2961 121),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,(R (R Z4833 u12 12) u76 76),Z287,Z287⟩,⟨Z1365,(R Z5706 u127 127),Z1365,Z1365⟩,⟨(R u112 Z2279 112),Z7085,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3430⟩,⟨⟨Z625,(R Z5020 u127 127),Z625,Z625⟩,⟨Z1584,Z6158,Z1584,Z1584⟩,⟨(R Z2607 u116 116),(R (R Z7466 u80 80) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3649⟩,⟨⟨Z940,Z5206,Z940,Z940⟩,⟨Z1829,Z6748,Z1829,Z1829⟩,⟨(R u126 Z2812 126),(R Z7759 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3875⟩,⟨⟨(R u7 Z1145 7),Z5441,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6898,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4853 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R Z5778 u127 127),Z1393,Z1393⟩,⟨(R Z2342 u125 125),Z7128,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3501⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5080 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6362,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2657,Z7522,Z2657,Z2657⟩,Z3696⟩,⟨⟨Z979,(R Z5284 u127 127),Z979,Z979⟩,⟨(R (R Z1865 u104 104) u116 116),Z6808,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u117 Z2854 117),(R Z7817 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4211⟩,⟨⟨Z1193,(R Z5502 u127 127),Z1193,Z1193⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6936 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z1234 u84 84),(R Z5597 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2216,(R Z7014 u116 116),Z2216,Z2216⟩,Z3326⟩,⟨⟨(R u1 Z392 1),(R (R Z4881 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5872 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2428 112),(R Z7270 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3551⟩,⟨⟨(R u71 Z751 71),(R Z5128 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u66 Z1758 66),(R Z6562 u116 116),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2678,Z7591,Z2678,Z2678⟩,Z3763⟩,⟨⟨Z1076,Z5371,Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6858 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2941 57),Z4547⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4817 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1317,(R Z5651 u127 127),Z1317,Z1317⟩,⟨Z2241,(R Z7063 u104 104),Z2241,Z2241⟩,Z3385⟩,⟨⟨(R Z515 u12 12),(R Z4936 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1554,Z6070,Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z7314,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨(R Z885 u2 2),(R Z5181 u84 84),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6716 u80 80),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u117 Z2761 117),(R Z7683 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3830⟩,⟨⟨Z1121,Z5421,Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R Z6886 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4838 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1372,(R Z5724 u127 127),Z1372,Z1372⟩,⟨Z2295,(R Z7090 u104 104),Z2295,Z2295⟩,Z3451⟩,⟨⟨Z641,Z5054,Z641,Z641⟩,⟨Z1600,Z6194,Z1600,Z1600⟩,⟨Z2613,(R (R Z7488 u80 80) u116 116),Z2613,Z2613⟩,Z3661⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z5221 u127 127),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1833,(R Z6779 u80 80),Z1833,Z1833⟩,⟨(R u126 Z2818 126),(R Z7771 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),Z5462,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u48 48),Z6918,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z3047 121),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z334,(R (R (R Z4858 u12 12) u76 76) u127 127),Z334,Z334⟩,⟨Z1398,(R Z5788 u127 127),Z1398,Z1398⟩,⟨(R u126 Z2382 126),(R Z7135 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3509⟩,⟨⟨Z705,(R (R Z5087 u84 84) u127 127),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z6382 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),Z7542,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3712⟩,⟨⟨Z984,Z5301,Z984,Z984⟩,⟨(R (R Z1870 u104 104) u116 116),Z6815,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u117 Z2864 117),(R Z7828 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4303⟩,⟨⟨Z1201,Z5509,Z1201,Z1201⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6941 u80 80) u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3204 126),(R (R Z4779 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4785 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1212,Z5519,Z1212,Z1212⟩,⟨Z2185,Z6955,Z2185,Z2185⟩,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z4865 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1407,Z5826,Z1407,Z1407⟩,⟨(R u126 Z2391 126),(R Z7153 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3527⟩,⟨⟨(R u7 Z716 7),(R (R Z5101 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z6430 u104 104),Z1724,Z1724⟩,⟨Z2667,(R Z7558 u104 104),Z2667,Z2667⟩,Z3733⟩,⟨⟨Z989,Z5314,Z989,Z989⟩,⟨Z1899,(R Z6837 u116 116),Z1899,Z1899⟩,⟨Z2888,(R (R Z7844 u104 104) u116 116),Z2888,Z2888⟩,Z4415⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z4803 u12 12) u76 76),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u57 Z1248 57),(R Z5624 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,(R Z7036 u116 116),Z2223,Z2223⟩,Z3353⟩,⟨⟨(R (R Z461 u2 2) u12 12),(R (R Z4895 u12 12) u76 76),(R (R Z461 u2 2) u12 12),(R (R Z461 u2 2) u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5990,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2438,(R Z7292 u116 116),Z2438,Z2438⟩,Z3569⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5138 u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1788,(R Z6634 u104 104),Z1788,Z1788⟩,⟨Z2683,Z7596,Z2683,Z2683⟩,Z3782⟩,⟨⟨(R Z1097 u30 30),Z5391,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1960,Z6866,Z1960,Z1960⟩,(R u121 Z2949 121),Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1339 u94 94),Z5670,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2256,(R Z7073 u80 80),Z2256,Z2256⟩,Z3415⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z4966,(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z1574,Z6114,Z1574,Z1574⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7390 u104 104) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R u66 Z910 66),(R Z5190 u84 84),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1822,(R Z6733 u80 80),Z1822,Z1822⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7728 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3859⟩,⟨⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6891,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3019 57),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4844 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1381,(R Z5746 u127 127),Z1381,Z1381⟩,⟨(R Z2321 u61 61),Z7097,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3471⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5067 u84 84),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R Z1605 u127 127),(R Z6294 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2634,Z7498,Z2634,Z2634⟩,Z3677⟩,⟨⟨Z972,(R Z5246 u127 127),Z972,Z972⟩,⟨Z1838,Z6796,Z1838,Z1838⟩,⟨Z2842,(R Z7794 u116 116),Z2842,Z2842⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R u71 Z1169 71),Z5476,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),Z6924,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3069 u127 127),(R (R (R Z4765 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4789 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1224,(R Z5541 u127 127),Z1224,Z1224⟩,⟨Z2189,Z6976,Z2189,Z2189⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4870 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1421,Z5854,Z1421,Z1421⟩,⟨Z2413,(R Z7168 u116 116),Z2413,Z2413⟩,Z3533⟩,⟨⟨(R u7 Z723 7),(R Z5119 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u2 2),(R Z6514 u104 104),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2671,Z7568,Z2671,Z2671⟩,Z3741⟩,⟨⟨Z995,(R Z5326 u127 127),Z995,Z995⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6843 u104 104),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2908,Z4475⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4808 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1288,Z5630,Z1288,Z1288⟩,⟨Z2228,(R Z7051 u116 116),Z2228,Z2228⟩,Z3372⟩,⟨⟨(R u66 Z483 66),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u66 Z483 66),(R u66 Z483 66)⟩,⟨Z1485,Z6030,Z1485,Z1485⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z7298 u80 80),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3579⟩,⟨⟨(R u1 Z823 1),(R Z5155 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z6682 u104 104) u116 116),Z1797,Z1797⟩,⟨Z2689,(R Z7610 u116 116),Z2689,Z2689⟩,Z3792⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5406,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1973 u104 104),(R Z6875 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2955 121),(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z4829 u12 12) u76 76),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨(R u112 Z2273 112),(R Z7078 u80 80),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3425⟩,⟨⟨Z599,(R Z4990 u127 127),Z599,Z599⟩,⟨Z1580,Z6138,Z1580,Z1580⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7442 u80 80) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3644⟩,⟨⟨Z926,Z5195,Z926,Z926⟩,⟨Z1826,Z6741,Z1826,Z1826⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7746 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3864⟩,⟨⟨(R u7 Z1139 7),Z5437,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6895,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4849 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z5753,Z1390,Z1390⟩,⟨Z2334,Z7103,Z2334,Z2334⟩,Z3495⟩,⟨⟨Z657,(R Z5073 u84 84),Z657,Z657⟩,⟨Z1623,Z6350,Z1623,Z1623⟩,⟨Z2652,Z7512,Z2652,Z2652⟩,Z3691⟩,⟨⟨Z976,(R Z5267 u127 127),Z976,Z976⟩,⟨Z1848,(R Z6804 u116 116),Z1848,Z1848⟩,⟨Z2850,(R Z7808 u104 104),Z2850,Z2850⟩,(R Z4179 u84 84)⟩,⟨⟨(R u71 Z1175 71),Z5496,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6928,Z2136,Z2136⟩,(R Z3095 u58 58),(R (R Z4770 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z4794 u12 12) u76 76),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R Z1231 u84 84),(R Z5580 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2207,Z7003,Z2207,Z2207⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5861 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2425 u48 48),Z7212,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3547⟩,⟨⟨(R u71 Z746 71),(R Z5125 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u66 Z1753 66),Z6538,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2675,Z7588,Z2675,Z2675⟩,Z3755⟩,⟨⟨(R u117 Z1058 117),Z5350,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,(R Z6851 u104 104),Z1931,Z1931⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4507⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R (R Z4813 u12 12) u76 76),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5642 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,Z7059,Z2236,Z2236⟩,Z3380⟩,⟨⟨(R (R Z489 u73 73) u76 76),(R Z4915 u84 84),(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6054,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z7303 u80 80),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,Z3595⟩,⟨⟨Z877,(R Z5170 u84 84),Z877,Z877⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6710 u116 116),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u117 Z2755 117),(R Z7628 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3823⟩,⟨⟨Z1114,(R Z5416 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z6883 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R (R Z4835 u12 12) u76 76),Z288,Z288⟩,⟨Z1368,(R Z5707 u127 127),Z1368,Z1368⟩,⟨(R u112 Z2280 112),Z7086,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3441⟩,⟨⟨Z628,Z5021,Z628,Z628⟩,⟨Z1585,(R Z6162 u116 116),Z1585,Z1585⟩,⟨(R Z2608 u116 116),(R (R Z7477 u80 80) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3651⟩,⟨⟨Z942,(R Z5207 u127 127),Z942,Z942⟩,⟨Z1830,(R Z6762 u116 116),Z1830,Z1830⟩,⟨(R u126 Z2813 126),(R (R Z7761 u104 104) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩,⟨⟨(R u7 Z1146 7),(R Z5442 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R Z6899 u116 116),Z2042,Z2042⟩,(R u57 Z3033 57),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4854 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1394,(R Z5782 u127 127),Z1394,Z1394⟩,⟨(R Z2346 u125 125),Z7129,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3503⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5082 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6366,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2658,(R Z7529 u116 116),Z2658,Z2658⟩,Z3707⟩,⟨⟨Z980,Z5290,Z980,Z980⟩,⟨(R Z1866 u104 104),Z6810,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u117 Z2855 117),(R Z7823 u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4243⟩,⟨⟨Z1195,Z5506,Z1195,Z1195⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6937 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3120 u128 128),(R (R Z4775 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z4799 u12 12) u76 76),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1235,(R Z5607 u127 127),Z1235,Z1235⟩,⟨Z2217,(R Z7020 u116 116),Z2217,Z2217⟩,Z3337⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5954,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2429 112),(R Z7281 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3563⟩,⟨⟨(R Z754 u80 80),(R Z5132 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1759 u97 97),(R Z6594 u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2679,(R Z7592 u104 104),Z2679,Z2679⟩,Z3775⟩,⟨⟨Z1077,(R Z5372 u127 127),Z1077,Z1077⟩,⟨(R (R Z1950 u46 46) u54 54),Z6859,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2945 57),Z4579⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4820 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1322,(R Z5652 u127 127),Z1322,Z1322⟩,⟨Z2242,Z7064,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R Z518 u12 12),Z4946,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1557,Z6078,Z1557,Z1557⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3611⟩,⟨⟨(R Z887 u2 2),(R (R Z5182 u84 84) u127 127),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1818,Z6718,Z1818,Z1818⟩,⟨(R u117 Z2764 117),Z7688,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3833⟩,⟨⟨(R Z1124 u94 94),Z5422,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),Z6887,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4839 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,Z5730,Z1373,Z1373⟩,⟨Z2310,Z7091,Z2310,Z2310⟩,Z3456⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5056 u127 127),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1601 u127 127),(R Z6226 u116 116),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2619,Z7490,Z2619,Z2619⟩,Z3663⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z5234 u127 127),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z1834,(R Z6780 u80 80),Z1834,Z1834⟩,⟨Z2825,(R Z7774 u116 116),Z2825,Z2825⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u71 Z1161 71),(R Z5463 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2056 u48 48),Z6919,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z3048 121),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4859 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1399,Z5790,Z1399,Z1399⟩,⟨(R u126 Z2384 126),Z7146,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3512⟩,⟨⟨(R u7 Z707 7),(R Z5088 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z6390,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),(R Z7544 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3713⟩,⟨⟨Z985,(R Z5302 u127 127),Z985,Z985⟩,⟨Z1871,(R Z6816 u116 116),Z1871,Z1871⟩,⟨(R Z2876 u127 127),(R Z7830 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4307⟩,⟨⟨Z1203,Z5511,Z1203,Z1203⟩,⟨Z2164,(R Z6942 u80 80),Z2164,Z2164⟩,(R u126 Z3205 126),(R (R Z4781 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4786 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1217,(R Z5520 u127 127),Z1217,Z1217⟩,⟨Z2186,(R Z6957 u116 116),Z2186,Z2186⟩,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4866 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1409,(R Z5827 u127 127),Z1409,Z1409⟩,⟨(R u126 Z2393 126),(R Z7156 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3528⟩,⟨⟨(R u7 Z719 7),(R Z5102 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z6442 u116 116),Z1726,Z1726⟩,⟨Z2668,(R (R Z7559 u104 104) u116 116),Z2668,Z2668⟩,Z3735⟩,⟨⟨Z990,Z5316,Z990,Z990⟩,⟨(R u117 Z1900 117),Z6839,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u64 Z2895 64),(R (R Z7846 u104 104) u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u66 Z87 66),(R (R Z4804 u12 12) u76 76),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u121 Z1265 121),Z5626,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z7039,Z2224,Z2224⟩,Z3355⟩,⟨⟨(R (R Z462 u2 2) u12 12),(R (R Z4896 u12 12) u76 76),(R (R Z462 u2 2) u12 12),(R (R Z462 u2 2) u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5998,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2440,(R Z7293 u80 80),Z2440,Z2440⟩,Z3570⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5142 u84 84),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1789,Z6638,Z1789,Z1789⟩,⟨Z2684,(R Z7603 u116 116),Z2684,Z2684⟩,Z3783⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5392,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1969,(R Z6867 u116 116),Z1969,Z1969⟩,(R u121 Z2951 121),Z4687⟩⟩,⟨⟨⟨Z247,(R (R Z4826 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1340 u94 94),(R Z5671 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7074 u80 80),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3420⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z4978 u127 127),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨Z1575,Z6122,Z1575,Z1575⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7398 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3635⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R (R Z5191 u84 84) u127 127),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1823,Z6734,Z1823,Z1823⟩,⟨(R (R u117 Z2771 117) u125 125),Z7737,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3861⟩,⟨⟨(R u7 Z1132 7),Z5433,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4846 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,Z5750,Z1384,Z1384⟩,⟨Z2325,Z7099,Z2325,Z2325⟩,Z3472⟩,⟨⟨Z652,(R Z5070 u84 84),Z652,Z652⟩,⟨Z1606,(R Z6310 u80 80),Z1606,Z1606⟩,⟨Z2635,(R Z7499 u116 116),Z2635,Z2635⟩,Z3679⟩,⟨⟨Z973,Z5256,Z973,Z973⟩,⟨Z1839,Z6798,Z1839,Z1839⟩,⟨Z2843,(R Z7798 u104 104),Z2843,Z2843⟩,Z4115⟩,⟨⟨(R u71 Z1171 71),Z5479,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z6925,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3071,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4790 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1228,(R Z5550 u127 127),Z1228,Z1228⟩,⟨Z2194,(R Z6987 u104 104),Z2194,Z2194⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z4871 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1424,Z5855,Z1424,Z1424⟩,⟨Z2420,(R Z7172 u116 116),Z2420,Z2420⟩,Z3534⟩,⟨⟨(R u7 Z725 7),(R Z5121 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1738 u2 2),Z6518,(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨Z2672,Z7578,Z2672,Z2672⟩,Z3750⟩,⟨⟨Z1023,(R Z5339 u127 127),Z1023,Z1023⟩,⟨Z1924,(R Z6846 u116 116),Z1924,Z1924⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4477⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4810 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5631 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2230,Z7054,Z2230,Z2230⟩,Z3373⟩,⟨⟨(R u66 Z484 66),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1487,Z6038,Z1487,Z1487⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z7299 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3585⟩,⟨⟨Z864,(R (R Z5156 u84 84) u127 127),Z864,Z864⟩,⟨Z1799,(R Z6686 u104 104),Z1799,Z1799⟩,⟨Z2691,Z7614,Z2691,Z2691⟩,Z3795⟩,⟨⟨Z1103,(R Z5407 u127 127),Z1103,Z1103⟩,⟨(R Z1974 u104 104),(R (R Z6876 u104 104) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2956 121),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4830 u12 12) u76 76),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1361,Z5700,Z1361,Z1361⟩,⟨(R u112 Z2274 112),Z7082,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3427⟩,⟨⟨Z609,Z5000,Z609,Z609⟩,⟨Z1581,Z6146,Z1581,Z1581⟩,⟨Z2592,(R (R Z7463 u80 80) u104 104),Z2592,Z2592⟩,Z3645⟩,⟨⟨Z935,Z5200,Z935,Z935⟩,⟨Z1827,(R Z6743 u104 104),Z1827,Z1827⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7749 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3866⟩,⟨⟨(R u7 Z1141 7),Z5438,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z6896 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4850 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,Z5766,Z1391,Z1391⟩,⟨Z2336,(R Z7105 u116 116),Z2336,Z2336⟩,Z3498⟩,⟨⟨Z663,(R Z5075 u84 84),Z663,Z663⟩,⟨Z1637,Z6354,Z1637,Z1637⟩,⟨Z2655,Z7518,Z2655,Z2655⟩,Z3692⟩,⟨⟨Z977,Z5271,Z977,Z977⟩,⟨Z1853,Z6805,Z1853,Z1853⟩,⟨(R Z2851 u53 53),(R (R Z7810 u104 104) u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4183 u84 84)⟩,⟨⟨Z1182,(R Z5498 u127 127),Z1182,Z1182⟩,⟨Z2145,(R Z6932 u80 80),Z2145,Z2145⟩,Z3107,(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z4796 u12 12) u76 76),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1232,(R Z5586 u127 127),Z1232,Z1232⟩,⟨Z2210,(R Z7011 u104 104),Z2210,Z2210⟩,Z3317⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4877 u12 12) u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1442 u84 84),Z5866,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2426 u48 48),Z7217,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3548⟩,⟨⟨(R u71 Z748 71),(R (R Z5126 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u66 Z1754 66),Z6542,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2676,Z7589,Z2676,Z2676⟩,Z3756⟩,⟨⟨(R u117 Z1064 117),(R Z5351 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z6854 u116 116),Z1937,Z1937⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),Z4531⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R (R Z4814 u12 12) u76 76),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5646 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2238,Z7060,Z2238,Z2238⟩,Z3382⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),Z6058,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2507,(R Z7304 u80 80),Z2507,Z2507⟩,Z3606⟩,⟨⟨Z879,(R Z5178 u84 84),Z879,Z879⟩,⟨(R (R Z1815 u67 67) u97 97),Z6713,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u117 Z2757 117),(R Z7632 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3824⟩,⟨⟨Z1115,(R Z5417 u127 127),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,(R (R Z4836 u12 12) u76 76),Z289,Z289⟩,⟨Z1369,Z5715,Z1369,Z1369⟩,⟨(R u112 Z2285 112),Z7087,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3443⟩,⟨⟨Z629,Z5034,Z629,Z629⟩,⟨Z1590,Z6166,Z1590,Z1590⟩,⟨(R Z2610 u116 116),(R (R (R Z7481 u80 80) u104 104) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3653⟩,⟨⟨Z943,Z5216,Z943,Z943⟩,⟨Z1831,(R Z6764 u80 80),Z1831,Z1831⟩,⟨(R u126 Z2815 126),(R Z7764 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u7 Z1148 7),(R Z5453 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u48 48),Z6900,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3034 57),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4856 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1395,Z5786,Z1395,Z1395⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7130,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3505⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5085 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6370,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2659,Z7533,Z2659,Z2659⟩,Z3708⟩,⟨⟨Z982,(R Z5291 u127 127),Z982,Z982⟩,⟨(R (R Z1867 u104 104) u116 116),Z6811,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2857,(R Z7824 u104 104),Z2857,Z2857⟩,Z4247⟩,⟨⟨Z1197,(R Z5507 u127 127),Z1197,Z1197⟩,⟨(R Z2160 u58 58),(R Z6938 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R Z3121 u116 116),(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z4800 u12 12) u76 76),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u57 Z1239 57),Z5614,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,Z7026,Z2219,Z2219⟩,Z3339⟩,⟨⟨(R u1 Z398 1),(R (R Z4891 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨(R u112 Z2431 112),(R (R Z7285 u104 104) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3564⟩,⟨⟨(R Z779 u12 12),(R Z5133 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,(R Z6610 u104 104),Z1765,Z1765⟩,⟨Z2680,Z7593,Z2680,Z2680⟩,Z3776⟩,⟨⟨Z1079,Z5376,Z1079,Z1079⟩,⟨Z1955,(R Z6861 u116 116),Z1955,Z1955⟩,(R u57 Z2946 57),Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4821 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1328,Z5657,Z1328,Z1328⟩,⟨Z2244,(R Z7068 u80 80),Z2244,Z2244⟩,Z3388⟩,⟨⟨Z519,Z4952,Z519,Z519⟩,⟨Z1558,(R Z6082 u104 104),Z1558,Z1558⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7351 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3612⟩,⟨⟨(R u66 Z907 66),(R Z5184 u84 84),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨Z1819,(R Z6726 u104 104),Z1819,Z1819⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7695 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3840⟩,⟨⟨(R Z1126 u94 94),Z5425,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4840 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1375,Z5740,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z7092,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3458⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5058 u84 84),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1602 u127 127),Z6238,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2620,Z7491,Z2620,Z2620⟩,Z3665⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5239,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1835,(R (R Z6791 u80 80) u116 116),Z1835,Z1835⟩,⟨Z2830,(R Z7777 u104 104),Z2830,Z2830⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6920,Z2083,Z2083⟩,(R u121 Z3058 121),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4860 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1401,Z5793,Z1401,Z1401⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7147 u104 104),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3515⟩,⟨⟨(R u7 Z710 7),(R Z5089 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z6394 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z7549,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3715⟩,⟨⟨Z986,Z5310,Z986,Z986⟩,⟨Z1893,Z6817,Z1893,Z1893⟩,⟨Z2878,(R Z7832 u116 116),Z2878,Z2878⟩,(R Z4311 u127 127)⟩,⟨⟨Z1205,Z5512,Z1205,Z1205⟩,⟨Z2166,(R (R Z6944 u80 80) u116 116),Z2166,Z2166⟩,(R u126 Z3207 126),(R (R Z4782 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4787 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1222,(R Z5531 u127 127),Z1222,Z1222⟩,⟨Z2187,Z6961,Z2187,Z2187⟩,Z3231⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1412,Z5835,Z1412,Z1412⟩,⟨(R u126 Z2394 126),(R Z7158 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3530⟩,⟨⟨(R u7 Z720 7),(R (R Z5114 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z6450,Z1729,Z1729⟩,⟨Z2669,(R Z7562 u116 116),Z2669,Z2669⟩,Z3737⟩,⟨⟨Z992,Z5321,Z992,Z992⟩,⟨(R u117 Z1905 117),Z6840,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2897,(R (R Z7848 u104 104) u116 116),Z2897,Z2897⟩,Z4427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4805 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1268 121),Z5627,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z7046,Z2225,Z2225⟩,Z3357⟩,⟨⟨(R (R Z464 u2 2) u12 12),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z464 u2 2) u12 12),(R (R Z464 u2 2) u12 12)⟩,⟨(R Z1473 u61 61),(R Z6010 u104 104),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2453 u127 127),(R Z7294 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3572⟩,⟨⟨(R u1 Z814 1),(R Z5146 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z6646 u116 116),Z1790,Z1790⟩,⟨Z2685,Z7605,Z2685,Z2685⟩,Z3784⟩,⟨⟨(R Z1099 u54 54),Z5395,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1971 u104 104),(R Z6872 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2952 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z4827 u12 12) u76 76),Z267,Z267⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨(R u112 Z2269 112),(R Z7075 u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3422⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4986,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1578,Z6130,Z1578,Z1578⟩,⟨(R Z2584 u58 58),(R Z7413 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3641⟩,⟨⟨Z917,(R (R Z5192 u84 84) u127 127),Z917,Z917⟩,⟨Z1824,Z6735,Z1824,Z1824⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7741,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3862⟩,⟨⟨(R u7 Z1135 7),Z5434,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6893,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4847 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1388,(R Z5751 u127 127),Z1388,Z1388⟩,⟨Z2330,Z7100,Z2330,Z2330⟩,Z3475⟩,⟨⟨Z653,(R Z5071 u84 84),Z653,Z653⟩,⟨Z1612,(R Z6318 u80 80),Z1612,Z1612⟩,⟨Z2637,Z7500,Z2637,Z2637⟩,Z3689⟩,⟨⟨Z974,Z5262,Z974,Z974⟩,⟨Z1842,Z6802,Z1842,Z1842⟩,⟨(R Z2848 u53 53),Z7799,(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u71 Z1172 71),(R Z5480 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z6926,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3089 64),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4791 u12 12) u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z1229 u84 84),(R Z5558 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,(R Z6990 u116 116),Z2196,Z2196⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z4873 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5856 u127 127),Z1427,Z1427⟩,⟨(R Z2422 u48 48),(R Z7186 u116 116),(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5122 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R Z6526 u116 116),Z1750,Z1750⟩,⟨Z2673,Z7584,Z2673,Z2673⟩,Z3753⟩,⟨⟨(R Z1046 u53 53),Z5346,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,Z6848,Z1925,Z1925⟩,(R (R Z2926 u116 116) u128 128),Z4491⟩⟩,⟨⟨⟨Z141,(R (R Z4811 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1311 u30 30) u58 58),Z5638,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2232,Z7055,Z2232,Z2232⟩,Z3375⟩,⟨⟨Z485,(R Z4904 u84 84),Z485,Z485⟩,⟨Z1490,(R Z6042 u80 80),Z1490,Z1490⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z7300 u80 80),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,Z3589⟩,⟨⟨Z873,(R Z5159 u84 84),Z873,Z873⟩,⟨Z1808,(R Z6694 u116 116),Z1808,Z1808⟩,⟨(R u117 Z2749 117),(R Z7623 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3799⟩,⟨⟨Z1105,(R Z5411 u127 127),Z1105,Z1105⟩,⟨(R Z1976 u104 104),(R Z6879 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2957 121),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R Z4832 u12 12) u76 76),(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1363,Z5705,Z1363,Z1363⟩,⟨Z2276,Z7084,Z2276,Z2276⟩,Z3428⟩,⟨⟨Z621,(R Z5001 u127 127),Z621,Z621⟩,⟨Z1582,(R Z6150 u104 104),Z1582,Z1582⟩,⟨Z2593,(R Z7464 u80 80),Z2593,Z2593⟩,Z3647⟩,⟨⟨Z938,Z5205,Z938,Z938⟩,⟨Z1828,(R Z6746 u116 116),Z1828,Z1828⟩,⟨(R u126 Z2809 126),(R Z7752 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3868⟩,⟨⟨(R u7 Z1143 7),Z5440,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6897,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4851 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z5777,Z1392,Z1392⟩,⟨Z2339,(R Z7126 u116 116),Z2339,Z2339⟩,Z3500⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5077 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6358,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2656,(R Z7520 u116 116),Z2656,Z2656⟩,Z3694⟩,⟨⟨Z978,(R Z5276 u127 127),Z978,Z978⟩,⟨Z1859,Z6807,Z1859,Z1859⟩,⟨(R u117 Z2852 117),(R Z7813 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z1191,Z5501,Z1191,Z1191⟩,⟨Z2151,(R Z6933 u80 80),Z2151,Z2151⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4772 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z4797 u12 12) u76 76),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z1233 u84 84),Z5596,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2213,Z7012,Z2213,Z2213⟩,Z3318⟩,⟨⟨(R u1 Z389 1),(R (R Z4880 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5867 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2427,(R Z7225 u116 116),Z2427,Z2427⟩,Z3550⟩,⟨⟨(R u71 Z749 71),(R Z5127 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u66 Z1756 66),(R Z6550 u104 104),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2677,Z7590,Z2677,Z2677⟩,Z3757⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z5368,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6856,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2939 57),Z4543⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4816 u12 12) u76 76),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1316,Z5650,Z1316,Z1316⟩,⟨Z2239,Z7061,Z2239,Z2239⟩,Z3384⟩,⟨⟨(R Z514 u12 12),Z4931,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7308,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩,⟨⟨Z882,(R Z5180 u84 84),Z882,Z882⟩,⟨(R Z1816 u67 67),Z6715,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u117 Z2758 117),Z7643,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3825⟩,⟨⟨Z1118,Z5419,Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4837 u12 12) u76 76) u127 127),Z293,Z293⟩,⟨Z1370,(R Z5716 u127 127),Z1370,Z1370⟩,⟨(R Z2292 u76 76),Z7088,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3445⟩,⟨⟨Z635,(R Z5046 u127 127),Z635,Z635⟩,⟨Z1591,Z6178,Z1591,Z1591⟩,⟨(R Z2612 u116 116),(R (R Z7484 u80 80) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3656⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z5219,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z1832,(R Z6777 u116 116),Z1832,Z1832⟩,⟨(R u126 Z2816 126),Z7769,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3997 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),Z5461,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,(R Z6915 u116 116),Z2053,Z2053⟩,(R u121 Z3046 121),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4857 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1396,(R Z5787 u127 127),Z1396,Z1396⟩,⟨(R u126 Z2380 126),(R Z7132 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5086 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6378,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2660 u116 116),(R Z7537 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3710⟩,⟨⟨Z983,Z5300,Z983,Z983⟩,⟨(R (R Z1869 u104 104) u116 116),Z6814,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u117 Z2863 117),(R (R Z7825 u104 104) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4251 u127 127)⟩,⟨⟨Z1200,(R Z5508 u127 127),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6939 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3123 u116 116) u128 128),(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4801 u12 12) u76 76),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u57 Z1242 57),Z5615,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R (R Z7029 u104 104) u116 116),Z2220,Z2220⟩,Z3351⟩,⟨⟨Z440,(R (R Z4892 u12 12) u76 76),Z440,Z440⟩,⟨Z1461,Z5978,Z1461,Z1461⟩,⟨(R u112 Z2432 112),(R Z7288 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3566⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5135 u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1773,Z6614,Z1773,Z1773⟩,⟨Z2681,Z7594,Z2681,Z2681⟩,Z3778⟩,⟨⟨Z1082,(R Z5381 u127 127),Z1082,Z1082⟩,⟨Z1957,(R Z6864 u104 104),Z1957,Z1957⟩,(R u57 Z2947 57),Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4823 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1336 u94 94),Z5661,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2245,(R Z7069 u80 80),Z2245,Z2245⟩,Z3390⟩,⟨⟨Z538,Z4953,Z538,Z538⟩,⟨Z1560,Z6090,Z1560,Z1560⟩,⟨Z2560,Z7373,Z2560,Z2560⟩,Z3613⟩,⟨⟨Z908,(R Z5185 u84 84),Z908,Z908⟩,⟨Z1820,(R Z6729 u116 116),Z1820,Z1820⟩,⟨(R (R u117 Z2767 117) u125 125),Z7708,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3841⟩,⟨⟨(R Z1127 u94 94),Z5426,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),Z6889,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4841 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1378,Z5741,Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7093 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R Z649 u69 69),(R Z5060 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1603 u127 127),Z6254,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2623,Z7494,Z2623,Z2623⟩,Z3674⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5241,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1836,Z6793,Z1836,Z1836⟩,⟨Z2831,(R Z7780 u116 116),Z2831,Z2831⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u71 Z1165 71),(R Z5472 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6922,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4862 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1403,(R Z5806 u127 127),Z1403,Z1403⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7148,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3519⟩,⟨⟨(R u7 Z713 7),(R Z5091 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨(R Z2664 u116 116),(R Z7550 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3716⟩,⟨⟨Z987,(R Z5311 u127 127),Z987,Z987⟩,⟨(R Z1894 u53 53),Z6829,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2884,(R Z7834 u104 104),Z2884,Z2884⟩,Z4363⟩,⟨⟨Z1207,Z5515,Z1207,Z1207⟩,⟨Z2177,Z6946,Z2177,Z2177⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24308 ok24308)
