import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s39882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 738671709728833556) (lf 57349)) (node (lf 990879889489084556) (lf 1117012567442522202) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1116994424628740248) (lf 1080966172666970156) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7852597349) (lf 909832139229970470) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740061028098951421956) (lf 3482023) (lf 6789203550022498926628) (lf 9740061028098951421956)) (node (lf 56628003282983) (lf 963853888912687128) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007486189767) (lf 900825490804703286) (lf 127007486189767) (lf 127007486189767)) (node (lf 8657969257) (lf 122609640030268) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892968591) (lf 927831143637172248) (lf 828755794488393770) (lf 13892968591)) (node (lf 11745452175) (lf 1116978477548240924) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 9150666037728258162766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445145505848) (lf 6051198663690790535176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642899) (lf 1080959579020197934) (lf 134148204068924) (lf 14429642899)) (node (lf 134702591025317) (lf 819754091852234792) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133398212635) (lf 105012756545548) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 666609714691473420) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3195205) (lf 6789203541226405904404) (lf 1204363)) (node (lf 1237135) (lf 918813493921382416) (lf 1237135) (lf 1237135)) (node (lf 1126004372998013082) (lf 1080976068271767596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 105014769516586) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3416479) (lf 90165859549220) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 7084333434206809341976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646728) (lf 927851486883987514) (lf 1646728) (lf 1646728)) (node (lf 16846315699) (lf 120959097602116) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570224147) (lf 918823944650850332) (lf 828760191998033970) (lf 5570224147)) (node (lf 32439284441139) (lf 900818891990007836) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470404365078690807826) (lf 860278797419986952) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056379) (lf 7453223270889304653832) (lf 2056379) (lf 2056379))) (node (node (lf 84628054252200188107210760) (lf 1116999922052169780) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101717107957911) (lf 1116994970222805032) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 122605479165972) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 6272640659568023879692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 81370840268820) (lf 4630814725)) (node (lf 10805813401) (lf 918844284810657808) (lf 10805813401) (lf 10805813401)) (node (lf 516143) (lf 1117002670428586030) (lf 516143) (lf 516143)) (node (lf 2056427) (lf 105015306387506) (lf 2056427) (lf 2056427))) (node (node (lf 42334217707533) (lf 819744752043212816) (lf 9002956954059747770404) (lf 42334217707533)) (node (lf 32438747504683) (lf 8855274908481676066840) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456770) (lf 9150548936441364922432) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114357) (lf 111063493050442) (lf 16712114357) (lf 16712114357))) (node (node (lf 29139004465171) (lf 117658683621416) (lf 101160975827000) (lf 29139004465171)) (node (lf 8929061900174174208146) (lf 927851484870721564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134155184259220) (lf 945860934235734024) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105583) (lf 765686707470549000) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 109964049014848) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813353) (lf 981896874993221672) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 828739301277106188) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 747687702123823140) (lf 11208302727)) (node (lf 24741763391493) (lf 702645107438092312) (lf 24741763391493) (lf 24741763391493)) (node (lf 614467) (lf 981894682009878580) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1004411580903374904) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379332) (lf 107212584583192) (lf 828753596807315494) (lf 918820095555379332)) (node (lf 8633913991695749628042) (lf 8043699234030272217112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832738507) (lf 1117012567778066522) (lf 14832738507) (lf 14832738507)) (node (lf 16577880247) (lf 122610311299164) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147957909) (lf 113262784528428) (lf 108856349327420) (lf 12147957909)) (node (lf 31339638464533) (lf 98959536521256) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1004400582834143244) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056881) (lf 74772696760328) (lf 1056881) (lf 1056881))) (node (node (lf 51131384569877) (lf 117661167542358) (lf 51131384569877) (lf 51131384569877)) (node (lf 66524816023593) (lf 837768490630152236) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 1004423674189283364) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 76971720081420) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 747678906030800916) (lf 155655)) (node (lf 221207) (lf 7526956208386795044880) (lf 221207) (lf 221207)) (node (lf 33539064487979) (lf 927847081589604396) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564517) (lf 105014501244966) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432581) (lf 3195253) (lf 801730900605157412) (lf 84122371432581)) (node (lf 56628540203047) (lf 783709901133545496) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 927851486615552054) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 12818645052) (lf 1990771) (lf 1990771))) (node (node (lf 1140973577) (lf 1080971123154092056) (lf 9002839863767970807850) (lf 1140973577)) (node (lf 8781505959233624260750) (lf 837755296490553372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925775) (lf 122606687084582) (lf 925775) (lf 925775)) (node (lf 140754200477940) (lf 666607516205088776) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7896026202252887867526) (lf 819754099167117364) (lf 115454627168324) (lf 7896026202252887867526)) (node (lf 1098979476296319140) (lf 918833285130780712) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388745191309338) (lf 860277698713649172) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293449) (lf 9002677717688710758412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3342661) (lf 801722104512135188) (lf 1597587)) (node (lf 1826959) (lf 109960826814480) (lf 1826959) (lf 1826959)) (node (lf 35738222026781) (lf 1117010363385823276) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720617126) (lf 909832139498405930) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476770955) (lf 3441023) (lf 909817289648930852) (lf 11476770955)) (node (lf 31338833174537) (lf 900818891721572376) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033081278475) (lf 9150503897146556252218) (lf 50033081278475) (lf 50033081278475)) (node (lf 1675405039932162148) (lf 134153237332036) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10134659219) (lf 1116982328255512604) (lf 9002839868166017318962) (lf 10134659219)) (node (lf 32439284424723) (lf 7527091322972686172188) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309215443) (lf 860285394489851912) (lf 16309215443) (lf 16309215443)) (node (lf 2056437) (lf 9002749773083725561864) (lf 2056437) (lf 2056437))) (node (node (lf 101715094462601) (lf 1080963977066709046) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 963875879145439272) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 105013293285396) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 7453232280287582666764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 81370840334356) (lf 10000375941)) (node (lf 12953329817) (lf 1117002668415320080) (lf 12953329817) (lf 12953329817)) (node (lf 1564847) (lf 900819993112264756) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 1004418177570586674) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017453136196747268) (lf 109964250185744) (lf 990882084955062308) (lf 81000834017453136196747268)) (node (lf 32438747488267) (lf 7600923333064909127704) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058124478159274122) (lf 963882483865796684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547829) (lf 122609640079442) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 136347495456808) (lf 909828284765208632) (lf 10182836929063844724740)) (node (lf 31339638579237) (lf 7600977378459460927516) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 105012488110088) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 8117333079141820743688) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 927847087293972544) (lf 10537361547) (lf 10537361547)) (node (lf 35737953558553) (lf 1117005965339246632) (lf 35737953558553) (lf 35737953558553)) (node (lf 1056861) (lf 122606552842276) (lf 1056861) (lf 1056861)) (node (lf 3260709) (lf 8117396131735627300876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 747687704002871332) (lf 11208417415)) (node (lf 88253503491431971867082756) (lf 7526974227183351070744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 105015709204536) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 878297595049787416) (lf 91265371176998) (lf 5301739535)) (node (lf 33538124849165) (lf 8855364980474223640600) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 8855365009061525962828) (lf 1695823) (lf 1695823)) (node (lf 9150697582724241866934) (lf 5460866824533992112136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12147925125) (lf 119859854393388) (lf 120952453627964) (lf 12147925125)) (node (lf 64325524299813) (lf 13422133288) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553853078) (lf 122604942229516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105585) (lf 74772696825864) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280084) (lf 136352865214584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107974297) (lf 963869282075574316) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925351) (lf 1099000915631702052) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 909804096448970764) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 9002758786880050085908) (lf 1138821)) (node (lf 1319063) (lf 6641530507245635469328) (lf 1319063) (lf 1319063)) (node (lf 94905178124558541550665754) (lf 113263120072748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547813) (lf 105014501376038) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 3252619) (lf 828752497295687716) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 864774695634173976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 8855401025763917086774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7718199347) (lf 108864469516356) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 89620667007004) (lf 990885382684377130) (lf 9731956873)) (node (lf 16174817425) (lf 927827290380140572) (lf 16174817425) (lf 16174817425)) (node (lf 630801) (lf 122609640030271) (lf 630801) (lf 630801)) (node (lf 140754200477880) (lf 9002677715489687502856) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 31337759285257) (lf 918841538447507508) (lf 134148204068932) (lf 31337759285257)) (node (lf 1098979476296204436) (lf 864791188308672552) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510733439131) (lf 1004396185324437524) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 738667308729532428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 828743702276407316) (lf 1409359877)) (node (lf 4362346525) (lf 7527082309176361648144) (lf 4362346525) (lf 4362346525)) (node (lf 35738221977645) (lf 6862999539014284247086) (lf 35738221977645) (lf 35738221977645)) (node (lf 13282196226605860044900) (lf 122606955724842) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476885643) (lf 95668450910254) (lf 1098968476817063972) (lf 11476885643)) (node (lf 57728185999397) (lf 9150395792063801491480) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291233316286277107722) (lf 1080973874617516096) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1675403390463279156) (lf 122608834773062) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12013723795) (lf 100066497314856) (lf 97862441009202) (lf 12013723795)) (node (lf 92487031319406406267060242) (lf 7527109337371195686940) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361344659) (lf 105012487749640) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007261) (lf 747672308961034248) (lf 2007261) (lf 2007261))) (node (node (lf 101715631349897) (lf 109963646361658) (lf 101715631349897) (lf 101715631349897)) (node (lf 135801968320663) (lf 112163608428584) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 122605479460884) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 765688907030675468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3359067) (lf 9002920916466635718676) (lf 1105927)) (node (lf 352291) (lf 8855355968876922372112) (lf 352291) (lf 352291)) (node (lf 96718788228421268288241696) (lf 900822192135553076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974507) (lf 105015306682418) (lf 1974507) (lf 1974507))) (node (node (lf 86321394720901) (lf 927848735286345744) (lf 765703200144965670) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 918844285347528728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 963883583377424462) (lf 5167996941) (lf 5167996941)) (node (lf 8121147479) (lf 1098993770618060882) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876947) (lf 98960543219756) (lf 101162049634360) (lf 10268876947)) (node (lf 33538661834773) (lf 9150503880653881835548) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 860268902083624972) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023647) (lf 801715505026449416) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 1080971125838446656) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 810743593928343596) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 1004411579561197604) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 891789696731414540) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3211625) (lf 6789167521225479897124) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 83565836828696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 8043708256622689763380) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 122607895380024) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 878301993096364056) (lf 91265371242534) (lf 9731956875)) (node (lf 25841409253391) (lf 9150566928849641881624) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 9150548943038434689100) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077785) (lf 6567671468958578475016) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838675991) (lf 810743601377476654) (lf 108857557303356) (lf 5838675991)) (node (lf 93091568025198314593222676) (lf 119852807585832) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426882073) (lf 909832137485139980) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952513) (lf 945830694444744712) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572230797) (lf 963883583041880142) (lf 121506572230797) (lf 121506572230797)) (node (lf 136901614297241) (lf 864791188308672556) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 1004400584578973734) (lf 1990891) (lf 1990891)) (node (lf 3227955) (lf 76972793987084) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 7453250299084138692628) (lf 1138823)) (node (lf 1269911) (lf 8855139796094808195088) (lf 1269911) (lf 1269911)) (node (lf 138001260109979) (lf 136352864600108) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274567) (lf 860285396771553322) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803498022609030) (lf 3506553) (lf 90164517371940) (lf 900803498022609030)) (node (lf 819750800901554310) (lf 963853888912719896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490503816) (lf 7527136375461634375738) (lf 13490503816) (lf 13490503816)) (node (lf 16443662515) (lf 115461539381316) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 909820589123387434) (lf 720655664502898824)) (node (lf 131954281660560) (lf 1116978477548273692) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 860268901815189512) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 6789140484234552836104) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 981883685752750132) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 65424633258023) (lf 1116992771199516712) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 1004403881905946644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490065) (lf 738667310608580620) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 909808493555843092) (lf 2483134469)) (node (lf 270361) (lf 900819990696345616) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 7084369475098456277038) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860028456) (lf 860288695843356722) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1155085) (lf 89619861700624) (lf 8117477209723059650596) (lf 1155085)) (node (lf 10920940896786378440740) (lf 9150404799263056248856) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 120410282221707) (lf 8855355995265201438784) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007283) (lf 1099000917913403462) (lf 2007283) (lf 2007283))) (node (node (lf 14161436819) (lf 13423108136) (lf 1098976173398753330) (lf 14161436819)) (node (lf 133602945163411) (lf 900825489059872796) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443400341) (lf 891817738707189768) (lf 16443400341) (lf 16443400341)) (node (lf 1007735) (lf 8117315064743311228936) (lf 1007735) (lf 1007735))) (node (node (lf 828746454143238280) (lf 963872585778118714) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 131954818023464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810589) (lf 1004393987374891044) (lf 1810589) (lf 1810589)) (node (lf 3359007) (lf 765688909446594572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1098959680724336660) (lf 4764917767)) (node (lf 1400995) (lf 9150512881256066826256) (lf 1400995) (lf 1400995)) (node (lf 17248559289) (lf 9150449850652492824628) (lf 17248559289) (lf 17248559289)) (node (lf 16175112397) (lf 105015708975160) (lf 16175112397) (lf 16175112397))) (node (node (lf 702640716170477700) (lf 1116999919636250640) (lf 801731997163995174) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 1080973871933161496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755205) (lf 981902379933450326) (lf 6241755205) (lf 6241755205)) (node (lf 16712130791) (lf 12818645080) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657349) (lf 13423108140) (lf 990893079266000952) (lf 86321931657349)) (node (lf 64324987412501) (lf 8855401011470265925660) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713690646) (lf 860278797688422412) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445859000902036996286) (lf 828737104132898824) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 113263120769102) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 31339638497305) (lf 109962840096812) (lf 31339638497305) (lf 31339638497305)) (node (lf 843843) (lf 1004418176631062564) (lf 843843) (lf 843843)) (node (lf 3522857) (lf 990868890009960460) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 7453250307880231714852) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 864774695634141208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504854511682) (lf 9150566944242804670516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 14965833788) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 109961363611672) (lf 801734196187250730) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 837755296490520604) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998051014) (lf 8043744299713359953998) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66527500640313) (lf 630578720528236552) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893319) (lf 918829992434565166) (lf 120952453791804) (lf 10268893319)) (node (lf 99517816152213) (lf 864786790262095912) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278219) (lf 105012756414476) (lf 51133398278219) (lf 51133398278219)) (node (lf 3252619) (lf 6124985642184786214924) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 1117005968225271886) (lf 121506572181645) (lf 121506572181645)) (node (lf 136902151184537) (lf 1116992771199516716) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990819) (lf 122606687060006) (lf 1990819) (lf 1990819)) (node (lf 3391797) (lf 6567779561946705330196) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 9002749779680795328532) (lf 90117)) (node (lf 990878240020267148) (lf 1117024662070427760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1116998273120780440) (lf 1116994970222805036) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7047258181) (lf 1004413778718703654) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 3506545) (lf 801730897652367396) (lf 84122371432583)) (node (lf 30239321546759) (lf 981868287690604568) (lf 30239321546759) (lf 30239321546759)) (node (lf 113812943986823) (lf 7527136373262611120182) (lf 113812943986823) (lf 113812943986823)) (node (lf 1657395039200723048) (lf 12818513980) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7600842263877932630150) (lf 927848735823216664) (lf 7453313361573549899818) (lf 7600842263877932630150)) (node (lf 16040452267) (lf 783712100156801052) (lf 16040452267) (lf 16040452267)) (node (lf 647245) (lf 9150566962934502342742) (lf 647245) (lf 647245)) (node (lf 113643749955257345633878072) (lf 6272559592575707807752) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159239) (lf 1080971124630487086) (lf 111056580591684) (lf 12282159239)) (node (lf 134702591025301) (lf 837768490630152232) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033349713947) (lf 122604942589964) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 666609715228344332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3227973) (lf 801722101559345172) (lf 1335435)) (node (lf 1564823) (lf 927820693310341136) (lf 1564823) (lf 1564823)) (node (lf 9224227823600260169882) (lf 1117004865827602476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 122606955561002) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3359103) (lf 990882084149493796) (lf 5033517067)) (node (lf 31338833174565) (lf 9150368770466037219352) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 1080973874214862906) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 122610311200836) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 918841536836894748) (lf 828760192534904882) (lf 3422773267)) (node (lf 30240126951443) (lf 7527082315773431414812) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512451469747699730) (lf 1004393985495842824) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 738665111585325064) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 837769597188259894) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 135802102669491) (lf 109964048203816) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869901) (lf 1004411578487455764) (lf 6241869901) (lf 6241869901)) (node (lf 3326229) (lf 6789149493632830849036) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 1098959680723976212) (lf 9463472261)) (node (lf 10805813393) (lf 927851484065415184) (lf 10805813393) (lf 10805813393)) (node (lf 1581247) (lf 8043699246124900122670) (lf 1581247) (lf 1581247)) (node (lf 1925323) (lf 122607492431922) (lf 1925323) (lf 1925323))) (node (node (lf 42334217805837) (lf 837759150552727568) (lf 990882084149723172) (lf 42334217805837)) (node (lf 58827026571307) (lf 9150422813661565763608) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 9150566950839874437184) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712114405) (lf 122609103339594) (lf 16712114405) (lf 16712114405))) (node (node (lf 29139004497941) (lf 119857706909736) (lf 101162049568824) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 963880281889751068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16376283284) (lf 1004418174752014344) (lf 16376283284) (lf 16376283284)) (node (lf 2105567) (lf 765686708007419912) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 109964250579008) (lf 6107144219) (lf 6107144219)) (node (lf 31339772813337) (lf 1080976068271767592) (lf 31339772813337) (lf 31339772813337)) (node (lf 761945) (lf 860288694903832612) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 828739301813977100) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 747687702660694052) (lf 13355786375)) (node (lf 55528357437477) (lf 702645107706527768) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 1080973873812209716) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 1004413779926663224) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 89620398571544) (lf 828753597881057318) (lf 1171471)) (node (lf 33538124898341) (lf 8855355973274968883224) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980237) (lf 1117024662405972080) (lf 13758980237) (lf 13758980237)) (node (lf 16577781975) (lf 1099000919389798492) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 117658683621420) (lf 111055641018428) (lf 99516339626117)) (node (lf 64325255864357) (lf 100059182366760) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 860288693293219852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657969217) (lf 990866690986704904) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 119860190797914) (lf 51131384569869) (lf 51131384569869)) (node (lf 66524816023577) (lf 864790088797028396) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 105014367158308) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 990868890010025996) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 7305658332095684329492) (lf 155659)) (node (lf 221199) (lf 9150269686876188377104) (lf 221199) (lf 221199)) (node (lf 33539064422427) (lf 963875879145439276) (lf 33539064422427) (lf 33539064422427)) (node (lf 6778560549) (lf 122606687289382) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3277173) (lf 9002812838871671652388) (lf 110510650499205)) (node (lf 88859811120685952419553314) (lf 810731499300421656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118211393151111) (lf 1080973873946427446) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679251) (lf 14966128700) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957193) (lf 1116999920173121560) (lf 93463052255274) (lf 1140957193)) (node (lf 12953444497) (lf 864776894657429532) (lf 12953444497) (lf 12953444497)) (node (lf 647185) (lf 122607492390962) (lf 647185) (lf 647185)) (node (lf 1153058410315284664) (lf 666607517547266056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 837768497676632116) (lf 120952453791812) (lf 1253401)) (node (lf 1098979476296319124) (lf 1080962874132037672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696388194831515674) (lf 1004392886789505044) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 6125057699778824273932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 9002812830075578630164) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 918813493921415184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 33539064504365) (lf 1080983764853276716) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500754985) (lf 1004413778987139114) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3506559) (lf 90165859614756) (lf 13624254603)) (node (lf 57728185999399) (lf 7527082313574408159256) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385855918146) (lf 9150666026733141884986) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13724918087124272316468) (lf 134155384815684) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10403094675) (lf 10939105320) (lf 97862440943666) (lf 10403094675)) (node (lf 63225878470707) (lf 9150404801462079504412) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134419) (lf 1004400582565707784) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 6272640657369000624136) (lf 2056413) (lf 2056413))) (node (node (lf 88520954912905) (lf 1080971125167358006) (lf 88520954912905) (lf 88520954912905)) (node (lf 100617327796375) (lf 981890277923356712) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567303803656044572) (lf 122605479329812) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3473689) (lf 747674509863337996) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 1098959680724041748) (lf 11074117765)) (node (lf 12953329809) (lf 7600977371862391160848) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 7527091336166825705524) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 105015306551346) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 918823943845543952) (lf 9003001990056021557284) (lf 86321394720907)) (node (lf 58827831894059) (lf 7896071238244798824472) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 981896882375311436) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 1004423677276291154) (lf 2007221) (lf 2007221))) (node (node (lf 10182836931262867980292) (lf 136352529055784) (lf 945857082321043512) (lf 10182836931262867980292)) (node (lf 31339638579221) (lf 7896125283639350624284) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 122604674154504) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056415) (lf 765686710423339016) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 927848738507571264) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023607) (lf 1117010363385823272) (lf 66524816023607) (lf 66524816023607)) (node (lf 761889) (lf 105014366863396) (lf 761889) (lf 761889)) (node (lf 3309861) (lf 828739304229896204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8117315080136474017828) (lf 13355901063)) (node (lf 88255274414894044227608610) (lf 8043483061248158040088) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1459221259950268482) (lf 8043699249423435006004) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16175194347) (lf 122607895248952) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 810737553325326360) (lf 990883183661121574) (lf 5301723147)) (node (lf 1351112876580225036) (lf 9150512885654113337368) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5302214727) (lf 9150512914241415659596) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 6051162634893771505672) (lf 2039929) (lf 2039929))) (node (node (lf 6641530511650192507012) (lf 131952334995500) (lf 6979878972) (lf 6641530511650192507012)) (node (lf 64325524299797) (lf 112155286667304) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 105012756250636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105537) (lf 74773770567688) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663781805736280076) (lf 927853684363739212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614297269) (lf 1080962874132037676) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990887) (lf 860280998456541222) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 8117477196528920117260) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 6789167512429386874900) (lf 1204357)) (node (lf 1319055) (lf 900805697044971536) (lf 1319055) (lf 1319055)) (node (lf 94905178124558541550600218) (lf 117661166649388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 122606687420454) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 8117396144929766834212) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 109961363685400) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9150548930943806783542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 122608834625604) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 783715955829489692) (lf 93465468174378) (lf 9731940489)) (node (lf 12886327440) (lf 963856087935975452) (lf 12886327440) (lf 12886327440)) (node (lf 7583932433) (lf 134155384815679) (lf 7583932433) (lf 7583932433)) (node (lf 140754200461496) (lf 6125057697579801018376) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 48929945329673) (lf 927840490224205876) (lf 990902974870650954) (lf 48929945329673)) (node (lf 1499191) (lf 109963377033256) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 860285395295158292) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 738667309266403340) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 9002839851673342902292) (lf 2483101701)) (node (lf 270365) (lf 7896017190651223769104) (lf 270365) (lf 270365)) (node (lf 35738221977629) (lf 900818893197967406) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282160193960349040680) (lf 1004423674591936554) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624369291) (lf 878285499884830736) (lf 7748524313849688014884) (lf 13624369291)) (node (lf 57727112224777) (lf 7084369463003828371480) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 1117002671636545600) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675405039932047412) (lf 1004423676470984774) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 14161207443) (lf 102265520603176) (lf 1098976173398458418) (lf 14161207443)) (node (lf 102816619602099) (lf 8043618171436002656284) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 122604673794056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754267570396) (lf 747672309497905160) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 6789122479188201341064) (lf 109964250529850) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 113263120072744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 1098983322371915796) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 7453250294686092181516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 990873288056700948) (lf 2617319431)) (node (lf 417827) (lf 9150503874056812068880) (lf 417827) (lf 417827)) (node (lf 11806492703664705601568) (lf 9150422829054728552500) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175161549) (lf 122607492726834) (lf 16175161549) (lf 16175161549))) (node (node (lf 112709673787525) (lf 963877532305375248) (lf 7453250308979743342630) (lf 112709673787525)) (node (lf 90068884532266470469812234) (lf 927851484602286104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688581) (lf 981897981886939214) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 100066497314860) (lf 1098979471933341752) (lf 99516339626131)) (node (lf 64325524299827) (lf 8855364982673246896156) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104419557713788998) (lf 1004384090159480844) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023615) (lf 801715507442368520) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 1116999922857476160) (lf 12550627467) (lf 12550627467)) (node (lf 35737953542185) (lf 819750793317302316) (lf 35737953542185) (lf 35737953542185)) (node (lf 942181) (lf 909832139095752740) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 909804095509331980) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541129293831) (lf 3260777) (lf 765702100633337892) (lf 22541129293831)) (node (lf 98967120789636) (lf 810731499300388888) (lf 98967120789636) (lf 98967120789636)) (node (lf 11953940561512599404548) (lf 9150512901047276126260) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943823) (lf 1098983324787834936) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 837759151089598488) (lf 91266445148198) (lf 9731956871)) (node (lf 61026049810471) (lf 9150666008041444212760) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 8855419052257054507084) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077753) (lf 6789032397843495747592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659591) (lf 819750800632234030) (lf 945866977925742652) (lf 5838659591)) (node (lf 101716973740197) (lf 131948911886376) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901657) (lf 1004413776973873164) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 74773770731528) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 981897979403911246) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288703129) (lf 109963377033260) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925315) (lf 860288695038050342) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 1098955282677694476) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 765693306419363860) (lf 1204359)) (node (lf 1269903) (lf 79167790317584) (lf 1269903) (lf 1269903)) (node (lf 855786745484361882) (lf 927853678659469356) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274535) (lf 860288695306485802) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609028) (lf 3539321) (lf 891802890870947876) (lf 900803498022609028)) (node (lf 1035927981531652258) (lf 981868287690637336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490503816) (lf 8043645209526441345082) (lf 13490503816) (lf 13490503816)) (node (lf 16577880275) (lf 122609640030276) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 864780749122306076) (lf 909820590197129258) (lf 1204243)) (node (lf 131954281660560) (lf 7527055294175667142684) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026216531) (lf 1004384089891045384) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056435) (lf 738665109706276872) (lf 2056435) (lf 2056435))) (node (node (lf 84628054144109948558278664) (lf 1080962877555081268) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 93696104730989123407855638) (lf 864793387331960872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 105013293056020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 8117306059743079727116) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 945837291111677972) (lf 4630618117)) (node (lf 4362346513) (lf 9150404794865009737744) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 918844286823923758) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1004403883919212594) (lf 1925227) (lf 1925227))) (node (node (lf 24740957888523) (lf 783715955024183312) (lf 909817291662245924) (lf 24740957888523)) (node (lf 10920940896786378440712) (lf 7084387477402337886232) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314800843) (lf 9150503900445091135552) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662517) (lf 1004418179181199434) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 13423370280) (lf 101159633649720) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 7527136358968959959068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482261) (lf 1004411577682149384) (lf 16443482261) (lf 16443482261)) (node (lf 14093889000144529899582) (lf 747672311913824264) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 828750302635278472) (lf 1080966176089964602) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653868811560468630) (lf 136352864600104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 860280998322323492) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 6789203536828359393292) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 6272640672762163413028) (lf 4765048839)) (node (lf 1466531) (lf 8855401004873196158992) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119008) (lf 918844287226576948) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1974477) (lf 122607895019576) (lf 1974477) (lf 1974477))) (node (node (lf 918813498284261508) (lf 734172511369134104) (lf 9002812839971183280166) (lf 918813498284261508)) (node (lf 1053944579064422562) (lf 1117002668952191000) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5167947789) (lf 1080981571735781462) (lf 5167947789) (lf 5167947789)) (node (lf 16712130775) (lf 14966128728) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339658901) (lf 13423370284) (lf 101162049798200) (lf 99516339658901)) (node (lf 33538930286629) (lf 9150566931048665137180) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419007622332438) (lf 1004393985764278284) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8658034801) (lf 828737105206640648) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 113263121031246) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 918829986595848236) (lf 66524279119913) (lf 66524279119913)) (node (lf 942187) (lf 105014367027236) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 76972793757708) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 765702102512386084) (lf 9739988966106397196292)) (node (lf 1026919682161262724) (lf 109961363652632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736546106338197510) (lf 9150666023434607001652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 108864469516348) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 109964250251288) (lf 7453286339975785627690) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 864776894657396764) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 8855401038958056620110) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643749955258445950943288) (lf 8117197971152999383048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282175639) (lf 927837191689322542) (lf 6980042812) (lf 12282175639)) (node (lf 134702322573477) (lf 109962840096808) (lf 134702322573477) (lf 134702322573477)) (node (lf 67626206978131) (lf 122604942458892) (lf 67626206978131) (lf 67626206978131)) (node (lf 3285391) (lf 6272559594774731063308) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 1117005970372755534) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864792845495992472) (lf 864793387331960876) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1597603) (lf 105014501081126) (lf 1597603) (lf 1597603)) (node (lf 3424565) (lf 6789140490831622602772) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 6272640663966070390804) (lf 155653)) (node (lf 990879889489035404) (lf 6641512492847125954576) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1116998273120764056) (lf 109964048203820) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7047258149) (lf 945860936248999974) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3539313) (lf 801730899531415588) (lf 110510650499207)) (node (lf 56628540153895) (lf 1080947480969150488) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023060679) (lf 9150449851752004452406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974511) (lf 14965997628) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 981891931351760920) (lf 828755795830571050) (lf 1187857)) (node (lf 11745419407) (lf 810733698323677212) (lf 11745419407) (lf 11745419407)) (node (lf 7583948877) (lf 9150666042126304673878) (lf 7583948877) (lf 7583948877)) (node (lf 136905775554745) (lf 6567707497755597504520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 1116988376039227438) (lf 990902974870536260) (lf 14429642887)) (node (lf 134702322458773) (lf 864790088797028392) (lf 134702322458773) (lf 134702322458773)) (node (lf 67626072694811) (lf 1098983321835044876) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211529) (lf 666609716570521612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3260741) (lf 7453286327881157722132) (lf 1597579)) (node (lf 1826967) (lf 1116971880478474256) (lf 1826967) (lf 1826967)) (node (lf 35738222026805) (lf 1080977167783411756) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 891817740988891178) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3383707) (lf 90166933291044) (lf 9597722763)) (node (lf 22542605918217) (lf 6715425574329711493144) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1117002671233892410) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 12818645060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 927831143905607708) (lf 828760193877082162) (lf 5570256915)) (node (lf 32439150206995) (lf 9150395794262824747036) (lf 32439150206995) (lf 32439150206995)) (node (lf 12470512453668770955282) (lf 860280996443275272) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 8117306057544056471560) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 109964250497078) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 918839882200645672) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 1004413777510744084) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 747674507984289804) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 909808493555908628) (lf 10000343173)) (node (lf 12953329821) (lf 981894679593959440) (lf 12953329821) (lf 12953329821)) (node (lf 1564859) (lf 6863008549512073887796) (lf 1564859) (lf 1564859)) (node (lf 1925291) (lf 1004411580500721714) (lf 1925291) (lf 1925291))) (node (node (lf 81000833945388945089052676) (lf 878307490117713936) (lf 90166933520420) (lf 81000833945388945089052676)) (node (lf 32438613270539) (lf 900825488791437336) (lf 32438613270539) (lf 32438613270539)) (node (lf 8634004080183119200394) (lf 9150666030031676768320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712114357) (lf 1099000918181838922) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182728842672787832836) (lf 131952334995496) (lf 1098979471933276216) (lf 10182728842672787832836)) (node (lf 1482805) (lf 1080973872201596956) (lf 1482805) (lf 1482805)) (node (lf 134155184259220) (lf 122604674023432) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105535) (lf 7453250292487068925960) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 918839888039215168) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136309) (lf 1117004865827602472) (lf 66524279136309) (lf 66524279136309)) (node (lf 8657805401) (lf 1004403882979688484) (lf 8657805401) (lf 8657805401)) (node (lf 3195173) (lf 7453313345080875483148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 7453232293481722200100) (lf 11208351879)) (node (lf 29139809902597) (lf 7084252369413516525592) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630403) (lf 1117002670831239220) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 945860937456959544) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 107212584615960) (lf 9002839861568947552294) (lf 1140973575)) (node (lf 24741897609229) (lf 9150503878454858579992) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 7896134317226884448332) (lf 14832738445) (lf 14832738445)) (node (lf 16577781943) (lf 134153237332072) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 117660831105068) (lf 115454224400444) (lf 10537312389)) (node (lf 64325255864341) (lf 102258474057768) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 1004403881369075724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056833) (lf 74773770502152) (lf 1056833) (lf 1056833))) (node (node (lf 85835946946058649289785356) (lf 131954818441328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524279021593) (lf 109963242799148) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 122606553202724) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 76972793823244) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 747678907909849108) (lf 77978150488493595035746308)) (node (lf 10551816850932691550222) (lf 702640709391581200) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 67624059232299) (lf 1116998268757737516) (lf 67624059232299) (lf 67624059232299)) (node (lf 2007269) (lf 990896932522786854) (lf 2007269) (lf 2007269))) (node (node (lf 110511187370117) (lf 3309941) (lf 828752495416639524) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 819738698689380376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093634) (lf 1117002670965456950) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852679219) (lf 134153237332028) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 85764591607836) (lf 909820588183748650) (lf 10035172900632860393480)) (node (lf 16174817455) (lf 109961632120860) (lf 16174817455) (lf 16174817455)) (node (lf 7583948817) (lf 14965792828) (lf 7583948817) (lf 7583948817)) (node (lf 1153058410315284664) (lf 8117233999950018412552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13745439023113) (lf 109963242922036) (lf 6980042820) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 1116991671687872552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439179) (lf 860278798225293332) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 6272631652368769122316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3211591) (lf 828743699323617300) (lf 1089541)) (node (lf 2214830105) (lf 9150368766067990708240) (lf 2214830105) (lf 2214830105)) (node (lf 33539064504349) (lf 1117024657037197356) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500738601) (lf 1004418177033715754) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3539327) (lf 990882084149559332) (lf 11476787339)) (node (lf 57727112241161) (lf 7896017195049270280216) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 918844288031883328) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1675405039932162100) (lf 1004413780866187334) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 12013707411) (lf 95668450738216) (lf 97863514685490) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 7084387479601361141788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 860288693024784392) (lf 16309248211) (lf 16309248211)) (node (lf 2105589) (lf 6567788562548890320904) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349909) (lf 1116999922186387510) (lf 101715631349909) (lf 101715631349909)) (node (lf 135801968418983) (lf 1080969471201902632) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810651) (lf 1004423673115541524) (lf 1810651) (lf 1810651)) (node (lf 3490073) (lf 747674510937079820) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 9002902902068126203924) (lf 11074183301)) (node (lf 303139) (lf 7896125277042280857616) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 9150404814656219037748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250155) (lf 122607492595762) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787531) (lf 918841536031588368) (lf 1098968476817358884) (lf 112709673787531)) (node (lf 90067113590792198824411146) (lf 8855301930079440338968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996997) (lf 1080976074177642572) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 115461539561554) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 95668450738220) (lf 101160975892536) (lf 10182836931263069331460)) (node (lf 64325255864371) (lf 8043699236229295472668) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 1098983321566609416) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056383) (lf 9002776794681489833992) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 981890282822516800) (lf 14698127515) (lf 14698127515)) (node (lf 31339772715033) (lf 1117012562409111592) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585337443753328672) (lf 122606552907812) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3326245) (lf 9002839847275296391180) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 747687705076613156) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 8855139800492854706200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459208065340948484) (lf 8855355988668131672116) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16175194343) (lf 1004423675531460664) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 878300893584719896) (lf 91266444918822) (lf 5301723143)) (node (lf 1351112876580175884) (lf 8043744270026546003992) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7449731143) (lf 8043744298613848326220) (lf 7449731143) (lf 7449731143)) (node (lf 66528440295513) (lf 6124949611188743929864) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237015) (lf 136350381572140) (lf 134148203774012) (lf 1237015)) (node (lf 64324987297813) (lf 113254932512808) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 122604942295052) (lf 8120901719) (lf 8120901719)) (node (lf 17249018097) (lf 891787498916200456) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 963882483530252364) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288719513) (lf 1116991671687872556) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892547) (lf 1004396186532397094) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 909804097522712588) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 765693304540315668) (lf 1335429)) (node (lf 1564833) (lf 7526974222785304559632) (lf 1564833) (lf 1564833)) (node (lf 102816351084699) (lf 119860189937708) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 1098983323579875366) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 3424633) (lf 828752498369429540) (lf 900799099506311300)) (node (lf 127005875364007) (lf 918817891967926296) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 9150566945342316298294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 111063492804676) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715085) (lf 810737553593761820) (lf 909820588183814186) (lf 10805715085)) (node (lf 16107700398) (lf 981870486713892892) (lf 16107700398) (lf 16107700398)) (node (lf 925713) (lf 860264503768612872) (lf 925713) (lf 925713)) (node (lf 2056315) (lf 6272631650169745866760) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 927848737702264884) (lf 134148204068952) (lf 48932092846101)) (node (lf 31339772796967) (lf 918834384642424872) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 1004400583371014164) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440913) (lf 7305649320498383061004) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 81368424349716) (lf 4630585349)) (node (lf 2214797329) (lf 8855247882485865283600) (lf 2214797329) (lf 2214797329)) (node (lf 35738221912093) (lf 7527082325669036064814) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196222757368004648) (lf 105014769811498) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 8117459195324550135844) (lf 13624500363)) (node (lf 57728185999369) (lf 900819991233216536) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509478091) (lf 7600977398250670227520) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712114419) (lf 108864469794886) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 105564055535656) (lf 97863514914866) (lf 12013756563)) (node (lf 100617462112403) (lf 8855274910680699322396) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482323) (lf 105012487815176) (lf 16443482323) (lf 16443482323)) (node (lf 1056887) (lf 7453232278088559411208) (lf 1056887) (lf 1056887))) (node (node (lf 720660063086346376) (lf 918836589504331834) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361651925158) (lf 117661166649384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810637) (lf 1099000914557960212) (lf 1810637) (lf 1810637)) (node (lf 3473693) (lf 765688908372852748) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 81370840498196) (lf 4764803079)) (node (lf 1351843) (lf 7896134284241535614992) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705568800) (lf 900825490670485556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925325) (lf 1098983324385181746) (lf 1925325) (lf 1925325))) (node (node (lf 112710479126669) (lf 1080953530431176720) (lf 765703203097755686) (lf 112710479126669)) (node (lf 102816082649227) (lf 963880281621315608) (lf 102816082649227) (lf 102816082649227)) (node (lf 42336231399437) (lf 1080977173689270350) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 120959097602136) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 102265520603180) (lf 891813887195267128) (lf 10537312403)) (node (lf 29140480991253) (lf 9150512887853136592924) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617969311018801217558) (lf 860277698176778252) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1958111) (lf 9002812823478508863496) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 112163609141324) (lf 14698111115) (lf 14698111115)) (node (lf 35737953542169) (lf 837765192095219756) (lf 35737953542169) (lf 35737953542169)) (node (lf 876647) (lf 1004413778584485924) (lf 876647) (lf 876647)) (node (lf 3424553) (lf 945832893065166860) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666164743) (lf 3309929) (lf 765702101170208804) (lf 22541666164743)) (node (lf 125356406513826) (lf 819738698689347608) (lf 125356406513826) (lf 125356406513826)) (node (lf 1630279) (lf 8043744285419708792884) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 1099000916973879352) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 878304192119652376) (lf 990883184466690086) (lf 11745239183)) (node (lf 61026049810447) (lf 85764860084252) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717255) (lf 9150566957436944203852) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305946681) (lf 630578718649188360) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 111056580591676) (lf 5838921751)) (node (lf 101716973740181) (lf 136347495268392) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248486510616) (lf 945860934504169484) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3187075) (lf 990866691792273416) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 1080977171206242382) (lf 121506840682645) (lf 121506840682645)) (node (lf 136902151184565) (lf 918834384642424876) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925283) (lf 1004403883113906214) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 1098955282677825548) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 765693307493105684) (lf 1335431)) (node (lf 1564827) (lf 810727101253877776) (lf 1564827) (lf 1564827)) (node (lf 1126004372998078634) (lf 963882476215304236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 105014769451050) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3187075) (lf 909817289648865316) (lf 1138699)) (node (lf 1035923583015338118) (lf 1080947480969183256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490503816) (lf 9150449853951027707962) (lf 13490503816) (lf 13490503816)) (node (lf 16577880243) (lf 12818513988) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 109964250284060) (lf 9002920928561263624234) (lf 3422724115)) (node (lf 16107700368) (lf 6862999529118679597084) (lf 16107700368) (lf 16107700368)) (node (lf 50033618214931) (lf 860277697908342792) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056427) (lf 738665110243147784) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252200188107210772) (lf 1080971125033140276) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104730989123407757334) (lf 109963645501480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 122605479100436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 738667311682322444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 81369766526996) (lf 2483200005)) (node (lf 270353) (lf 900822189719633936) (lf 270353) (lf 270353)) (node (lf 516155) (lf 927851486078681134) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 105015306321970) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 810737552788455440) (lf 945846087607533604) (lf 24740957921293)) (node (lf 10920940896786378424328) (lf 900822190256504856) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 120410416439435) (lf 8855365002464456196160) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712114405) (lf 122609103208522) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 112161125400616) (lf 891813885987225656) (lf 1220629)) (node (lf 8929061901273753084066) (lf 9150449837458353291292) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16376365266) (lf 909832137216704520) (lf 16376365266) (lf 16376365266)) (node (lf 2105595) (lf 6567806576947399835656) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635262088) (lf 1116994973108994106) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515577) (lf 927853678659469352) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1004396186398179364) (lf 1827035) (lf 1827035)) (node (lf 3440927) (lf 801717703512834060) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 6567788577942053109796) (lf 9597689991)) (node (lf 1351717) (lf 9150566924451595370512) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 927851486481334324) (lf 565315) (lf 565315)) (node (lf 1876173) (lf 105015709040696) (lf 1876173) (lf 1876173))) (node (node (lf 918820095555379338) (lf 878287699444989976) (lf 828753594928267302) (lf 918820095555379338)) (node (lf 1053937981793255562) (lf 7600977376260437671960) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241755149) (lf 1117010368754810966) (lf 6241755149) (lf 6241755149)) (node (lf 16712130743) (lf 134153237332056) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537345173) (lf 112161125400620) (lf 1098979471933505592) (lf 10537345173)) (node (lf 33538930286613) (lf 9150666010240467468316) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164807) (lf 860280996711710732) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056889) (lf 9002839845076273135624) (lf 1056889) (lf 1056889))) (node (node (lf 33537050976269) (lf 117661166649379) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279119897) (lf 1116988373152940076) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 122606553071652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 1098955282677465100) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 8117333094534983532580) (lf 9740061023700435124228)) (node (lf 1368103) (lf 918817891967893528) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 7084387493895012302902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 122608834625596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 918823944382414872) (lf 9002812842170206535722) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 109961632088092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 9150548944137946316878) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950812216) (lf 630578721601978376) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429659287) (lf 963865988708352046) (lf 134148203937852) (lf 14429659287)) (node (lf 134702322573461) (lf 918829986595848232) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278171) (lf 990896930777956364) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 6567707499954620760076) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1116998273120780468) (lf 109963645501484) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8929278100447367282850) (lf 122606687125542) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 738671706776043540) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 6567788569145960087572) (lf 90119)) (node (lf 270359) (lf 900803498021683216) (lf 270359) (lf 270359)) (node (lf 1531963) (lf 918839882200645676) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 1004418176765280294) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 3178869) (lf 8117369123332002562084) (lf 110511187370119)) (node (lf 30239724199943) (lf 1116976278524985368) (lf 30239724199943) (lf 30239724199943)) (node (lf 118210990497927) (lf 918844287360794678) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105585) (lf 122610311200828) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 1080953530968047640) (lf 828755796904312874) (lf 9346855575561)) (node (lf 16040452263) (lf 819740897712635932) (lf 16040452263) (lf 16040452263)) (node (lf 5302231057) (lf 122606552866852) (lf 5302231057) (lf 5302231057)) (node (lf 141303956283577) (lf 666607515668217864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 1116999921649516590) (lf 111057654333508) (lf 14429905047)) (node (lf 828761849185206420) (lf 109963242799144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12765561280206010400794) (lf 1099000914021089292) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 666609717644263436) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3293509) (lf 801722103438393364) (lf 1335443)) (node (lf 1564815) (lf 810727101253910544) (lf 1564815) (lf 1564815)) (node (lf 35738222026797) (lf 1117005965339246636) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 1004411579963850794) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3408255) (lf 1098968476816998436) (lf 10403029131)) (node (lf 57727112241189) (lf 7084360455804573614104) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 8043699252721969889338) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 14966128708) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 1080953531236483100) (lf 828760194950823986) (lf 5570453523)) (node (lf 63225878454323) (lf 6863008536317934354460) (lf 63225878454323) (lf 63225878454323)) (node (lf 14698602707) (lf 1004396184519131144) (lf 14698602707) (lf 14698602707)) (node (lf 16846119099) (lf 738665112659066888) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094462613) (lf 927841589735833654) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 927847081589604392) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398229021) (lf 1004418175557320724) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408153) (lf 747674508521160716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 81369766592532) (lf 11074084997)) (node (lf 10805780625) (lf 1080973871396290576) (lf 10805780625) (lf 10805780625)) (node (lf 1564855) (lf 7084369478396991160372) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 1004413779524010034) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017446539126980612) (lf 109960826740752) (lf 1098968476817227812) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 7527136356769936703512) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 927853686846767180) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007269) (lf 115461539430482) (lf 2007269) (lf 2007269))) (node (node (lf 10182836931263069331474) (lf 136350381572136) (lf 891813885987291192) (lf 10182836931263069331474)) (node (lf 33538930286643) (lf 1117002669220626460) (lf 33538930286643) (lf 33538930286643)) (node (lf 16376365204) (lf 1004423672310235144) (lf 16376365204) (lf 16376365204)) (node (lf 2056439) (lf 765686709349597192) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 918841539252813888) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558569) (lf 1080977167783411752) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241853473) (lf 105014366797860) (lf 6241853473) (lf 6241853473)) (node (lf 3227941) (lf 828739303156154380) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 7748380198661611896868) (lf 13355835527)) (node (lf 55528894308389) (lf 900805697581842456) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663171) (lf 7600977391653600460852) (lf 1663171) (lf 1663171)) (node (lf 7449960495) (lf 1004418177973239864) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154255887) (lf 783715955561054232) (lf 91264028999718) (lf 3154255887)) (node (lf 33538124898317) (lf 7896134288639582126104) (lf 33538124898317) (lf 33538124898317)) (node (lf 120960038027404) (lf 8043708269816829296716) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577650871) (lf 134155384815720) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147990677) (lf 119857706909740) (lf 5906137148) (lf 12147990677)) (node (lf 33538661720085) (lf 105557411594280) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 105012756185100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105593) (lf 1098953083654209544) (lf 2105593) (lf 2105593))) (node (node (lf 85837127537679366701088780) (lf 131954818703472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115288719541) (lf 918833285130780716) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 1098983323445657636) (lf 1876131) (lf 1876131)) (node (lf 3440943) (lf 1098955282677530636) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 747678908983590932) (lf 1106053)) (node (lf 1319067) (lf 702640709660016656) (lf 1319067) (lf 1319067)) (node (lf 67623924949035) (lf 112163608428588) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876133) (lf 1004423674323501094) (lf 1876133) (lf 1876133))) (node (node (lf 110511187435657) (lf 3342709) (lf 828752495953510436) (lf 110511187435657)) (node (lf 88859811120682653817520134) (lf 837753097467297816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 8043699250522946633782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986896979) (lf 134155384815676) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956877) (lf 89620666974236) (lf 93464394432554) (lf 9731956877)) (node (lf 16174669969) (lf 918820090991181852) (lf 16174669969) (lf 16174669969)) (node (lf 925773) (lf 14965833791) (lf 925773) (lf 925773)) (node (lf 136905708437688) (lf 666607518621007880) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619751945) (lf 109964250480692) (lf 134148203937860) (lf 18143619751945)) (node (lf 1098977826827436180) (lf 837769590141796392) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138003542139091) (lf 1004393986301149204) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 6789140486433576091660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3227975) (lf 828743701202665492) (lf 872488965)) (node (lf 2214830097) (lf 900818891184701456) (lf 2214830097) (lf 2214830097)) (node (lf 33539064438813) (lf 6715425586424339398702) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642281) (lf 105014769680426) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 10939293740) (lf 90166933356580) (lf 13624270987)) (node (lf 31338833158153) (lf 8855247886883911794712) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291179273090748661770) (lf 927851487286640704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724918087124272316468) (lf 1004418178912763974) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161191059) (lf 98966985670696) (lf 1098976173398392882) (lf 14161191059)) (node (lf 92487031319405306755432466) (lf 900822190524940316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 1004403881100640264) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 6789149491433807593480) (lf 2105565) (lf 2105565))) (node (node (lf 101715094446217) (lf 864793393975787578) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418967) (lf 1116998268757737512) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832853149) (lf 105013293416468) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 765688906493804556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 738671712145571973) (lf 3277145) (lf 909808495569223700) (lf 738671712145571973)) (node (lf 319523) (lf 8043699229632225706000) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 7084387492795500675124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093899) (lf 927831143100301328) (lf 6789167522324991524902) (lf 112710479093899)) (node (lf 90068884532267570048622626) (lf 9150449835259330035736) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241755211) (lf 1117004871196672076) (lf 6241755211) (lf 6241755211)) (node (lf 8121147495) (lf 122609640210514) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657363) (lf 98966985670700) (lf 990893079265837112) (lf 86321931657363)) (node (lf 33538661834789) (lf 8855355975473992138780) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106488855) (lf 1099000913752653832) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023663) (lf 801715504489578504) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 1080969474624847936) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 1117024657037197352) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 891817740586237988) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 76970377838604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 9002758795676143108132) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 9150287705672744402968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512599404548) (lf 9150503893848021368884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194319) (lf 105015709335608) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 819744752580083736) (lf 1098969576328626214) (lf 5301985295)) (node (lf 1433647) (lf 8855401009271242670104) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 8855401037858544992332) (lf 5302181903) (lf 5302181903)) (node (lf 70926621122665) (lf 6272523563778688778248) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691192343) (lf 136352529055788) (lf 909835981346619452) (lf 3691192343)) (node (lf 93091568025198314593337364) (lf 117653515894824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401625) (lf 1004411577950584844) (lf 5973401625) (lf 5973401625)) (node (lf 17249018049) (lf 909801898499457032) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230805) (lf 1117004870861127756) (lf 121506572230805) (lf 121506572230805)) (node (lf 136902151184567) (lf 837769590141796396) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892515) (lf 860285396503117862) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 990868890010189836) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 765693305077186580) (lf 1597573)) (node (lf 1826977) (lf 7600761199080276983824) (lf 1826977) (lf 1826977)) (node (lf 138001260109995) (lf 131954818023468) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 1099000915765919782) (lf 7986815079) (lf 7986815079))) (node (node (lf 900803497552822404) (lf 3449251) (lf 9002839860469435924516) (lf 900803497552822404)) (node (lf 127005875298439) (lf 927825091356885016) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646790) (lf 900825491073138746) (lf 1646790) (lf 1646790)) (node (lf 16443662547) (lf 122609103093828) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715081) (lf 819744752848519196) (lf 7453376411968333201450) (lf 10805715081)) (node (lf 16107552912) (lf 1080949679992438812) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052682756112) (lf 1004379691844468744) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8255332443) (lf 6567779555349635563528) (lf 8255332443) (lf 8255332443))) (node (node (lf 48932092846089) (lf 963869287243235380) (lf 48932092846089) (lf 48932092846089)) (node (lf 30239992635415) (lf 1080963973643681832) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 860288693830090772) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457297) (lf 7453223273088327909388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 891794094777925652) (lf 1409392645)) (node (lf 4362346521) (lf 9150395787665754980368) (lf 4362346521) (lf 4362346521)) (node (lf 33538661785629) (lf 9150395804158429397038) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282196226605860044840) (lf 1099000916034355242) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7453250302387237781643) (lf 89619861667856) (lf 909817290588504100) (lf 7453250302387237781643)) (node (lf 10920724715757726105608) (lf 7527091320773662916632) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 113813212455051) (lf 8043699256020504772672) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712114419) (lf 122608834904134) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 107215269134376) (lf 1098976173398622258) (lf 14161240211)) (node (lf 133602945179827) (lf 9150422815860589019164) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832787605) (lf 122604673859592) (lf 14832787605) (lf 14832787605)) (node (lf 1056879) (lf 747672310840082440) (lf 1056879) (lf 1056879))) (node (node (lf 828750302635278484) (lf 927843788759089210) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925142) (lf 119860189937704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 860278799299035172) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8117333081340843999244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 1098959680724205588) (lf 4764852231)) (node (lf 1368227) (lf 8855364976076177129488) (lf 1368227) (lf 1368227)) (node (lf 12953526433) (lf 7527136372163099492404) (lf 12953526433) (lf 12953526433)) (node (lf 1974501) (lf 1099000916571226162) (lf 1974501) (lf 1974501))) (node (node (lf 112710479093893) (lf 1080971122617221136) (lf 6789203551122010554406) (lf 112710479093893)) (node (lf 129204361715851) (lf 981894680130830360) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688525) (lf 1117005970708299854) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130803) (lf 122610311200856) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925139) (lf 105564055535660) (lf 909828285704781880) (lf 12147925139)) (node (lf 64324987412517) (lf 8043744272225569259548) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557713788950) (lf 1004392886252634124) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1958079) (lf 828737102253850632) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 112163609403468) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023605) (lf 864786790262095916) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 945860936114782244) (lf 942183) (lf 942183)) (node (lf 3457321) (lf 76971720015884) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 7305676355290286866468) (lf 22541666230281)) (node (lf 125355399856260) (lf 837753097467265048) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834057990151) (lf 9150548929844295155764) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 12818350140) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 878307490654584856) (lf 6789203553321033809962) (lf 13892722831)) (node (lf 11142112669538808283150) (lf 810733698323644444) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 113813078204559) (lf 9150666036628746534988) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926621024345) (lf 630578719186059272) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10268893331) (lf 864786796906020910) (lf 990902974870536252) (lf 10268893331)) (node (lf 134702591025331) (lf 837765192095219752) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 1004418175020449804) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 1098953083654569992) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 1080977173353726030) (lf 121506840682637) (lf 121506840682637)) (node (lf 136901614280857) (lf 963870381587218476) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990851) (lf 105014501015590) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 6272631656766815633428) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 9002776801278559600660) (lf 1597575)) (node (lf 1826971) (lf 109960826781712) (lf 1826971) (lf 1826971)) (node (lf 1126004372998078618) (lf 981896874993221676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911047) (lf 122606955495466) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3219847) (lf 945846087204700196) (lf 2885787659)) (node (lf 1035927981061849222) (lf 1116976278525018136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490503816) (lf 918844287629230138) (lf 13490503816) (lf 13490503816)) (node (lf 16846315731) (lf 14965997636) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 918820090991108124) (lf 93465468403754) (lf 5570207763)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 12470512453668972421186) (lf 1004392885984198664) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056411) (lf 7305649318299359805448) (lf 2056411) (lf 2056411))) (node (node (lf 84628054252196339615170568) (lf 1116991674574110772) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957927) (lf 918836583665713192) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 105013293121556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 9002749775282748817420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 990873288056471572) (lf 4630683653)) (node (lf 532513) (lf 900825488254566416) (lf 532513) (lf 532513)) (node (lf 516151) (lf 1080973873409556526) (lf 516151) (lf 516151)) (node (lf 1958123) (lf 122607492366386) (lf 1958123) (lf 1958123))) (node (node (lf 42333143965709) (lf 878300893047848976) (lf 945846088681275428) (lf 42333143965709)) (node (lf 1400875) (lf 7527109335172172431384) (lf 1400875) (lf 1400875)) (node (lf 129206509461643) (lf 9150512907644345892928) (lf 129206509461643) (lf 129206509461643)) (node (lf 2040053) (lf 1004423676739420234) (lf 2040053) (lf 2040053))) (node (node (lf 15944596496403) (lf 113260637044776) (lf 909828284765143096) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 918844285615964188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14765670548) (lf 1004413776705437704) (lf 14765670548) (lf 14765670548)) (node (lf 2105591) (lf 6789167505832317108232) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 1116999922454822970) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 963882476215304232) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 860285396368900132) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 9002812825677532119052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 6789149506826970382372) (lf 10134560903)) (node (lf 29140078370853) (lf 9150666003643397701648) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 963880283500363828) (lf 581699) (lf 581699)) (node (lf 131957100675276) (lf 122607895085112) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 918820095354028164) (lf 89620398538776) (lf 828753595465138214) (lf 918820095354028164)) (node (lf 1053944578863022218) (lf 7896125281440327368728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 1080983770759037018) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880279) (lf 134155384815704) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876933) (lf 113260637044780) (lf 1098979471933636664) (lf 10268876933)) (node (lf 64325524332597) (lf 95660598984744) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 860285394758287372) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034753) (lf 74771354583048) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 117661167280214) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953443865) (lf 819754091852234796) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 990896932388569124) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 909804095509397516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 765702103586127908) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 927825091356852248) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 9150422830154240180278) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 122609103093820) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 918841536568459288) (lf 828755793951522858) (lf 13892706439)) (node (lf 11745452199) (lf 918820090991149084) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 9150566958536455831630) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643491687329514818043960) (lf 9002641686692668473352) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159251) (lf 981880387217866798) (lf 120953259130940) (lf 12282159251)) (node (lf 101716973625493) (lf 1116988373152940072) (lf 101716973625493) (lf 101716973625493)) (node (lf 67626206978123) (lf 1004423672578670604) (lf 67626206978123) (lf 67626206978123)) (node (lf 3318163) (lf 6789068428839538032652) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 1080983768276009050) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9150449853405433594008) (lf 918836583665713196) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 1004411579695415334) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 738671708655091732) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p39882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b65208b3f017a303a505ca6f141602f454f526ba4d6065c0c98f7ea4d73f1c0c88f84a4d3180c238518589ba136c2689184a4cf3cfc8098193220931368d3926724d2311c1f18c4ca4d30f241e88c58a4cf469c5588aa507962a9a932c04d02d5498e3a3873d0e2149860be8566a4bf083c10c81b4a4bb094405182d2a4af095492b482790b2209a92dc20f043206ea92cd1ed02911e8642c87a084e7012c1395257809609ea92ac45d09be077c8fc920924a720a43d1c80f0f4546c631391b0a48709541c29242a4a31fb43cd524f81c21d9c3ac524d88ca17042df8494a497064c0a45249861202bc08084c4a48f028c16847ed913a1fb2922c25506fe490e0268278a483091c0dec0f7023106e60dc8211037948fe09c8532873710fc1cd523d8efe208290dc43b243511be01a846ea4771194033810109290a7612b806d060e0a7291cc39f23610ce601591b706720eda261c0ab098548de0e681c9098548d62df91b90056071c1154a4b8a2a1424525523390221f9645287e4a46308541138118a45f21743d8c8a10f6148b60be81ba81c31c7438d85fc81bb037400880e0a457095c14e5229815613128d8c2572361489e0e1858889fb170408084fca44b02ac26352238c86197a910c81910c3218c430521f809609da90ec43f078e486e11f8454a43305ec12483ed0375485e38c81c508211c962228725242b19ac3ac521384f2483e0268546a4171afc39942058d4604e419f42038406083c102520986b204740a54c8387be0f3464152078c0a09ba902c61d00b611f28ffd19b23f701f43c2c7c50eff227c3c2426da2b609b47ac91fb0efd47f628c853c8e271c843ac470f8e261cfc38751fb806a45323bfc77f08ba45323bfd14d240a209c3bf87cb0c1e09b47ac860d22ba17fc848824d05664822411c847114a1e923edc2ad21c11de6159919a8eeb20ac40f426da3fe45341368775220a02a405a92128eeb09b4265860f212209348a6920723fe027401080110c1a45742ff85e70bc64504171920d0f861dd43ed87791f8e02ac089915701c2134c31e915905a607e42038409072247ea3bcc26d09b64532136d14d0c1e424490391ff0c1a45742ff846b104e1dfc3e5826d1f8e02a4907910484db17fc306915d23fe453423588270efe1f2c41187790f1e183c8489207003248548ab826d220a47f48cd82e9228109b6413877f0f96207c3ba87db0c1e4244126914d013a00642f385df04da0b9431e82a705a2482c8705215849a027401080111cd239ac05a80b3015e441417280c923ea09c40ed902f068a06ac0b5446b88ba11aa905c2ef053947fe306915d23fe183c84892152416453290ac5e70bca0db41ab902f224a0114096802aa417482c3e5877f104e183c848804108ba4812909cfc709aa455a905d20b0996183c8488041049a47fc2ff826f04e247f488282e51f8e4846021811301b5482e30790910082117412691ff0c1a45742ff920b008601147e3902f06da47e4413877f0f9647d413782e523fa4412905c60f2122010412691ff0c1a45742ff85e70bca00ac23988270efe1f2c908910523fa09bc1b6920aa4230104907d20d2281482e1ab920b205d4836126836905c609c2905c12d224911ce22e8472a3ff47fc903c60f212201048a651ffa40e47fc03090e1049e18348ae85ff054e482613783692281481e0319155229a1f2c3bf882708be48162ff8470a407179c2f082dca3fb179c2ef82a723f91dee3bd888b0d6148063738187076d47fe3079090906b20d444e881ea3fb438417f829ca3f70d04892426d80760944172860b04d906ae0d581a5045547e6303803f08e547de08f814aa3eb18241b68270a3e71b9c0c38566a3e308cc10685cd0f72229442d51ef829647b63e4879f90f21e7a8f5c20d10a622843dd51e982e21b448f3c1a10e0247963d688631131478e21f816f0da60e748f0c7010ffa229444951df8e3e166a04dc0a901b1026604d800f013147768ed81ad02d5476e094822b034e05aa8ecd043070240b28ebc0a905fe0b728e4c16b004204a408a80d8825304ac094822a8f9f47243e744fd8cf613f28eac5c10cf614028d2c25b06fa46928e9c17b07d206ca8e8c5c109f920ce42c8832a39f227441a51cd8c2246f2415c7751055472e41591c9913a21ba41bc89d0fb520b64168836a38f05f41154cf98af2152c67c48418ef62102438c61908f51dde3bb88708fe71dec3f9482d8eee20b28e2c25506fe09ca41fc839112220fa3e8c89f0fa1470e12a827284ef095413b51c1913a1f3a8dfc7f10fbb22443ee51bd84aa09ea8ddc61b0c691e5e4408796a37306040c2802aa36f060c0bf802aa36b05e40bb802aa3671c7c0e6859aa36301b414f51af8b7a12cc27e44538876114a8d6c375025a0cfa8d5c0bd021946a68d483d7077e0f4c5cc51a9a35232141e08baea3530f141ed8b90a34f469c8d483dd078a2aca8d4d1a7190a0f0c56751a787ae0efc1ea8ab8a34b04b434c833ea347084410c820099e32b942b78cf0a34307240e684c6a33f07bc0fa822aa33b084c10d8200a33709341365129a252466c8ce90a7069244ba894d12906be0d1c1ad908aa33b0d341b19082a337466c894d12906a60da48405129a12e0d3c894519ba11a44841ab9144a333145452051978a22291a236c45d08d9) (ReplayFast.packedGroup 6 0x96c94c51c98092472219cc4470671481e2239280a3eb095c94e51e988ce49228f1c2552425475e2b891e8a35700c49254c8587a2478a4a5c22f235524de2de92b891ef00d493448ad8e3a4852455c8f7129522a612b92a8914f110493e48a5926e3212237c45d08dd228601f9254913f18f4923487188be21c244ec03d23e9225e304920c91230934903488b8eca4872440c03f2411218e36c870890b31d9c905485584b2475a134c24d04d1115621d845485f7110417d42cf84a20b3a169c25105a50b4612882d088f3117c23c447d88be11f21cec43f07390a3e127828e8517093c145428d849e0a32148c24f05210bf622082fc85ef110417b44af88c212ba17cc44105f109be126826e84d709341354271849a09c2198c25306610cbe129832e88a310ec228444f8876113a226c43b0899207601f846c8a47118c291447b88be11ea28fc4630a3d148623185208f7b20743de481b903a206a403c81d100d1f6640e87d8841b218c10647b790c61eda407c86310a91e6643187988f5b218c3d6400d901e00323e6c80f0f991e4e40787928f17203c3c547f7901e1fda3bec8590ef91e4642c879090872164421487f910221fa3f4c8810fd11f8644087e08faf22043eb47fb912e1fea424c8971091214e45088529017228440547f991421fe23efc8a10fbd21a645288688f0322943c04851914a2142423c8a5108d202645288088ffb22943fe487990f2222a42bc87910ad213e43c884e9073224441c478f91221e3a41dc89f1075219e44e88668ee722743b9483d913a20f239dc8ad0e75228e453873a90db22ac39d486b91521cea434c8a30e75177643485dc90cf219c2ee47c190da17723dfc86b0bb908363df820c8f7b1f0410647b98f7a08323c0c7b9041900363c0800c8efb1df400647738ee60032208c43d0821104e21e8412895b118425644b188c212c2255c461095514962318524a5a3096496852bf847e4afa95ac4452569477e2de91dea51f110c947529784ae4a5a930c5bf24c14a462229290a4f7035493d52f587e649fa91cc627247109ce12a8272a5e71d9490d525d8c7a497291bc467246d130e23384c2a47f1a8c91f522588ce48928fcc45d23f1485e21e9216a453119c914520588be48128d9c5b323654bc602691c486131124184427584aa09d2280c5c10a010b6612c82d885bb096416e42db84b20b6a2ccc5bd0b31132623384c88983119c26051ad84b646b227dc5c109f513e62e084f889ff170427f43b5888e0ed21dcc44707710eee22383ba88471114211441d888a107220dc44508350a7e12b829e8537095c14d42a184ae0a8216fc25905bd0cee12d833a867f096c19f453388d214ca14cc2570531124e23284928ad716fc2b545698b7e15a22b3c5bf0acd0ece22383b2876f111c1db434384b60d0a19ec25b06790d0612d834085c30964170449588ca1252248c46509211236232848c891f119424744c588ce1312263c467098d158e2df85628acb16fc2b2445b8886116a977c66f235d167e2de859e8b3716f42cd459d8b7a16728d0c46723414b2623292c8a547183c90f527584b249d22fdc5fb2545490e3089242a3e716fc8f9420584b60812900c44724014bb6022929b02d54bae42f87a9912e1ea2105c22f017a46ac10581e4a5d305740da429d8c4e0a722c8c59104551eee3dd820c98ef15bc63b52e7807e11c2972d25308e14b8e08f92a08fab225c3ea52e1900a212e431884a9003225c40052dfa5aa1aba96ec1cb03f509e614c829b001e177c13c52db807e4b6635792d788e24b56413888ca5a7047495052d1860202b416e52cf8f422232966c6510cae17f2965c06100da1272964c06d0c4e1252963c25b0e421c6c1a140fd81fa03e4015447188ba11c2962c0170bca09da961c5ed003e48aa95fc7650b99292e2878a4aa51b4afc9468a7b07922e4a946c3df25194b0638f85b30e654afe5628c81079a2e8a95ec255008e4a5c95dc5df04ed4ae60ea80f104554a4e11f9292a56f091c0d952b58e421072959d00d21d207747d5466b8cda19ac2fe52b1888e05ec1d952af838e00aa786c85f112b225c44a4937926e3c3453c83cb14e93c361f183d1172124de1f283cf07c22aca47bc8f711c20f8c49b48f787ca0f8447b4efba55e3bec0f081e31dd13bee78681dd1df54abe7838ef503be3d8a956c0612557011404852a985fe0b6a953c7ed103d4a8622e803f0292494c2384c85990a4a82952c4690a85300e6018b3d166e109c58c49d38b7e1b8c24285689297252c4e983df12154a4e3b285cd2442114a601d293181a10a460152a38bda007c14f441f888a107a642cc8507be0f245cc4c85975e0f3464252a195722a1c1e38acea53f005c00f8090a53b4a5494b529b8036024294cc34300560b540e98420a52f018414f52958c4a18843ac432d84a60cb2949c42f086a3272948c721083d48563b49214a51f1dac22d528d956a0f1c562528b8c1e09da944c61900aa4a1e31a807f250b21d43c4c8590f11467e3a98751233d4a0e12381baa5030ee40bd8183012d49fe221824908b549f607382fca4f7090c2dd9276884311142105279888a1c8421052778396080293ac64f016a0b7a13dc2550c220dec13d5273849e014c14852718c0618d2166c251013e0b32937c6790cea17f22bac54b0ae9)) (q (ReplayFast.packedGroup 6 0x14c01a807f27d348f423653e783ae1c9c2cd53e58ece4f8e35f870ca7c303c4079802aa7bf07240e3930f8112020c015494b92964c3c22a53dd8dca0eea9edc6d502ea0e729ecc1710da2155a9ebc31f0d4e0e3a9eac60b08e1201e4038864a7a746dc0158335076d4f46671850919ad4f3e2848b44a79b15cc2b6856315a94f2e11981c30b4a48be91785cca7930f440b786d307394f1e3178c849f0b07840f18f84a78b061c2b553c3847206829e0d3bf19ba15cc56a53bf8ada15bc56d53bd84724cb29ddc6d10df92fde0b7817117ed4ee60e381faa76f15cc6784133826e04cc11553b5826a482252cc5110a0629629cdc445039608aa9c2c0ff0cde4e1267fc1cb0841297667f850b14b94d2e2db934b273600aa9c1c2dd0ce64e0a52fd3b514be142c68053b58a2a142452c53b38cf6040427f53b183924c7607d931ca69305d49a453af868a4e4c89453ad847e4c2e16084270e32071498584131017202c40953ab81524ea24d0c9a108e54ea632282dca74f48cc17d53a5847e4c2a99bc719266d4d0e281851114854cee2878ccea663072c9485325a686075c99d84208a5b16d438f84b3264a19742cc821b0a5a195499884faa74705440af802aa743010c06c539f8f721ea40cc539d80a60a3a9cdc1c702aa07f29ccc17104194e5e1909216a72704b419d538f830e15a29bec17d0ad14dbe403873aa6af072c0ff53498daa0e6a9a1c4b903aa1672981c01b02d531e663c81a0a55f07441154c7b8b3a086c8e84c798f521ee263bc04901b131be0be921298cb1ddc2ee4c598a4e47ca629c47317db031c51bc7931051268631a899f8eee20823dac7b517da28dc4d0899f26fa090c62c8c7301ee19bc27f8c650906314c06580d126dd314e07b8243037a080c8d18201008a08740e48c5298b31ed41218bed1342267c2818c6518de035461bc203233a080461b811898a7170427f822b09064aba51bcc7b0a2a28dc2848c730f6a090c5f689a1133e143c6378c6501aa06f41018201186f0114042937297db16e43da4b8da6861152592c04524d200aa43fd26901211ed6629937d0f6a3164592887f18de16a4287850318f6319463980f70cde13fc241848126ae31dc187811324562e341398f6321d60a94851487fa6061ed462c8b2526fa30dc5f68435019a034c05c876518a608c42848c6518e603dc9a4937b0b4a31e443f9324986f1ed462c8b2526ae4c0c6298b250a1231cc9c785a5186d4e3e2848c730f6a31645928231261620643db880f18a6139c25184b318f2070c0f48587027a4bfe28c853e98a71ed462c8b2526ae16d4637939301721ed462c876525fe31ec2d08b2504624dec9c781bf038249e46295395886a4dea9c9c5a10f6a316459285b518de31949ab8c76a7231ea440a8454a71f02a49be850318e60c3c087866f05ba4e0e32791d0a647188c2494c77a6fa140c6398c7726454c9638f9324986f31e425984e68f6b4df4592938f01720c4463d824b088626844cf82330a1e1d842848c6f18ca31cc06980cd0b8203dc5f6928f0616044c9c18b8d04e630dc11581bf25fe21fc3da842f18a6073c01584e3090613ea43fc9a1133e169463c84e303a213ec241802a8f6b19940f58f6321461ed4159887f0d054bfe28792fea71f4df41858c37062231ec1258443164a26844cf850f0a1231bc6328c730b8203dc0de808f010a022c5f6928f080216d427384b3096a12dc63c91b700560b742d2822b039e314c9c6c42f058244429beca370a2a31ec288937ca71746c424f538982f606da9c3c61104e94cee16e82d90c9e4cea901d1c304ea00449015385890613fa9c1d1b5236e10029c0c65b06394dfe32d80dca6fb196c637537b88a607ac9bcc7b710314dde9a38470a6eb1a74374523581a248d29b9c1c7039200aa9b8c1cb24f14dbe015936d838e05540ff536ba58214e40ff53698dbe1d629b3c69d0eb14d9633482faa6c7091493b5361809a46f29afc63526bb1ddc3e2535b807603229acc04d03654d5e21a8beca6ab477c1029290a6a71d2421053518c8a0b6a8e3c5bf238d4d3e0ac814f00554d360ae81b8a697035c0b281fca693070c0e08c79262e314a9a3c7cd1051162638c84a50b114d162289343a5f206829a0d1b70771167e393859ea67f1b540ba8558a67b05ec1db533b83ae167299cc1c50e32104a99bc1c50b114cd6109822103694cce0bd83b8a66312042fe532f80c248aa996c17103414cae0e6859ca653189c249532784360462992c4b30b394c8e5589321811e490298fc24102ba07f298ec4b7016d4c6e25984fca63311d424c53178966075c393859ca62b1d3c2b4531384624c463b18452a61f1e6440c530d8b7e149c8d9481785da1f8440b530b8eca114a984c047237948be91781eaa60f1dcc3cd8148a60b06e40bd83fca607196c63d530181ee4bba97fc5b518dd4bf605580de98ef140c2878c7318f603dc337831109fe316423f8c772525221640d8884a5f71dcc40f52f98f5a206297bd26901294ba633482fca5730af434187d911094aa64208824a53b20843bb86310cfe0c7294cc4e501b94a063078274a4fb02b405a91d0a4d3017402f822aa4ab1df43df524b841a21b2924c66f09fd491e00c8090a43b181c96c521584824ba2909c47f0ad1483602391c2a41704e43518340a413) (q (ReplayFast.packedGroup 6 0x12746285471a8e251d6a028d48a8e31a9ca398e191ab21114223844928da0ac4a3882990536501400c85e905c21274692840918a151ce6ac94639d22513e752945b0c32111c22182b30066015413787cb0f8a1e243bb807f0c6a062c3758c4d07fe397271cc34528c638e46e58e41069e39da71cc34528c638e46df83471b86513ca0c542b831650aaa27ce39068a518c6df8dcf1b120d446e34dcf9bb635646e794051a3a015401a8de30c3211c440f85391056375c2a5847c868f0d1c6e34e39868a38e470c834f069251c40208d591d1239ec238944f280a34c2a38d40528223b941598d4ca823111c2219471282239baa38c2b31a613866a318e511c320acca028d289c333864a28c04128a13866a1b8e1905c638f271cc34528c61a9c1ab83631c7250662238443283151be02082b3289e11c2a34c445088e1124a348298a8db0104a35d37704dd51a600d83430bd60a6aa33c05528cb064403f5463888a111c2249461867a0cec2f5801b054150d622284471d5250d4720545f81520b82a2ec09f018d516ea028d34a8b33564223844905320a6ca028051003217a469c8d3d098a13a443854579ab2111c22486130c320a840308d38a8ab501469c5453a80a3492a28d3772335513e019861900aa1124221882910421e2c3bb831b80fa0c6c319544d888a112432780b505c1512e0198357112131966328634a76f33c49db8ade9bf718f42574cf18a9215b467848418c020d646fd4831908220c2a24c60526be2242a1cc6010c6a21cca16c8790d514bf63c2919a9c131d14223875308863822944c6010de24a22706c0ef0419382620183fb0d8a1c22700c11d06aa50b26fdc68d1a4136de42187ca9b1b1df43e54d59888e1124313806d054130e661c8d591dba1bcc76c4d598df21bd47724c399cd239bc3788e72985f17a400c82a0913b190c9124385870a38342e18e08870b0e146db8c2f068a30e46fd860b008209c43e5882708e637eca1c889d1b1a136c2668d591c0201240fc92fca87337ec2658c39070a36dc61783451c2b182c02082711c231f2c41384729c0b065c03f4df7a6ee09c26f7c063092537ae051863d096130e6a1c8df6913b0e146db803d049a30bc1a284490886381470a86091bde227413794371bd60b941898d59022630e47084def9c0a38546f783851b6e18246178345288f1dec3e45259a4b209c2690c6f10d5d30e61598d209543111c224844318720f445504e058d9630ba6f7c68d1c0a37baa22c18b0805510e2228447288304e435183429c0b111422386890d160d0c09c8e04a87f09a43c780c6a37f000c00282d3237e0cbaa1cc3851b6e0b8ca1c4385a5460e12a1dc113062550be2228449285d37ce0088276870b3564a1d8df3185e111410a821d088e110c6fb9441287e0e146c681fb03ba2c1c58583cb0d82300aa1fcd591bee5104a1d8df3042a08742238443287e36340fd81dd160e2c2c1e38af4a87f38546ac9441287637cc61787450ea6384438586f3088a110c601943f02b62a7aa20c2e7287150fe2238443287b30341e48bf8a87730bc1c0837306fe37dc70a8def1b1a4a8c6ac8dfb03ba1a3408e8c2f068a22043cd87ed065e1024a1ccdeb286f11142249350a86b1a6419e5433813e03223e3c04d23991e3e3c787c6a8631bc43da542f81520b62a16c14923da2242a15c6eb07fd50a630c805508f9509e01e814923da09baa12c61924e1507e02093d4a83b1a440938522a82b06540a4540fa82a09baa04c8790d5d30bea078def281230baa0bc271282b1abc43c87c8a81f50546db8c2f069e37da617c4470892503c6178445188a2f7c16093511bd550569c394231bde37eca0b940f088e110c70a94151b1a507c01f941d188e1a3419687f50fda1e8444381490d5e062c1f183fb1be5508e2228447067a0cec2f19421802646f2a0ed40906b237baa0ace15088a111c2219393282a37bc1a68df32833504c1fe54179c22180c6fd540fa83236dca0786051c21503e2238443283a0feca0b81af1b1a507ca0c8db7007a062ca0781490f3e1f241389417283236dc22484430626044c6ac82e91bed507e22284470236047419d8deea82f348470894191b6e00cc2238443283a0fec0c594170dd6503c2248605056622443e587c50f121ddc04086390637041433f831aa5c34b842ac541da82e1d143a9870d0d7e505aa0dd41b078e0f34553541b94e60f245c25419a81e088c10a84432836490c3088d8d237a011c690940d283237caa06c223042a111c221940ca837504ca0b54198366064453983c7154d505ea07844708861ed41fe8df307960f3c5c254159c2a111c2218e1128261ed41fe86f31be5504e3a287530e11503ea048def088e110ca078db706920d5c6f98e1528231afc1fe540fa81237bc3a284470ea6110ca078e15069a37cc38483fca81f50246f78223042a111c22192430c2236348de834b008e37cca06c1b507f5502e02391cca8131114223833d06764e4c2f18699002636348de8e1506da36daa03c3f702c206daa02c4470892500e0308298a7b315c49ec53ffa7fe500628a850914854ffe523850b19a94ff6020934788d64d1c8cd53678d424d9a9fdc03d04d14fe635c86c724dd4fde04793f582fa06d29f9c0d527e3090c10053ef80660abc304836327db01fc3c2826ea7d7) (ReplayFast.packedGroup 6 0x349622384452726506c8d28ee50d120d143584d15888a1124a2f43ff820e0a8c1528d2c8637041c2228447054e0c6c02083ff27260d146924c2f8de61aba1ffc31b1a2a3544020845d020e186c1538447088630bc68c805311ee207c414882123821e2c3e68777051e01fc4489271078a062c1a286eb07fe365a617c041020e186c153847110421ddc61786329a2b0c6c68a8d289a631a2c3584d298082041c1538d25a6ee224268ac445088e0d141b68367067a1a64746431b863e1114223831b068a4e4ca1a836d1b3d30f6271889c863735ac08382a7063609aca179462863735ac18d8d350892110ca1d4c2f8cfe1124221811306310c6e3e287770f961e24083861b054e1124221805300660c6a083c107185d0e162bc84b0820f041c61e8e19070a0acca0294691a5130be70c83851ca2386461e860504ba34c426583851c7222443e187cb0f8a20ac3c488270eee30bc239945a985f386461e8605070a356442692bb1d21213630c80550c6601f4286847a8873015471a412380fa4a143194107870a349408381231a2a0e146178e1905ca514a091ce191a4a041c1c28c2f024630f43028ec12575048e6b582e51c41041e6928eb51c3230f4302824d070a356421c8d3900e20acc8cd87c30f961f144158789104e1ddc95d8e911ad6520422f86191c4a51e423e807d0c6a08d40b88773020e048c09387bd109a4f6269cceb51a723ad470c8c3d0c0a34c426587cb104e11cca2d83849a73386461e860504ba0e1471c82709a4b0e14a028eb51d2a0e146178e19187a181469884cb1ab211cc40f91cf1d8234e469284e31a7a028c31e84eb095d3b0641487cd070a3ad470c8c3d0c0a09741598e3911213a561c28c2f1c3230f4302825d1a62132c6ac8e911c42501469a84e31c720acc74a8891014618f427594830f853ad670c83851ca30104a274d15a80a345271ac4eb08f530f61c29405070a356475a8e1904ba34c43a684450eae089c10e8449088635240198e35282213942718e391d4a16742808ec109364aec2758c3d19a632bc6508829047e1f3498582709c6b50446c08e511c320e141728c2f1c69504670c825d1b5d394670c8d4900660e14a2a919b04e20abc1a294691ca20d5c1a794111dc951563e588271d4a4aee70c80331a62132c2394e19a576515470c947d1b9535c66ae944d1ae1521630c8632a907473c25754819a6a01547484e199c324aec6e5482d905a12ba95dd2bb070938661c28e192576378a70cc385257611241c2844705360a6430980510c0634c4265940508e620843bb84431a3a52046e194830cfe18c437583fd068a3862a41c44908860c52a40c8210eee20a43c5844708860ad4a38807f24e20f8c5c8547f823e0522708ce1104dd51f602080351a393b4608f8445088e510c1a186991da151ee08e811f1b7e510c6eb5479813e0284710944d1d2951de1b1826ea8eb00d4238923d00f934c61c292bb1a6120ce41987bea8e30ad401a882910421e2c3bb807f07a249c2a37c78b00fd51661e883e317e14aee22384490532003c223844925760a6aa22c00f04ed30be222844708920b6c61782d89a6334c46d7cdaf0c0a180c6e54daf9d4a182c6f14d31870a34c4a028daea6bf20043dc4dcf8892110c1894daf9ab23ad47528227088e11242218299053600642f483152492131424d8ec109d613346634d31870a373c6d78e39288a0e1469886eb088e1124a02829b0c264d7ca2c82b30d8a3532a2cc04128b14d7e3608ea89a631bac2238449280a0a6ca3486131a6234d472082b326be512a698c0411a62516613787c50eee49c2a22c3851b9e38e4a3894451c72373c698946ca8af19fc32f4d31808211741268445088e1124159829905365014a349457003217a469482e10d1a349469887c31056219c31e94589a63111422482e11a4a225c6985445870a51bc1c29445289e09baa22c7c50eee0e146ac8e910c32511431a54738bbe17a432f54458f961e241c28d591d22111c22186f31cba501469a8033288a3892a38c3851b9e36bc71c9471008211c441487cd04de0acca0286cb1a9951c63658ea8a8df0acca2d54639c420b8c73b5455a80a0e12a27c03328b5506e2228447025a0d0aa09c171277650368f2819c9b9f36bc71c8dcb1b9e3862a04c67f0c6539ee32192289c3351a473d8dbf0316058470c4e7b888e110c45284031b85373e37594051a3a51a401a8dbf0d8a11c46f388250d1a50226d7ce391b5e39eca068dcb04460854a028dcf036950366d78e391b9639ec6ac94051b9e34746c48ddb093a064c5544ecda8362e0273dcde31bce504c3da86f11bb538669698d889b5f38e46ac8daf1c323ad4748845d0082501473d8d389c33111c2248443289e38647728ecd281a062c14c940507fa01446a493ef1cdd50362238443189a0ffc7374ecd8e8a1d4ca0c870a9c331d143a98e190e12111c22183fc9c4b015403f4e198082117c3a287530e161ed4a028e7b1a9a1bcc6964daf9c723564a318daf007a38e46ac845d1c323ad47128e7b856609bc3e5882711ed38966ac94549c33386409e8e2528ea51b41589405281a34b2712c11d28de4a840c98ed89b5f38e46ac947328e201c4712946f1b5e088c3a98569093a3b6462f854b0a723b32712c0711c3238e46ac94371c4a356473d84450812)))) (q (q (ReplayFast.packedGroup 6 0x4e7269ec6190c6934a61cf833e9a3b1e8c0a44d158dce4f1263fc48d092a018c2504c31808209c2599c03900663bda142c127069e0cbc14282709543041c2238443054e0a941fd81af1a911fc66af87f1069e359a41fd2a908e51fc66b3860b00822ccc13887c30f961fb441385390a7611cc6ba8d7d0d22049c269832f081235c2167c34706360b3c020860b0fe220fc6af8d511ace2ccc1aa811d04e21f2c3d08c31029520fe41f8c7f069e0d546cd483f8c1601046c98e3d06ce20fa3f8c7f1154231fe3058041107f4ddc41f4aa18fe2182c0208d5f1ace2ccc6c282710d1a511a3f8cc7f1b260db472a42cf868e0c6c1678d6a8fbb0a9c75242cf9c82041c6cf8aa1072a397408e8355007a39dc68a883f0ba2174ca178e2105c610249fd832f04fe1fc43ee82ce9a2b39046cf811d06aa00f43e587a10292062c223844307f6100c362838e9543041c224844315420a94a1d8d34954304741aa803d1a2a3aa473b8d1d154209a268ec11d0f861f2c3f687a1065a052c34881e11d3214d47504d158c121a34137832d050b1fb43e14283849e0a0c1429254993708c49bd4c7f86ae0d546d94c7d824e1a442924c459c1a21b2618c1e10e6235f2599c2e3286e3572550c2e3285e388244ec19300fd002e005832e907f041c224844304de0a9c69483128e8b206c44d4347863636fc6e58d55068e1d1441f8d891b8e0d440838445088e1124a178dbb081230c444e8c44907f0c6c6e58d55068e1d146e38dc31b7e2a8441f84091a2920fe6e383531bce1d34222821d088614e429d8dd70b362e0c0ae883f193610cc5994b83888e110c1fd4aa1888a371c18d8dbf1b9635541a38745285e36ec2048447188a041c2248c31113b09fc5c147459b7e22746c48d151b860e0c6f38607068a371c55081271bae370c1c1874d0e8a14dc3994aa188121a3419787ed110e1ac244ec13d0d960e3a3fbc32f0fee1f02421c89b1036115241fc5770e6230f46ef85791ba51fd634683590c0e1ac21a3cdbf020e0e546aa874d043a34742e986071bce50bc6dd834718fe2a8463e8d890a72375c29d8127107e377c2cd832d113a1fd46e988431a5b15e42924c7d823a00fc0a4925106592a86a178dbb020e0e5422284470886062c1f18aa118fa0b045f84c7fa85e36ec63f84091b8d31fe2228447188a1b1463f4d1d9b7e34746c483471a7a379c6968d411bad34b63468107072a049c6964d3d820e0e5429c8dd7024e34f26a0c5371bbe170c6ed4d2d9a5a0cb269ec5390a76375c6ef869109b20cb4953846a9a5b1fb444386af0dea376a68ecdbf023a0d2c6a092a0908b175c196431b888a111c18d8d3d1b02372c6aa8e65108a379c1be86991a5a0d0c6e18013004239cc06c8107020a044c68e8053055251d2739c215043a1cc40ff4845863636046aa88451a2b50bc6dd4845863636046e58d3d1aaa399468a8445088e0d0c08d94431bae1a2c41f831b288636046eb868b1a7a355473283451b963454a0d8d89088a111c1a180130236008401f8e8d187a15dc29288450f4639ca746cdd31d1a209426691f89d1b00fc3cf8e738296076c06f4d15a886375c345834508ba17c468a8dbb1d1a20fc3588887107a14942bb92251ba618f4739483f899613942718ddf1ba6028c31e85790a4a20fc2584e8da886375c3458345000a51ec6c48e8d0ef71dec4124e8d8be2375c345834508ba11cc26586b1110e012468a8dbb0e9a0874739863d1ba602ac44e859b03f2037a739c107049e219c30d8de29ccb510c222844706764e4c19e801300421a646f38dd71b96362401f86891b8e0dac3a687450e661ac4272888d01be1e840ed91f69ca306449504d819c7236049518d849c731114223869906f60cf26c0cd97254636046b18e3586e6508a6cbc445088e0de49c94d81842a08746b381fb077a1a9c22287450ea6110c6c0870b0de6300a69ecd3d0c02181c7524d3d863634f43018ee50c0611142238699067a0dec6f14d41832a376a69ec31f1b9650d41bd8ea886370c7c083831b0c1618246b594351d520d141bb837d285e397473b8d9f1c420a8c01e8d4d05c64fec3e587a10292065474e431b8636373a692c0130042036a68cc01901b50ffe9548522863734941ff810706360a8c69e8d191aa134f6083831b05460414692804106c209bc3e587c90f1221e403c8d3d1b2e041c020810505460d8413787cb0f1201e441387a11a8211ca6a6c11b1da1350626583610082044ca218445088e35046a6811f0d32052c1a181db1c33004c01080de9b2f510c0898d311a8134f6083804105460d8413787cb0f42510c6ba811f029206546bc431b9a4a01041ff831b288634f470c8d751aa2358c6cb8d2d1b09386668c8041288611142238e191cca365c7398699067a0d14a354e19a88634b42a14d9786da34e669c826e9a33041408381131a32356602994749a7b34a46c04d2d888a111c34c8377067934a608382a502263522692c3ff28860c7c0838d6b1d32367c01e8d251b9e34b469c826f054a34a269cc68b288d34b6082831f1a4a00f408394351d520ddc72e82a304de1f2c3c480791a53044c69a407980a6064403c4d25868a0db4a1a43ff86360ffc752428985120b2c43343ff888e11149c98375068a041c22484430082349444787cd04de0a8c1ff943b1ac5) (q (ReplayFast.packedGroup 6 0x3a9c30392ff02c214dc1398ecf1bca1a2c745804119de0da43bd52ff9dce3a9c3038a5d1b0616fc2de8db125fe150c234923f25a6394a97fc34506da4e9a8fccb230b4a31aa68ed45b0a79297652e8ea7007651f476187311dc2135c2df85bd1a3a3b3c234923f0a72394c6d8811d03be05146a5c79f104a11b268ec7c70e6202e410f931f1d4e00eca3e8ec31dc2135c52d82250b7e1d442e0857925fe3b6c2a58eb7259211b440f883d18fa394c8d283b907e2521c0f18e8a94bb3b0452e8ee098e713542394a5d9a3a3b9ca3e8ec301421f1c52d87430ea216f42e0816102be14dc7538ecf1db61c2426a803b0c0e11cc40f8c730a3a15b467084a1011e2972639c5c10b7e296c2a58eb72592384c127883d0d1651f476184610f8e14943b9805100a649346a585df0c2606bc43391bd1ce2129c6f286f506c631ca68ecee70b7e16f46d880372912522c234923f28d6394c753811d1a3a47e2a45cee71b62522401b8ecf023e3a9c8fc88290f4605241a2836d25023792a44d47d09a23b0aa43c5bd0ada2d6a68ecd1d1051520e2de85c1016a193c26454818d320d02a3ed1ef09c23b04770547b80320362a35c5bf0b7a48fc29b8e5306b236c2a34c3c5051549962e0947a95d3140c2848ae281db2b742878ae881d703ac07687728f8f51a48f78ec30f8e1cc452d87430ea21704a358edb0e124994252947b8ada2baa932c5bd14b61d0c3a88edb0e124992a35ca5b0e861d4476d870919e151a62da87c6a8c7085c10f91f704e607f2a2fc61124ad516e2df85bd265151565588d4aa8a716945704a6b89be11ca3e3cee114b61d2c3a18217043e16f43998a6b0f8e080461e8ec30a723b3c35f85791db649962b68af08f8f29aca27874b0e861ccc3e38ee114b608942df87510b823b6c35f85391d9e3a9c2a58eb72592499409683bb080149962e085bf2592384c0b59265009201146f28d831a96137c558c2a527d529aea27874b0e861ccc5588e8b1dc216fc10b821f0b7a17046d881ff03c20d9c1a88a6b11ba379472985a3247e29a476786550af209ec76180110991513e3a5874328771b2c39952cfa59e1ac23e3c74b0e861f1c39953cf95e2169453747c78f8e1b2c558537b842e087c0b381fe9563296c35f8ab10ada3b6a3e3ce711dc2296c11285bf0ea217049e787c71bca0d841a48db11ca6469476d853926f60ee23e3ce71068a184492b8d830f8e36c40ef86bf14de0f6c53053cf868a39c410b821f1d1608041ad93a784e637929bdd2c91d9e152c75b536581de4d92985c04704f53396020803f1bca4bc46d84aeda4a6051252dcaed0cb6296a576caed045216fc10b85c1149a33946648bbf011e126c6a5811925924a8c70982a51bc94aa63b2921b01de19a49d34ce5a3de3b0c2668ea694ab023c0da4a4d8b7e17046728a4d0a062952672c5bf0b82142c2888ce499df14ec23886071dcd296e52d8cef0b7e1704284850f19c933be2df85c119f6140c6774a5b95da08a42df82170b824aa49bd8cfb0a16336c9858a5aa6f708a42df82170b82142428a8cd114aa4c2e0478118a5533b042728ee09d83170c76d4eb58ec6113a576c5bf0b822b9c576850915dd2bb632d85c10b7e2b9c2de8aed23de2b7c2528ec29adf16fc2e08d830c0635ec9e7937b26163ad437586f91aca0e0c7608471103e20a48e0878b2876345c9548d6f2592356c6a08053072601fc0c58400a8770e0c11285bf0ea2170402281af080250ec1dd806125924f12a1dc217043e04b40b5853b04013b0602092431aad3ad69e7937b2616360c3018ec110ea209c23584cb23de3ad429d8d7ea617360c2df85c12616490c6b28d57054e0acc6ad8d17284701849648045035e4f1624b8096a6f74f3c6bd8d830c061d0c3a88d870e121bc49e283451aee4b64020937b1aad35de2df85bd0d121a2c6bb9411825e14ca9bdc3450c064dec1bc8d651ac24c2c3468ec10d5e4fee43c8872a78b1ed46b4836927894f3e6bd8d830c061d0c3a88d53007e11c44128879279e361c38486f127f61ed41b58d68a7f71bc41a286b2a79f354c6c193fb0d8a00fc30184710c1a20a43d193cf1ad209d46ab83672846052a9fdcd53007e180c23888290f465044a1d93fb0f6950ee9e7803f068a052c6b4942383c21cc46bf54119aa600fc301847110521e8c6bd8d53279e50449fdd3fb1ad150462b98148a7f7354c2df85bd06a2358434c87310a7e04e429953cf8b7e16f408d811f023a35dc6b086a30a654f168fb8d56a6f70d141bf838106e6354c6c38d61007e1a343bd8470a65311a491f532787260cb2985c2b1056a355c68b92bb808e4a2a954c8210eee20a43c5881f10562132928cd6f2592356a8fbc60f26c147be2de85c11dcb190c2604ed180c6123a760c6030b7e1704a128d6f259246ec6ad4eb589a6137c6b94ea1811e0c7274ac72703ae1082748c06d26513a369e78b409ce71db438847138ed21c4a732c99f0c6538f63018de78df20aac31a4ddf841e4c9a6ebc6011a41374e153828e870b028426b83849b7f12c42ed85249afb0ba46be4dbb8be20b7a6cdc523001211f26c9c36905d209c26c4c71f0b313616322865e9b030bfc9d44d7d86ce07748f782709aeb190c2624d718de218c26afc2dd0bd248aa6a8c64f098d10e630c84389a930e7c14f4d418c36) (ReplayFast.packedGroup 6 0x2dc76782b105664a6c72f8e671cc63984697845d09aa0284022806108e600ac40f896912c214744b2529b86ea1d2c10f839f238b10849c94ecf807218148cd87cb104e3b3c2388e969d9f181401c919b0f961e442de8b710b822db405084a51b57142c0634c538b8216fc9648743042e191417f88a92752027400c8299073e0ccc22d8313020a314c1588dab16da39fc2758e7c98a700e43028e5f1cc613546294eb9946e11ca6d5c2b106b62d82198c7c70b8236946cd80a11b563684301803b09aa11cc40f882b0fda473c275847b1bca12bc00480511b1e176c31d863d1b220bfc45493a90532101c008839325160cc46c58d95073e36746cc82e905622db26d5cdab1b4131963788c649b571f1c6d18da509aa00ec30180e90b8216fc9648d8f1b3611cc41087770e620c8c6da86350de236aa191c2a7055a362c95d8d1a81d303a419185469b3716fc2e0861b0c32363c9648da2992b16945a34a5d8b7a17042758cd28bbb177437986f11cd5177676f86f91ce9171e2df85bd19c233749df85a502ba2d1a2e2c5bf0b82186c30c8e0325923ab22c0c5db0baa366a28ec51d08ee1dca279c603056618d2278c0770189129e2df85c10c3618641c2cdfd25923a4a191cecf01d21f1c3a187510e120e1474b8eab1d3e1bc419184f11bfa129c6fe8e9f044a16fc3a885bd1a06280429e856f247e2bc472183bb035e32541ca8e5e894f186c12786f10c0211842bc8e9b1e1a129c34485e30bba219c3bb88870c6a1abc153834509e513c67558e9f0de2180423085bf0b7a17049648e930c3213c42bc8e9b08d248fc7868e43094e1a242f1825310ce221c357834506ae13ce9848dcc89e308942df87510b7a340c500853d0ade48fc7868af10bd606bc1db929686471f1c7558e9f0de202842308d0f0ea21d0c38485bf0b7a170469b802f064637f49648e93093a335c6708cdd09e613c42e385c50b0215fc2a7854d24950c8e74f8eab0de218042df85bd049e186c15680530c6a21bc43991c10ee621e46a0853d08d248fc7868e430d120c8c35743858ea203a43a187091d9e1f1c301803b14d6207c414882b0f9a3ae41c286f30de239ac52e91c51a8a0ab4029810b28e947168e28ddd054e22441ab8d1d1c99471602291c494bb1f1c2df85c11c164b2424b8ee11c163af493284391a890e1652e83849dc316fc2e08e0b25923ac275cc7c71d72186c30c8cfc9d731f1c76f803b0c0629ac40f88290f1620ac3a887430e120e1437c8e750a7a3c342f585e31d7211d47708e17248a37a424b857324ca353c1598e24a4cb01140d791e380c2025a770c56d24093ae62df85c118fe3ae252ec6030bae186c30c8cfd007629745354cfd8b7e170470b92c91d710e1626f803b0c06117405c85bf0b7a3b847628edf14d6207c8e783850a7a11a491f8e5704a6219c25384e719e9129e2df85c1094e33f42d2856f16aa05749324f0d8b7e16f4a0843858b7e16f42ed8689070a50447694ee18076180c535882510f23b8429e4ee7825a0d02770c6030b7e16f409785331db71a243544ecf81d21f1c2df85bd1dc618047678ea31db63b2c234923f025e393c76b85330d1a1bc42f192d9068a0d5c8f18de09db703a48fe4ecf80763a8a761c5bf0b82186c30c8c319c1e4b2475940e98f8e03a46d68da509ae02846188da10c0600ec53588290f260324760c1e31b3937ce6d387bb1b29374e302803904e130c6074860d1b3a0b9c1748d911b1609d4322860d0e96087c1bd841f1be60b7a3ddc57918f9147e34c812d06fa0d02074c5390f8e03a49218dcd1bc237646ea86030076137c5358579104a215c6e481e30b5503a63e385390a3e02e410b821f0b7a08040748e9b1d2e3a8c73c857903c62c52074c0390c0a11c401c8605103e20a48e7883d0f261f34618919b05620a9c159852509aa028406480c7020a374c7438e810af203a2292ce7f069e1492074c6a718fa03a4292ce031cc6391c1cf91a481d331f426a80a1095a032425880c70bb6041411780e90a4a048409287bb1ba7078c6a38e6d1c1e34360d792ac8f7734341b787f90f75147e01c86050b7e17041748e791d0e3a147408e7f0af229ac40f91c1239e20f41c28c7d0baa176c71f85250a3e4694004854b072639f49648dd31bf13ade3058c309d4f004c94d4e8b8c8613223e3c7c71db5336e2848cda9ce3146c43347c78b863b8439887c69ca71afc3da4de580b6187423d4db18d22148a3e3cea70f8e132c8f784cd1d851f1e3e38ea699cb15cc67e47c79db61f1c0208de5007e36c477386070e861d44384846b104a21e46728e710dea394c1af8e8a9ca71abc3da868d06f2394a6c1c23919df1d742e68f0d0e01296e27091ee8f8f296c3e385731db5296e7738a5b0d16181c2398a5da85a209252dcee70c0e11cc41288790b7e16f47678469247e394c3fa8db1025e14cc2f18ee70d1a1ac41a2835726c2379240ec06324991f06a3787c08f8f3a9c76d8cef14ba360ca3e8ec30b7e16f43e38db1007e296c234923f0a6a394c770811d09a6207441487a302920d141aa93a694b71cc429f47c799de29746c1947d1d861f1c52d82250b7e1d442e0853b02c214e477082731d9e134c6f285790a96010475b846d2592207c709883d18fa394c8d283b9035e5152677ca5d1b061f1c7738ec11dc2))) (q (ReplayFast.packedGroup 6 0x46942108393073e19140548e0705ba186c63ac2a718e30bbc1454a5d8066014c94347918af200346b780030f8e181419185bf0b7a17043c88cd314ba123c3f980510b863a7c6a2850b056651d252ec5790b86297475847f38b7e17047684791809216fc2e084970942119463f80630bde1f443c881af0fdf044c04847d180921d2c10f812d0a3e00ac05484208f231e441a4835b1c7d1e4672d834f1c75000e191800d0f8e1e446d18d6d0dd614e42de8c3d0a763a5c74d8ea30af21f4400185391d3615e411285bf0ea216f42e084cf09d631ac749837d07064b2472183bb1cbe37f41ca8c8e800716f461e8e970af2129c30285bf0b82132c2758e93259237f4153863510de21dc8e7883d0f9a09bc00180051b7d1f462de85c10d8a31c23c8cda318ea1e4419187c70c0a14e41128751094e3a6c6fe8df30772397c8d28e430d22049c1ca832d0fde1fcc3e887c9051e00041374df387061ed474f8d03031606bc69b80331b4f014c9f64d038b7e2ab62b68573155931d619185391b463a6c2e085bf2592368c63a8323001a35b472f8e930b7a30f474b87c70a763a8c2bc8e9f0b7e16f437c854b1a05368e3c887c71b1f1814a364d3f9d96134c75d4c758f221f1c3028323001a0e0c3da8d6f28da16f461e83830a7216fc74b8e9b0a763a8c2bc8c750ada3a7a3c8c323001a1f1c15882a7056635bc02487911a4637d40d781130132024403184968f2301242df85c1259234fc697811300c21e4269fc5bd187a0e0c69f4d53835e044c9564d3f8b8216fc9648d53022634ec24d8d3f09d631726a9c5c10b7e4b2424b8a2f0a163172191cde5001a1f1c2df85c11aa6362c30293a71b42010423888290f9a0c8c13782a70566363c68d92c900c2010c6c8c1130f210c8e1a285bd187a36946d08605008211c440f883d064613946d68da30996209442b88290f9a1d2c10f8d912336367432a82b1054e508c1a78d991b1e10846ca839f0679368e34b86991be536466ce834f086e36542d5945b0af2369a191c6051b42010423888210eee20a43e6881f239e18342de8c3d1b4a16fc2e0942d0bb650246c880a3099a12bc2758da32592363c191919b05c63672a16c5bd187a36942308605049a366c40f882110ce1ddc31e94091b214e9e6da800d1aa61f1c6f28d8b274e3682a04c6051b361914a1194090cbd4e9e9d385bd187a36942308605049a366c02084cd08e6207c41488670f9a18ec31e8d91284609bc1b48d9ca8470a9c42a8d8ea82316f42e080ab09914e9e2df85bd0d161a349b0cda72652365297fc3d525370674760d2f908a135be6b78d6c9bcb003468692a31aa5003600687790b7a170432184c900224a2c52d8de10b863772064c2e703c603226d5c99f24e131f6010816a985720a43c9945c8ef300343bc82e505d2520c70f4779801a47bc26580390f8e1814615882908e61de2615c5bd001a170432184c90042006404e801123de132c52d80390f8e18143c987cd0192031c8cd8dd301d2041415882a7068a30ac0ed8c7d02d606bc6a381e31a6531f67608dac985716fc2e08df51a5e4b243c8c49701291de62de800d0b82190c264809d23de296c01c87c70c0a16fc6d08ea30ef21e443e5919b01d20ac41538d371cbe508c6fe4779899600e406480c70a2a196c2de85a51855160e096816a8a3b13ac6f24331946e03220b9c61b00a60ab414640e98c0a1de2072c60308e5003619880e9001a05cc01c80e482e7343428e85830a6e37643e381730a7636ac6f488250d1621e4454c6a90de237723c0c1af0121160e29d82e90a3a1f1c0b98dab1d1e1f1c0b988210eee16fc2e0878104be160ca128e7d259237e430d92708f0314dc740868b104a21e435785838de23a1228ecd0d1b9a0ba473c41738c0a05ca006c0e906621f1c45480e5001a05ce30186011b9a490c75540e5805a00ec9458dcc801b03a419888a92536136c074833111524bfc414851d103e4a6c4128879107a1f1c68687930a76117429b85a11b8237a46ec8d071baa094c093869118fa02842c1800d0a46032406380e502e608bc3c08ddd0f5e1bc40f483530d5d4d1e32282dea5ff4bfc6d584d11d2d4bfe454847325373734686c04d251522a629b853b00721f1c30288a91d8a3aac05084d51b5620a43c987cd018e466c08282b1054e0acc73a8e171a1a353a454c0390f8e181428e88a91b5620a43e68dd312cb0da41ab8e3e915300e43e38605049a14743a187511d2e3a6c2538e4308c2049c34883571ba61f0c3e587ed10ce209c197863b0c7a101c71188a91bfa0a9c4b24ecf8c7a219a6d5c4db08e5314e30d861912c336e49648dd08a3b147429d87c70e861d442e0870912c247dc6e68de91baa3774301803b0142135463986f11052309c3c98daa92c3516c1a2837906ea37346f48dd90bba180c01d868b25b1147601c87c70c0a04b428e896106ea314c15382b31bfa380c69184d5014201140d78c7302d620a40ed87930191314e29d87c70c0a00e48cd87cb104e1d0c3a889658e1225924b4c23f0eca115491092be92cb16fc5b78b750ada3a7c6398ebc92c300e43e38605044a1d0c3a883b9234a1c2c4b08e5f1cc637d426a82a7268d25863a1821705622d8c5ba83cb08b62d9a28ec0390c0a0934096945b04b602e411485bf043e16f42e092c918a6) (q (ReplayFast.packedGroup 6 0x314c1458c7186b639f2629c81d18e1171630d861904d6185425383450c2637fc2e288a92612502c2f18cfd06ca0d641458d3f14b917161aa836114ba314c145426b894e0d1430c861b0c26089410b80711a7609ac15982b50c5622a41458de5027a064c0da85c5249a349c722849d06b22b6c35f8cfc8b8b379409e85bf0b7a003c00d91bd0bc61844148c5330a8509ae25383450c32186c309829114ba09ac6ff924d001e17141ac835519fa473445445c58c3618641358dff052229742538de511520d3c2e2426b8c3618641488a5d19a60a2c69d84a71a2e22a41aa826a9a2f17042df92c900e2089410b8de5027a064c0da849d14f5334e25383490696334a148cd3b00e2129c1a286190c36184c11287430b7e085c3a885c105220a2c0dd8711032e345c37c8adb19fa1a646cd8da3a59212726cdc2250ea237fc1dc924d00360cfa148cd3b00e2186430d82250e86085c3a8826b027a064c0da829119fa1c243788a86852334ec0388217044a09ac09e81b50c3618640c984a7068a1a6414883671152517c09e8217043e04940fd8d7783ba2982148c61b0c32129c1a286130b7e17041488d3f9bfe0e7c19f801b1a9134ee30c861b1dc1349e9268d491bfd29762df85c114b9345e253836306ca334a253c6190c36129c77047c1856609ba3cec393073e391408e832c8baf00fc238881f0fda047419693c92541129e30c861b0f3a33f425387c10bae334e6f288a898e337fc629c0611a91175e37885cf0bae314a3e0c6f10b9e175c96d479d8c32186c2e785d70c2616fc2de87c10f7a11a491f85390d2e366c2538533007e046c00d84712542493440f81931bfe34ec72287ed18e11dfe3bf879c991f00f40a44c71a64e4a5a632c091022604923e0c5cf0bae129c3e0853b1b36047c01f92a108e2207c41e85230ae21b2c72947c18a321f0429f813d04d51f0630d861905161f046f288a90562173ca3684a698a7010496c47c18c3618641458ee10df21d443a18711044a16fc10b85bd0b8204f40ca81b712161f0408f811d0f7a48fc52ece45259237c23e0c6190c363b8414581950b9e4a8425347bd8b7e170470392c91d5d1cee158826e8ddf010c04b461786f64c2230ac5bf0b8234ec9648d228bb339f42e2c5bf0b820a469648df8851716fc2e08e61259237d2135c1210006379400687c70c26173c30d8619115233f4092826b1bfe37c4926806308c2348c019944b0f96209c23884a684d71f1c2df85c12592149430c8e4506ae16f461e85c50bae175471380a31cfa102417182d3237e20dc3e18896824b16fc2e09250824300343e385bf0b820a2c30d861924a21f1c145861b0006186467e86170c2a175c2ec86130baa0a4419185bd187a17143e08605049a0dd4a2d874b043e10849c9839f1a12381c6ff8ded1bf2493405182e306d2014403184611a4609ac01987c30f961f243be88370f1221e4090812524ba0b4403f807d081a039c11a87bd0e761bbc35747c18f8e186c30c8cfd0bb2184c30287c11bfe49340318df908c2348c1b4803304de1f2c41388f7094d0a2e3e3829106460dd40968003001a1d2c3a1828b1b0e012452e8e1718e20a9c2de8c3d1d8a516c76984630c0a09340c581af1a9e00cc029807f0f0647041468d4105de0e4c8d693ab0d123b3c71b4a5d86ea1d2c10f839f0f824712145c28b06460e7c1ba93930e96087c2108323001a35bc3e0c39f235a17c442a428b85220c8c1ba8003001a1f1c3a1875118a6062c0d7870914ba118414593ab05de334c3e0803300a601fc1468949a3821e0a3e0cd45191e34ca230c2a70566348a145c5bd187a1f1c302824d28b60a2c7038e031bda382c231868b0c7a3192145c5bd187a06bc0c587c70c0a0934a2d828b0de238c475e8ec91a8a118431e868b0066014c3e0428b835e516c3e385bf0b7a18d44378873238221e468b83931a820a2c5ba8bcb179a25246938d43058639c268bcedb235929763028d5b1af6345c15386f114b9334e6fc8e0b191f0da4a184c5385220c8c1ba8323191e000c6294c8f864600343e38d771ab60a9c6bd86f12871314e096874b0e860124638429186460dd409680031bca00343e3874b0e86355c6f4804911520a4432293ab05de21546dc8c5318e305ac0fc873298a722a430081af1bba347c37882ad00a618d43e7828c915316fc2e08c52852316f461e8dd51b7a18f4128860128b63764345846310ce221c45440038646379400687c70b7a14e40018dd91aae30f429d8dd51b9a378430184d308d6207c8e0883d0f76370428f91a518e20e7c6dc861b05221d2c10f93ab084131d605482dc852346941cf8db90726096c17792730522347c02881af02264a7c3e84c718646469428f800d1bca355c3a58225043e1d441dc84210a4b191442a400386461f1c00185250f2214ec6388e6d06b63a1a638c53b1d4601043028471103e470429d8ec30e96087c743834f1c9e147c8d2842107260e7c32280a905ba31d47074791801a35ba292c0030f8e1814191800d0b7a35bc61e8c8f0f22171474b804108e2207c41491c10f9a334c2928e7f054e0d3c8cd8e4705c6469471583930c8a02a463882dc99a70d6c73f4c8f8b7a30f42d087c70c0a14e474d8d3f008211cc40f91c1191e399c1ad8e80991f1f1c29c874b043e3a041a78e490a3e) (ReplayFast.packedGroup 6 0x36047114a5d8a420184092847503164f12454cc530a3637344548605023e00f46be8e78915314840308d6d14ba31c44544c539d3e0c8c29d85c31d452936929814a93bf211c44948678c220e0413a484186c209ba2c0c0430b011fbe3088381237918ee433863b28211f463ae93ca8d1f37840f08dc88b8f171c6e083671c7d171e1aa83511b91160603087ee8a43382c6fe8c71024a09ac3a187510c06314c290800d1bca0c8c6ad8db9049a160470385370a72383c3848a4d0b8d160622f85bf0a96277c4f08471103e20ac41e858108fa219c028868b0d22385c3e88df08a43314c3018c71024a342422f826b0b7e1704238881f10522094410882b107a1e8c43c884f0eee34847078d271082381c2a585230a422774668847d0d1e1c5c07580591a461bde0a285750dee070c119820d09da21b2420c5bf0b7a11a491f85351081349e2df85bd023e047470393291be1348e638826b0b7e17042b986310ade14246684d2198a60494301847110521e8c40f882b027a31c413585bf042e087c2de85a11a42336423e85a30b4a0024028805519922d0c0a28d2303fa035c06a818b012534862d08c53024a180c23888290f4604f42df85bd0a96381c234923f1be2151c08e8d210ade4a841a2835528be36e2690cd5b03be15bc0a24c71824a11d424b4c658042004c06c4c53807e01046f28db8908337c44208e1694bb010c6b64a4d9c2e1bc470547798e96087c030839f1a920a642f5877906791e761b38e788ef30bfc210461586ce3a1228dc61104ed129e0189466824b04943018384824b129c30a851b0bb2379401885bf0b820e1422e88f710521e8c52692c90ef21ef43ce86110a6a3b84707819302491e763bc87bd070a1174253861511ee209443c8c5319f91de61c2845d094e185447b882510f2146c2ec8de50ef2319452e8c7119fa21043ce4c71870a129c30a851b0bb237943bc8ee103264a841a28c7098cb146c2ec8c6506f631c268bd4830e96087c2de85c10842190c1a08021099131c628d93870bb1319628c851b0bb2379409e8542949b0e1422e84a70c2a23dc41288790a3617646f2813d149a33f462985428f3b117447b881f107a1fb41ac8e51254206343ce4c538a3617646f285bf0b7a11a491f8a5d10823b82092c779254205141a281df24ae0492526c4a70c2a146c2ec8de5027a08942df82171dc225860da849d03262b5442ac6bf277d17662df85c112c1146e2538615056618142df85bd0a360c8c2ec87bd08d248fc29c8a5d19fa0e141ab946c8bb3215467e8463094e18542ec87cb104e23dc1c245d9894e185401986050f820da42ec48558a36000a1c2c5bf0b820e1228dc51b1dc11e76348832d0a464f6c36a92e08ef3047c08e8a4d0f7a1a8c52e451b894e18540c982b3027a085c11281b50e8616fc3a88a810ada2a1c35f8708894f146c73e851b094e177c3ce81250ef209dc6e84779894e17ac30287788f3b146c6ff80610f3a129c2f585e90bbe010c90f81131ba20244302818b1bfe000c42a803d149a0d9c71382e324b11de63bc8a4d14d700f46be4a4d8b7e16f408d811f0a661ef228dc5bf0b824b2428d92bb1b71146e2e085bf259237f453583230c0600fc23888290f46018c3ce84a70bda17ac2de851b247e14d42998a5d1c1e004c08d83550292052c0c581df18c9146e2e085bf259237f453583230c0600fc3de811f0a36044c526451b94d60c8c3de811f0b8216fc9648dfd0c0600fc23888290f46207c25385e90a3629360928d7d1bf1146e191811f049a473c01f860308ba09aca088e03099a314c6f6863d0146219c258851b0af229342728e0e98a702a49d081db02960d9c6fc4a6b8f3a223e09e80028f3b129c2f785ed0bd209ac2df85c119fa1804447879d2592018c7708dfd0de2314c09e8de514d636e452e804106ae4b62629ccfd111e16fc2de83230a8600fc91f92d906b22972535c45d001a379419181251b7201140969411049a01040158e0308e202a440f8ecf1bd9223e2df85bd0d161a343de923f14b91e765358dd1049a37fc67e8601094e17ac2f4826b18a61e740068323024a3c34a0887bd1d5a118c433863d10aa389a3ceca6b1ba233f4300803d06da1e7414586f30562503a3cecdff00c233f45358dd118a61fb41b6879d053200f430082ff1c4e3b84690888f0f9a225c73e4c538c02221c629836d1a2d314e4378c530c0209ac77086f10c69314e0068125064637fc1588d53051529ae25385df04ef011c13b44a7903a129c52e945b18a61ef41458a6b1ba237949858cfd06ca1bcc749868b0c064b6a535c4a714ba314c145881d18e2207474984a714ba314c14582b10c0a2074020826f0f96209c693812518e629ac7568a5b1d65349e0208605103a16f42e084730996130c2668eac8b8b047ca0a44a7903a37fc03082250ea20c7c25383b7053d129e40e8dff252e4cbc25385c51ba234ec67e83591a7633f43008d269a770e04a054d279bfe1a343ce87ed110e345e6908ee08b8b129c3028355092e0bbc6ff806105fe389c2e2812519a7010c454c1130129171601e82e5013e09c43e188370fda0b442ed879c894f37fc00683231aa60492135c6130c3618641358615103a37fc2e28323094e2974669828b092e4992253c6130c3618641358615103a17146f288a9094e))))) (q (q (q (ReplayFast.packedGroup 6 0x68e29a91f2833f068c103819ea71f267c2354d0595e615bc682534595a232b41f18ccea64f1d7c984532587ca2b32985c069053d4c2611b9344a5eb482c1dd4cbd94f6050c57e4cb99972140c65e52e180da48aa040d23d010148fe034923ea5b74a1456c52d980a63b123e7c61b02e61f3c3194a5794ae140c52852af846e4a7e22887450e014a1e0b8816f19214a162b98ce2a4e71ea440088951ac206741ac86fc8fa315cc3e8525d85ba49660088019012d495e030805f0775494e007947aa4a30f545b34a998ada2a62926c3dd16c130a654f856f185148fe1d2829ea4430154a3a51f598320f8c60251eb833a08240f251e9825a0cfa8e6c12902d5471695f92211bf946fe942807ca36704cc299502782c20e42786ca710ade2dba76dc6d30e013b3e1ba81fa9d8b00d403e923d08dd3b0e44a887c9d77209c6dc4eb18152036a757c131067d252601a805302e6252403e4ead8086036a73ec24303f539c601f8e6f8d1a4872730c0630921394e346811d065d394673284728c2b047430a4e4780320b72722c0b105b9268630189a0850b1a44142494b8476252a71ec57128250ce62fb8338985f180461747f186361fc2064c09f019138c601f8c7280f30aa403c4e01807a3802713c7272649388ea0291f49c2f11248f44d07826a341a629c23318a507ae2d281ea8f8318143e04841807a2102709c03b18e5383630192e68e2711143894aa187062a82705c61b1c79381e2208e0c8b1307142c4427984aa09e2701c60b1b7934261bf8d089bff10d498940e9806603a26a0c2ad1a812cce0208b3291ef117447b489f84a2227a6fec765089d37e609e8de49be703dc9244df18ed64bd26f6c5bd236536fe2908e129b7b01042394db98c0611ba6d8c50b1779366e30384708b1b16342634c37848630da6c8c4b701f613ea39dc60300821cea6bec6e7271d3586369839a9ab707342cd4d4980d6123a69fc219042207f2696c61f0921349e033822a9a47348c813834f1ffd348e1b383512109348612180f30455344630d828c9a17041c15382a31cdd342692194188fe31fc46b54d07843e0874678d367068133b62e080f70455336611b819c98e3095c232862701c1314e2d285cc95bf1bac678857315bd1c5e2b6871686df0c841b74b578ce617f256bc2330eca4e5256ac0b30b26131a52ec0a905bd27763b3870892c3091c49b930f11f316f495748a9848603540de4855848a116a3f7c6c50e1d07ae0e181ea8ef308cc0f441eb846607aa38bc75d27751bb676294831c6d1856346832c8a4711f428dc5bf0b7a16a42d28cec88fb16fc2de8b4b0b462d5a23bc11f1a5903ae075800287ff130c75e41278d22049c1ff4271907a148a0a0c54b283903ae1388603024a148423a803f08e220a43d187cd08ee146c30a84970dda516c34c930b01d6046c08f87ef1bb2050444882b11cce0e7c1bb833e81d7516c301803f08e220843bb8825109e20a43d1881f027a1484092847504d64a841a280eb08fa5094318825f0b821bde2848c1088fb516c11282170ea21de2075c83d1056117c13585bf0b7a341c6ec854b0aea11e423e8cd913ba03aa376c12508ea185424b851b08ee09c4301803f08e2209442788290f46207c37b92a1068a1bb4a0588a88ddb1bdc2908061024a09341aa86ec8def046c2c388548ddb342c41e882b08be09ac2df85bd028a23e4724854b0aea11e423e8cd901d7148c37680eb00b21c5c37b48f98a6a161c727801303be02540898d609153049430a82710c0600fc238881f107a370408e88a90a6a170c6f046158a3611dc13886030c2a393408e92a1068a0d54a058ddc8c2b146c23b82710c06516c9858ec91bba047c30a92a08ef31de40db93cc91530d546ec854b1b61215608f811d1c911fbe0a68145068a046c08e940b0b0e39246ec8699067e0d841cf8e668f3b0fb40db45878b7e16f42a7c6970a65146e2908477024a11d42df85bd0316146c34b8533002601849e2451b8a363b2408f818b08ee09c40928475092e1484030803f0c06160404b8d7b008e37746be8e848a3715bc13881250c0600fc23888210eee207c415826b08f215cc28486308953168429f447784e2180c01f847110521f343d1813d08ee12a42d0853f0b7e16f4234923f0d2e14cc009851b1a8a39340c88e6b0fde37741aa87c08a3716f434b85bf0a66046c0098469247e06540c98d2f1a561fbc68f83550296078469944a988ee12a429a8ed70326351a254c477027a085c11281b5024a11d424e82710c0600fc23888210eee20a43c5881f105612a4415803f0c0604946a281911cd6213415988671bb912a623a826b0ea24f342b786310a1211e223bc13d042e08940da812508ea12741388603007e11c4414878b0f46207c29087430b7e1d442de85c115aa2b5c56988f90a361e7423b811b023e04747648e49277e1a6438886c51a5111de23b845f028a03ac3b98233038612a42a78d450a1601ea2a7c54f0a9634448f585868f3b04f410b8225036a16fc56a853510aa3b5a28dc13d0b7e16f42d085a50a7e051434b811b0a6509c60928475044a16fc10b8e9f18a604f413889611a6d09c662985bf0b7a22a474d86970a6609c428d8dcc84e3046c009852100c2049423a8605007a1e7452e81490f3e1f241388c711b2235b2638c02105ca) (ReplayFast.packedGroup 6 0x2caaa2fd0e122b60ab47ac4f33977214245d94b2b8d961d3c4ee86850c7e197ca1194d31e6619ec696830b0606178c2ef81150d964a8c08787491656058492f81b907d20e3c2108b3696571d243a086cb0e661684a11874f16564f04a4d8d7d0a6e100c1c84b2b8e9e2caca994cd58a063352799c1150d0a18fc32f85df1ed6508c36592a3017252a418a8df1251e517c8ba83e7187a3ccc96d850f19233244667553f977615cc53d4f33aa7a3ccc61d8ccd199e321c13f862f21e53cce799850f1e6a2d1456c8ce3191630fc60b8cdf0fa209fc1719068a78f09fc9e34807968a2b646718c8b04661d74403553d976243562878bb89edf1b044ee4f6b860e0c5414d83e7251d3cd679a82ad0566416a79ad07f054a4352799cf6b1e660a9c79084cd1e393cce79a84cd1e653dae7b584cd1edd54ee02991faaa733ffc0c89090a3f700cc8fd826e810311bc01a8080aa6f00fc90e543f813e0b94a1f55358c161e3a64bcb2f167230142178c96965f2cbc21a842917f92cbe5868427165d50360e08c9aa57f054ca53529f87a250325ffc429086a2ffa2c8c7570eaa47cc0c38590993310bc64c4c018da24a7a59acc01162e109c59a51f5802a008c06f4b2b847e1d9494992bf10ca206c595845523ea0f8c21a8a66aa6732b42878cb0a3eb47d45494779838616943bc4caf995e32c2a98c6050f1d54be49385a513fd54b63b18454a7fb182c9fe552b8a12331a644cc8b0a123222a11c7490e82508a657c509195d541e1ce950705f1201e68088070b993b0e7618682aa53139408c55278ec61a0aa92c1932059548e3a0874f2a431b04386551f896613ea988c7630d0622149884c01886a10a4600551d858243faa8dc0cd01a646da3c7c2e50f1d52d695a94b5252154561088221023150f63a4874128752caea729515077a2caca6b8c0327492cae59593a5086a50f454f5515889a11543b19514951f10d42148a8e992315cc56845538da2154a5accb5914da32449438558aa3315cc53355178ae62a4aa8acb5d086a30b2a89d51309b2133c8b15513a2ee13348b454eb8eae1d5459b8129071d2d6e232849896ab04e42a14b2b96560f245374b37a78a0d0a2c4cb55166e2d442c48b5aa9c753ac67b42e18eae1d5432482e129c602b4115551180b60a3aa87c167040554360b394acaa171aec1c755098f4621daa83c7e910054eee39a93c08e8b1d149dd5505a05a44841aa908ca9fb53f45625503a6862902a6ac33329aa107aa80c043012501be245806ea3d708b40a191eaa5fb4bf403f54ff825e14f2a7ec3dd18a953ee19b86a488a311444ed4ecf83963b3c20f54f98d760cdc1c453c58eae1d5409893c4a9c702c4a7154f78bde17d433e54f188ca53c265bc5a5196d45d63a487410b5a50ea682cfd722ea13548b34aef9a0a15cc2b68aeea9eb187c24a54f38d320cfaa78c467138653be07b84faa9db169466154eb8a1e1424675529f8ebe4a7aa74c0f300dd47fe01991fea55f1d7c95754e78a56159a648c6d10da63242a72c23f046608e453254e38c920b82a70cd7d2781537e30f848c9b63177c6d84735a9321cd2a68c3e307ae2aa2a59c69929a14de64f4856d13c132e62b68cc90a06334265accb90a12143c65a4db18bc219f2228c50313ad0796118843308a24de40f249c38bda52ca48ec9c3123a10cc4c74a23814e02941154a219b62288c2818a20a9bb192416e534986424d22a6dc0b1045553660f680dea9af0ccc94894d584320edaa69c00f0032037aa68c6a30a855226a448caca99f140c4e554cd82da0eeaa65c64905b55326425881895a7142456954c78e921d042728732a98b1aec399527382de1b4c93954c398fe125aa60c95b12b217f2a5fd37116c952f613f93da88a308c42198450a97717ac2f8867ca81b05bc369940ca9730f543da54238d96508a5f0d4b9160a10a45f054b98866109458454b7876e0ed40c1922a9c8b1074722841ea96b074c16e54b38be619f2a58c04902d552be06a94ad8b6e080aa55c25704b60ed2a54c64918e9228e3a487410e6616d4a52485390a6228aa53c7570eaa07bc0b193e10455529631f865ea94700cc8fd80e896af19dc5ab54a1827a1a9c2a1549f802e009406f529b87aa08dc0a18433253552760b087b4a937159c2b181850921526623484650ac550f6a2c943c8d47096c23486a30bf9239647188e50bf925be4b6896f0bf9525e0f880dea92b0cdc1db549386d6431aa48c49500d60eea39ad1b90ad11c0e29492608dff1c0c39a86fea91f030c9e5548d815a0b72411c8232785522e0b89308a913140c65754879822140c607547d8b664caaa06d40d0df951ee05f8b0ca8eb061c1dd4c8584fe32126d8c5111b6151be0ba8556a8d706bc25054678e821d3c384545f8e821d3c1fa870aa8ab1d745e7544b8ade2f2aa1cc06309f550c61218ceca85b208c0d054238b721ccaa0cc33325215056199929104320eea680c16f1ac133de680850319ed504e3688558a81f05bc0ce531fa63e1e92a05c801073946fe02a91bf290950260948188a7db15cc65953cd8da60f443804ec1846e050c2198ec1033d4f1609a822aa3cf1b4c0b791e6a77f15cc3ae81a123ca1bf29d3c187077147868f093daa72b15cc614531f8ffa0e725e1c5b7263d1e3e01c945d0f1e466a103c5031785)) (q (ReplayFast.packedGroup 6 0x201c5ac90bb29352d666149570900f0d145ac88070b6a1b2c0b0854696b345347e384db16b122aea9192bb0e9e34b445288ab274e19749e08c292a7934b6a9186b324b219ec33c8e6125761d3c7998d2d2776456c84882a721c134b633c863f002e01146d88d2d296649ba8bacc8d078e32ca85dd3d107c232ba767c62f1bef337c2d28b449b631b2c1c64d2d8d920e4265cc731072130a661482b1055641a2614d0c5054643ca54ccc29272a2a62655c61f0bf92cde85d8cab166e32ea655c3e107ca2b1a654c75d0b9932168c58fef09aa464a5e3c6850d96270c95d863f0e921d043998bc718ff16d432f4bc785220e441c4812d1386022c042955b0e921d3c2ef85e30bca3dac18a84970cf648249d38c7e96bb157c29e48ab8e9e229445594ab076a0cdc9374b59a12243847e3915b220a00e4153943e966f0f7c5724b358026006c04b42918d0a0a42560c5fd11ca15bc4b14a9d9836142461042bb85761f5440a48a3980e2ffc587480799724f42359c015003a025a2ffd1672b1a5614850429185221974451458980c634b2148c2910c7e0ef44e194a50bfe1b243078589061637c41f38db124b2044c9d494230e921d0439985a113864964ac4874f1ede01c41a2866122ea131ca778063012e00b4022838f063e201ca9f92db0d664ceca8b875b0c5e55f495c46b3aaee4b5c238882510f21acca8b862f2af129b60d4822a8b135534a52860f0d9217942f189c30eae1d243aa8db101ea16241238089035e06a41f48083276a08aa2c4c7490e82529436487330b420a444e185df1cc21d3c7b783bd080635f43a78f6f27823212148d43d0b6a270c047808501161624185824b07ea0f9ca7881130222559ca1e849709ea11fc23a8731251656240388749294a178c2f382911d9e2cdca75838f0312529a148d4a50bc617fc398928b0c7e0ef453694b506ea4f141484a6d8b420d14a658a6d15de143c9db4a6d966a56346548bc714da2a746168b5d085e32aa536c233047229b254ec75d0b9a217c3d48849250e2d64560842f15392f1e287862f178d32a68628df723192f1e6118ca9085e2d4259ad5871eea55ec83a957f110b136cac1458993864aec2c4459188fe35f22c4d43d1ed6270c04783bd0e9e3dbc20183150e62508c07a867b0cf21d3ca0a8f6f0b42270c04783450eae1d5433094e50226045cab2849718fe061c2c8822b037e16d4ab58589196a221459a8bc72af34294595cfdb05ca444a2c4d4e5040e32d4abc957725ae11343788819165633dc3db81e90b1156368bd90e9054e4282abcd5791669562e93a84e6990b25a4a994807aa7a201c99d850f0ec218bc61d8ad1190a321aac4c0612a9d1656059859503b137deabe8df6ab0f2dac2878b72ab0b182c708c0411c214afe95f8b72ab0713347cb55819f160b9c82d557d85d20b8c7d082a71f7141d6abe9074aaff0b8c17484cd1f6555f617182e91f6155ee57f8b9f085e2daa6fbc0411bed55e63178c02aaef460487782a7214d4b5e8739099054e45aa7d3cfa71f260a9c7f24b2b8c0e00fc96b86b2840f081c2878b2aaaeb02ac27180deaa5b29c42b98b74a1eb091c0da49c38d0a270a835c37307751626a968885103218bc40785889e4b3c9483582b3054a43d23edc7db1eb155ce310829aa50f4a1c0d04885910a54b2ab8cba317760f2c5c9556f97462eec1f18a7aa897512c543856d1501512e2b9944aaadb0ccc95a556b92d232d237bc6f7182d3bf6302805523f53bb677e82ab1dd92e5653e8ba507922e52ab4cb6714e20f8c5ba556586060c52a93cf731e6e0a9c7914bc7996a4c4461285031841081e1038bc6a57f14245b64b2b8a122ef22aac1710aa9270e95f955b0e9e12847b78b2b0e92377c4e18f6b062a0c0c21095650cf63ccc64b94f79eae43741569142a57f1d3c7b794232a4d270e12195151bbe04640de8e7d040203d44e194f7257d549ea93830b04962cac0de95679b62228aa93c4a116561d243a795151bbe3dac18a8303084219ec07a8119048e100c1dd83731e66325caa14885910a549aab2d515062a0ee407a88a5048e0462451c6cb11452b4e5698ad8aa5754ac6664dfb814637ea83ad07505ce3e4a7d0c2e905c63e827bacfd721420b948874f3985c63bba792cf391e4a0a9c7ba53b5a76a0e3aab1c4df1c29558658b955f8a122c42aaecf9d054a3eb2aadc24b251d555eaab8eeb2ab30b9c78a525580b64952aabd55705ca5512aabceed054e3bf2864cf9d055a3e2a835d0c9055a41aa7b5c6211ed60c1c1258314a6ef3adc305804126ed3d6e7ad8402aaab181c8664cfb8ade33ea85dca7d178a0f8c5d25065a1760ab4832555387c20f3c5f84e6f806a39baaa8c3911eb70e7c1c74f2faaa23cbc7938f1305563c62797cf2f05620a8c79d4f2f9e5e3d6aaa8d551056a0aa4157906caaa3554482f82ad2129554615982a521c5553e310922aaa9b19ec18a554b8c420c1c9154f2f854e3cbaaa4c61b2a8f0a9ca24553b806a48724a4c2ad1291418e152953a852316b414844b1903e473c2584b2b89422caa78ed0af20c60ab478e55459e960a9c7955543aa863d9478d82a71e61550eaa190a5055a4182aa1c2a5056643b241ac835095d55062138ca10a06327aa54cf5921220a94870540d88525032a4dcbbb0ada2ed2595c6cb298e) (q (ReplayFast.packedGroup 6 0x85c10f8ec5020a07fc06c40bb9afe042c10b80710452046410f805b1bc237e40fe8de5006230c46d687c70b7e1704751845d1aa6180c6dc8ec5103e20a415687931c1e38cc964849b118e284c05d87729aa7136c6a98d7e9d0f4aec08c477f8efe01fa709c24f24a9016e02d8ea29aa716f42e08e8680b7182c0208e1300b616f42e08d5323361f2c41384731d0f132c26184cd1d7d384e02d8d7f0072354c7094e33818e51740508e3329063afa709cea31afe00e402d860b23361f2c4138e131d7e3a1c2394c318b7e1704029805518613a1e26591ee9c9f11bc41487930216031a02dcee31c9e4eac1778e871d7e016c6a38ea30c160bfc70784cd08de207c8e081730f8d3a1ea418e4e80b7016c759881d0bd23a1c75f9411290635fc1728e329d0f39b40a387c7054e3a8c765800306ce3a1a02dce4f1cda051c02d87c71d460104a418ebf26bb133427580e50eea21c2771cd7f05d23a1a727ce4f1c6520d626688351c053b5e15987c69d971334ac24d398c1234e2736c74b0e861cca727c2e31d0d36b608f811d1c9d354e3e382b105660a9c7368d47028e14847718ecb1aa60db4a0b86f11dad354e6d6800d1aa635fa765c68d0d16393e727945b1d9534f630282b301d24d7469e46c38d861adc2fe55a5889219e43ac522f846648ba0eac69724c107460ea81d0ab4705f412081b4ab430fbc42a46958d2a1a5c6ad559f83ae1c9c20f527f87f249faacec6db2425566e33b848909fd561e233860d2b0d566608984e683a307440155597848606f2990d3210bf9565632184c68ad713e427d874f044215aa2cfc1d70b3d564e33791d0ab2303dc27f558f85fe1fdaac3c6430bf9560e3428758aaff0d9461748738eda3822427c84f10e555ee23f8df2a8ef0ac4a3b55718156012406d556b89c6559e05580daaacb0bbc18b554d835e025aa81c0a501564742a38c12f005550a64159428a73b020c9415343805e01f293ec61b00a6207ca3891c127393b6e337927d2751226ea8193430a16331a3ecc27f1db60ae43ec889a8d7b1ad435e8b56aa47111c36e87589aa302d46a854eb80da53aaa78c0150046036aa3dc0c128f553ae3138490a9cb1b8c2b454cba6ce0cf2a0bc609282d532657e807714cd529e5ce949580ee2af234dc69f0d361d62a3ec6df0eb21a7c2b5543f95a2290403b8bb08e8b1a543498758847708ec3af874508a94ba60aa816501f939ae07792e89cd339ac734822aa397205442485850a1652148e58870a87b1b6436b85fc90870f7c42154138c8a29729dac76f07ea21529d3c76d259a1b5c35a870aa5f31b442b887009db30fc49994e098db61c2261cc7670d7e218c4ee86d72599210e03b93c325f24bca2c2c1710ae2504a2adc75d07ae210c38b455788fe4eca298c6690882205440c88111092381c43485850aad053e32d824301ee38246f9855b00c614c4232866f23a2170432892bb234239f40228ed9012e1d4c2238445035e053c0ad8e7306760804398912918721ed2990c023098d3b66022809703564f7c2fa91a09c13044c2adc53101ee19bc8e88df30b82090c08c88a91c121704337855b187a1da432b93a69c131d4c31186432342489411593951bd9156e3b488ad0eb21c7c91245319be6120423f938508ca19bc07b91d10b821da4121865b0ca2195c18885310942044c047855b0bfa03847048759088e36bc20188a5276e3a766b184db1cb936be35a89dc9853111c20188a51a16370a298c7690cde090c32b86510cb637cc240847f270a119407b91d10b82156c2fe80e1185236bc08c80cb01a230f401585311bd936be121810502264aec0478e090eb251346ed8daf1d3a38bc6bc84db0f1d38268d087530d361b841158ded031200842634c299be6119424086570ab6038432885fd0ed219bc121865b01ee47448d0847f270a17046148ded098e4894008802126424a2c704822b0eb21b840c44e09820e376c1538ed8985337cc23284810cae156c07086510bfa1da4337830f0fee196c07b91d10b821a6c3ac93b5098e48940089321251638246148e688ab71da43378243061e37cc3fb83110cb603dc8e886512342120423f84750b8209640119371098e37b42d9871f276a1464115875902da1b342ad943d022608022adc92b126a24cc213855aa87b17e412a8f2f07522164374542384be0bb22adc93512824e94a64855aa78b170c79253b58b661da40e6865727e24e9e6f680b9243e0b3c29c92c0a72b157c0358492a59f1b6c2b448818c0e220434692cea69f0f54760416382c6035c101533b980a0f8460c52f58c461d620acc159029e112407e822b03924d3a970c25706114b6e93a83088a9f151c2a7853e80cf019c24741b382f606ca95cc15d03fd25664ac895b00554a1e04a805d00c613fa904c2df0611464e0318094a31b192c260518b87e621528bac1871afa47cc3fb92f4829b1afc4ee414781d61f1a002c14d000a051a6c6cd8d04d132ae2328caaa177091c0ad93df03f501e601880789ed71b84a4a4d0187a23402696c0351b351f0601987c099031c7ca3e47038dbe1c0a5e3c6e7274d1fde31392e084a7094c3fb4b598d960e424e1c67b0cde0c52455d571100f45d41e783e119010a461488bc72a46270c95d955b020a1d3c0898685062a55947b586790cf63984455933326fa) (ReplayFast.packedGroup 6 0x9049cd55638c1a197a7fccff906d235e27fcd56320060d4c7fc556386a20dac84555558e5e1cac3ac54e78ae62aa2a6dc333080952de31186e71bdd51ee1f692b0a45f07042d4842f018648baa3cc1ab03f951d605984c8a8e3188c36d8deea8db19bc2c44b9187aa0f0c5c8463f8c7e19043ac545989b213747f054518ae605bc1e893c2a88f0f745c254359fe24eac88f542f8c165142a16c36306b645f2a0dc6430b1a1ae4ac354178e521cac2a354118dba4f922c6c58d09c2151aa04c4fd0d554e467258139827247ca9b4c6db29cd4d7e3a787410e2112fe07d84be946b144451a535da18a1bcc8634d538ede354a0acc24102b206da992c44901f202cc115531394fa15cc5e253078db61b9c20052e585ba0b64326841ea5c31ddc61852558c461b6c24a51cb89b600ec2394bed80762fb28a4c4950bd2132273dc4e31cf53f16800835121113ea601f84729dc703dc07884c49dbb136c7e54ed989b63e3a76ac6030c3639423c6d0950de2425a169c4cd09b63fa2005c40900160b4a25fc4bf23a11746305946c85a300ec04f80c70f1a1e4c41b882905a217442394a4d823a2932765cfe12b0a3e62763c57102e250b42c248238ada0f940b888230b093afe33794f49d671b6c3884ea981ee564a752c6db0acd3a8e1e78c469d331b0c7044e8382f64c2a73bd2e5000939765b48a2900ee2a4a725c6e728e936ae6d58db89c7311fcac84e2f849206ca702c1971c49376e0298dda8d571aac9644ddb855238126d4d47b1451193e05a864f05b9365e1ab836906da408a6bccd7906aa0d9c8974d79a0860d3c8154d4d8dba3b625f7c16f26be3402584c4292625225e3b7927e850b09a41428e4b17de36a444b80b9286e38bc2228215043a3a0c0fd82e703ba1024584428597de0a1471c94430a852fbe14291f7112e0a14a1b8e2f1d060b9c6cb8e4b0812041c1118445044e085410e844706fe2fba44bc285254635e2142c8971bb6353472580410c163a0c72e8e771d320ba420482850a6a3b1a72ecddb1a9a392c74188970082182c2248d79059e4eac717840905c6397273bced51bb63534725834f05d2558a44bcddb1dba39dc44b4e99a86e38ba73bcedd1a9a392c1ab8e76912f376c6bc8e8308924eac7178d4d1c961a341ab80410c16511c44b4d4d888a111c6a68edd1d320d141b693931b513a6618d8e779d060ba426d8e149a9b0c6c30584450d4e147c6d48d4d14d63a0a5f7cbef072a39a272ec539050a3b1a723c321224139062df93689c6b4d9c1a14c9b8186326a2c6c5470b1a150a719c5610929364e3048d929c43090c0ff4ae9808a51c2076cae901d9383e10a82230369378637083b907760cdc20247398e72104269ac2d905b6008469a4dcb85360a642f48e469b5b1dbcad04d9f839a32042d981ff0402363627195709aff0b6405694da9ad70f849794d5387de351e36e87109a6b17a42f88341296d342668487b507ca2e22684c3d907ba2f125efc9c7138a00aa47fc8ff11fa00aa5eacbd529722b925eac3d707c62aaa5e9c19f046e4e425e8c4cd1f512e3e26884db21511fc63f88d5496f350241154b7796ee3f0c2668fc496ef136c2689148946f136c01d8473146e0312593ce8b09cd2be6305860522a12bce301955495430f84992495195e60f7c66247dd84b24b82355d1f323610df66be87f7178d0cd619a83b285134dcc0fd426995f2372c2238b77164e09a4144947900721f746cf837d1c8250d41b68b7917bd0df6083844706aa0df43558bde8fbb2be46e58289007251e4593826916ee041c2228447272639041be86ab17be0d5c1a48ea91cba2a845b146ab849e0ca4190827f050e25446c6437d888e11245e8832117a50a265bb8d6b063650bc7208e21081239da134c2691c8239dc69a8b7684d30d145bb8af91b96041c1278445088e1124221944106363a6401c84630fba367c1ba941b06fa397473b86890be23aa415182db0c1209a471087c30f9221e45c786ab05122f5a355c3cb0d552e3e1a2844708862fc42148b070d56056ca2c8a8c8fbb111c1a28b7916c62be46e587dd020d2de657c8dcb020e1f74223844528823a642318af91b96041c18d803928f2047c127844904d21f0c3b9828716bd2dde5bb8107088a11245938bd504fe2d925bbc447088a2fbc593ce7715f2372c1718b2695f32de4720810715f239741ca8b77088a111c6a98b8f16c60b045934af9a5462de47208d091b3e39dc5bb8215043a35ac0fd81dd15f234d62048b27a86e388257cc107088a111c57c827f164d2de66a38e351cb92dde69a8107088a11245bc8d7f16ed2de6083844908863a941568b7916be109c73b4d7f855a3a926a9c10705563a926a3c107088a111ca20831b1c72365c74c94791d52367c231811f006e0d946a38d35a57634d26a3c24f00a606449834c318c3618ca463c445088e0dd419d484d8ae6205444a88490f520f8c28a875d0b0a05c497c871710864f0c3008055239502ee0bd84470eb24ccc1dd83e90832341a02dc05b1bc202ec95d8d468177016c6f08de5006230c46d687c71d4611746a986031b72207c414882110561e2c3bb80bb109a231c092809d049e1dca05dcea30176016c6f08de5006230c43e382ad243e04942f0935d28223afa463c7c71d46354c301805b1bc202ec0258c311bf2)))) (q (q (ReplayFast.packedGroup 6 0x125c232802908ce11a42b5819f0cb611420cfc46508d200a423395af0ad6067c9ff4029805217b44fe85f70a1227c22fbc46508ce53bc28a88d28bdb00a432d90c913da140c4f8402980520b4ead788c903cf142c28a89db2192279a014c02908ca119c5ad94ef08a2196c0cfc91d13cd00a60cf82d3117e23b40f38029003e009400b846508ce23a4a7788ff1206196c284890883cf0dbc4e8890511ba23d442e87b1046616940e186cb0052007c012801708d222cc2f681e7027a14448b785448bdb17dc2f285f30bda1eb247ac75d18a522fe45f86cb02e208e41b784690aa24a9429e8071027a16840cd88e5a5d632a245fc19f08ca119c48588bf29de2654284850311e90b4e0cf82d311ca22fc485c5110a2a23d64c8865b13392396232846729de26544e3850313210b4e2dc84690d9656e20cfc19f05a6239447a84670cb6139c48480d50a2a22ca47ac19f0052007c012801711fe23a628885031166515c48148e585a60d14014801708d205ac29f47ad817a2392169c19f06de17dc014801f0bca00942f985ed002e16e42da85ad11ba23fc482875d11ca10dca47419f868a0dbc014801712b2067c2dc85b502d6527c1698143086e40f2169c36f05a6248a0cfc36f0aa201c41ee84690a7a14fc353813d033e1eb444c871691a30f743d48895033a0dac37e48cd9ee23dd23ffc17119b11fe61ec83e50f6916661b785508a030dbc0388550887f19a4622436f8052005c23488cd13ae56d429e853f027a56dc23488cd0a7e059c4eb95b52b6611942348d15119a17dc014833f0a7a4cc4353836f077a3ce4626436f88ca11a44eb8565119a5264ada874f08ce088428088d10e8e16640b686cd2b66345421f890b135a28043da89bf04720714190839b100a1ffc70387f9130e0dbc2128506887f119423489d70aca2334a4c95b50e9e119c110850111a21d1c2cc816d0d9a34542b9875d11e2241447688f5087e1c641908d610ffe20043fc886b06de19a4212850711d1275e46684690a7a1afcad79378923b1194233850929de276a468c8d1120523362dc88cd0b6a527a466c8cd13ae1524234856f2b5e4de447d85b90e621cbc2a18fd124fe058448e49d78b6a2334014801f004a005c234856d0ade27bc47f89d70d7e150c23295a90939233646690c32b6a00a400f8025002e45848b7c5b511fd4586ad985b50ae627ba861c8cd08ca52643a7846708d2159411085012b6a56cc86185730a0627ea861c50312053f560b083f3070d23362da88cd1fa9248e2dc85b512453f468618fd109aa119423491650a9645827eac9f108ca119c7ea94ef11a53f5628a90c913f92d6e0478b5a9fa311942348fd10a963f52861c46508ce11a48b7854b22e5233623290c32306140c4eb850b0932023c46651838052007c01280170a0623fa861c56f0a0627b285bc6dd0e193fa611881c303d13dc64ac8f7105d20b8c7da4f71a58a25647cc82e720f53db627280de907f087c3ac47bb8082182c269883f0f7535e636e83b4990b1dec2354b8d8396106a169c46705a6460c2688fe093d30da41b390568bf732142fd918309ae3f824f0c5b70a79256e2dc853c92b30094014801f002e56bc4ac45fb89a6137c7f4459f821649aa2a8c59f16b615442fd89e113d224ec87982a9054a256c86249e992760acc15a82ad21c235e483449e196b624ec79b8f73054e0aac7918d791eb115465ad893b216e15447b982b1258a3c8a2a8c4651eda2d6c2348d1513c23dc42a8859f1eb20f9c1f483eb118a23ec4f482370ebe2e3285bcb5b08ca11a468a89e10b3e4b1485b90c307ce0fa41f588c511f627a411b81710ebe1b4422a88150f52225466c94a10df9430e5ad90b712761194233915722aa52a496195ad09d6276a85bc93b055e0ad48624d798bca49141c092a492b71794234915b248a0e042a1459f96b635e44c785f70052119c234895b216e42f48de89a5067e4214190859f0af2430c850908506a6348c29d90c6a37b2d6c6bc895b237a263ca67955d07a624eaaaecb5b118a486447d83d9127554462d08968a99f35e423490bd08ce42dc4c794cf1276544421289690af2167aa88c507258641a415690c4a99f35e485051bd9e46256e5ad898f1276097c4ad4d798bca005c8de4bdf8c16466a4e5c7470e7a1c3230ec7672a4112c630e951088db15e401a846d014618f425848c5918a00a400f8025002e515c4e594cf1af22f7a4e3c9c7004a16ec06a8b26938f16c44e3545788ca119ca7749d18b5a271a462c8c50a2a142c4e889cb2193119423395a68a0f141c18595ad1396141c6bc90c9061e2742864c5e50be6515a6bcc65b0a1227424f1cd971af126ce1d3829e91a315cc2b789fb2b6627c22cfc46708d226cc2cf89e28a0f234428349f7a1920accaae48d1861a2344ad689f6ab63083c22d48d1861a235cad6850911a1432e273865e9e73091494749f78a1614544fb4eeb9dea3ce47755087a196421c1a69092938f119c2348d888a0f56b44e595b1118a141c4e355b982ce1512ad8c65b2b6156de365816aab6b1194234817d0ac956ce36d9498ab63274446295ad0a1a272aad7c465092d56b633d846508ce040428055ab843208440ff55a9835e1c3aad3c66f09f1475608091d4ab430da4842503ba07240fc2bc903a82a7071c0a981feaae3) (q (ReplayFast.packedGroup 6 0x27fc0e18ad712d507ae01281e9274a206428487b7124a07ac4f9439b95825632194c3290656255c48d842f135d0cae195891108522552195c427086a2462194c25b04b2106c20e821b0e921f72163c22106110b162f385f50cbd07a6080867b0fb900960f48315002e0b144bc894d03d225dc2fc85e70bea17bc3b285110a0622ec4bd8ea9029e4c84489802501862312162c1e90cb60c52130c25704c23e94141c2a71fb5098612b825905ca4344105c2a7222507a64a6892d0df6239c3cb897303d2234c4ba88b1079a1eac10581e907ea0e6c4b8420b8df6239c0f4801d04aa005410587b306221ce445d420b8df607a400e825704b2005413090d1054a3d04105809084c3098413188b111a625d40f4879712e60b1c16288e1054e23a41958329050523a612d912c91c31bec47381e9003a095c00a820b1176024403b8f308f57096c12a825704b2423489090ff0f5643723cbc94d11c20f9c4b8892d04be23841f3897107de07a4105879691c3096c12b83b507661cfc3d3c21108b51bee12d82570df651ec4b946fb8df637c44b846fb8df60fe446987a712e923761728fbe8df71bec124892d130a07a41e787b1130218bc8a147b18ee2116a3d5c2c7058a0cac194826304c20a0a37dc1e911a625d412d825507e625c44968321129a097c84141e991a625d43d587b107ce25cc1fa89850da624b41f988e7077a07a4469897504aa095c12c894d11ba0c444c0875b0c5e1bec44987fd1a02102479a907f1e96044cabe48dd8f620f9c4b983f311ce05bc1fa89850da624b41de81e9117608d403b93be91b33d2c2048f528f63096c12a87b112e2235e36583888f63234c4ba842d1e72244a3d5c7ab12e107a60f486a711a625d412d82550f6225c41c7894d085e059c48947b183d2234c4ba87ab885625323d3c321129a24b412d82550782097c840439b925a097c469897504b609541f787aa83d30e6c4b881e91226234c4ba825b04aa24b43d3820b129a36b412f87ab92e60c8484147a783d2244c79c839b12e2096c00e8257002a24b43cb83571b2e436415287811e9d1e5e49688bb11a625d412d801d04aa0054841832112e60fb44738739812201dc78d439b83d2244c353825b04aa0e360b3838e841724b44c2825504ae096418889810f2e1eca0f4c6a704b6095412b825903d226141c688e7073625c41c4838f077a0f9c09e892d12e605bc39c820b062226043cbc94d0c5e550c88982e502263f6a105c92d11ce08b445d807703321e9c3d587b10f2e082c4a647398f660c4439c894c8f6724b44c2825513021ebe31790a48e73076c12a8023002a22ec06c80bd1f210e6e1c688e703b6009c12a8015068a050c0b58ffd04b6365a1c6c1e9130a234c4ba825b04aa095c6f88971071a4ac44b9894d078a0c84840825f12590e366f8897111a625d41f68973125a0c841c6825f12990e3612d8255210507a6353825b04aa235c4b881e906da0d640a1836521020fe447341e983d216842d2897f0e3e21620f4c2330d4e235c4b888d312ea070412d825504ae07a43d987af100220241c683f91a9a4f944b986db272e25f44bf93490b5a0d8c843438d8f5e20243d9880112e2234c4ba81c103b6009c00a88e702d60e341de83ef12e605bc19087390735235e12d825507ea0e221c6c25b04aa095c6bc838d12e625c41e1832102864082012c1d70049234e12d8259256923361488e38918b25e448989750b52503242ec67506112036459870f0dba0fea3ffc245039649dc9d592788fc30f9c42a47278e8e1cfcad8841e8dfb1afc2dc81672a1e0fac9518859258e0e3a2f9c0171bbe03449b945e5802e044c85d44138da605bc3d48801112a067468086fd027a4f5a175c1c50e32104c17587e110191666675850919ed154630590628a0f1d1c4ee4501883e106c3268c7488cf0ab4159906888cb4be44ef858488a315bc3ff442385fe0c521cece91296e4cca1b7c61b0c0a0a9c31a4029807e00a2169c6d90c51079e01f811f00532bb4238402584b609643938422803f0c44201401792b20dbc9628551002e19fc01285f3003e0b7418b81131199007e2f280170cfe17cc32f836f0aa20b4c233850708960c74089951109cd005ead78029003e005c0f388dd08ca37cc169836f08ce25a422885a12b3216620f3c8c5003e0dbc00b831111a500a64f381e711ae00a44d588d90a020b4c1b7885d16b627f448486d502ea4f0c3d287a90ffa2054470839c83cf56bc0f348e184fe260c445850691bb02542cc48d988ca125c49d48b38eda1c22014c01700520dbc00f95af116500a601486dd07e2353446e8e7311b1237628392c291b3112c2cc8ea113cd22ce04b855085a722cc16948d3812a1542459c8b3077a236446e8b5b11c223c41e388d291bb236445988fb127626941e383c1118a37c44c748d991b200a436e83bd11ba24ec1e9861d131d23765ad80290dba22cc1de88e107a6187447648d9877a234e01488c511931dbc45fc24b08b522ce2cc818b003e005cad7809690bb56cc01447ad8e921cca3bcc7210b6a21622fbc7470e65169e0e185a7086a326a2f6cfcf09a63f4a2b5cfa12b0100a62f680290ad627ec46c85152192280a2b5c0290ad517b6014846508ce53bc4fd856b8a12140c501865b13dd11a60a18778833f20f4a0e402988ca) (ReplayFast.packedGroup 6 0xdc41de83e712a61b4c2098bef05ea21aa1b8c25b04aa235a179c20b122208cc12d8259256a25540e08027004a110412a82570df6418484182f305e21ce44b5876106e2254c467888b12561ebc4b6473984b6096495a895504aa420c207802504ae418417882f3003a00543d98953102e255c1888873117224ac39c88e2902f0094220825b04ae1d949d288191022083446c88688f67231401246fb84162444119825b04b24ad44aa81c1004e179c2fa82570f66205c86c840f11960c4437d8c7f21d51bee4b5892b04ae16842d289670e3e216437d896c91972444012825712ae4e9440c8811101e1f94735895f01ee233c75484a3116a259c977895d0b5216b487548b58b4a489a40bc025116a096c12b8e4b12c6205c4b58761119e21cc445892b11c625b415182a5054e475a40bc31112ae24ac9d282a3054e2064469896d0ada30023d9c20b122208cc1cd87b3004a205c45ac8c512a5205e01282ef0626096c12b8e4b12c621cc445892b11c625b415182a5054e1d748eb47b3802a008c06c88b91222095c7d280bf0f650e6eab280248417009c12d8259256a0094160820b102e0e6c12d8259256a22d41308932916b044c12d8259256a095412b95431265205e105825b04b24ad401282c10046005445a80b901b2205c9d289af06221fea45ac25b04aa096495a8919004a0bbc7c880c3136a196c18a87fb84b6096495a89bb04ae09548308025126609fc4d1888b0f5e26f2105c25b04b24ad401282c1123210d41cb82e3135e37c419488f3137a1d742b9820b0737230c28a85111376196c4da420b84b6096495a8329137a0094aad831112660ef41f389bb0c5e1f644d140278416009c1cd8311117214443d9c65b12b90e6e013892b0416009c12d8259256a0094177831712d6092c332928f07360e5c45d439b877a00946f8832907ce238c4b688ed12a5082e013825b04b24ad401282ef04ae255c4958313062a0cac86893a50ff609fc4088f4112a61f947259365073637cc4af402784b6096495a820b004e26bc195825904b64ad445d8932804f096c12c92b504aa008c12b8015004e03643d98faf1f1a55f4499402784b6096495a80250622092c4dd928f0ec224cc01383971be20ca41f388f3137a268c2b993c6804f009412b825921a209fc013420b919610bc45a802505de09641058315117624d49d293ad1022250c3f29365127e4c048fa893d01863eba105c8cb085e22d4125928f11b6009e12c825520e6095c868820b04b20954839825b21f2009c00a893110e60f9c497816b06aa405246dc25904aa10bc839825b21f2095c868802504fe0c842e8910a919722d412d8259256a009446589270cca23a42138397123637c4194955b07ce236c49483bd121e245c476c27f02de1b4ca8348e99176243a465c25b04b24ad412a82570622246c19590d120e6082c48748b58046005406c88cb116a145449385110cb62482465c02505de09642178faf017a030c465865b062d239e1df8e46907320e46fd48e1804a0bbc189428385063e421cdc017003a17bc24985f904aa179c2fa8257011e0e6a46cc6cd2999235612092b891a70094220825b04ae09fc17889531c9635344b1939911c5233e01282ef0629231613f892a894b0094495827f0cca110419484a512da238c369936f2791222e12d8257111522ee12a825704b222c6868820b20e5222e1f78d7890e7096c12b947a9027095412b82591e260b8c79547fb84aa095c12c90d1054a41ca3efc02504aa095c4c589a304be09fc83047dd84aa095c12c82e31e691ece48c80bd11851e5e12d825911b11bee31790ec8b63095412b9542894b096c12a8fd48653096c12a83f506510e5e1cb84a512aa10dc48c44a5885610b44884397929e262c217891483d71b1443941e98d7e1c3a012c02503d607a41cb850b116d07a60f4830f127e14244a24399939a12944e2439783d224fa1b8c40f072e0e6492541eb804a07ac1b8830f03d2233c281865b11950dc601281e903d6095c187867104b20c3418480e30436007412b80150a2208f428589eb12be27244ec8765094201c404885b113f235344d3888b078e0dc22d8c0710eca08f41f08d6b06e3252c40c89250f32043405c8bc286531b141c441eb858a07ac1948370883709249474329804a07a428a832886e300940f581e911aa142c4fa43298a12233a0f5c1eb004a03d43ee87490e820c2c0f482910b621bec39986a708360094185832901ea1f743a7825b04ae1e5c1b883bd07a60f1c1da898886e30094185832903d2095412b8eb5102a550c3fd87b30a12257c4c9825f06e11ece012830b03d21424492899313b2050c75089008f2f09544b5892713364e9412f83d3102a204c85187fb0fbe0dc40ef94228df716c401280f50fba1d540f48449003a17bc00a80d50486073408c9479012e4c3424a849688d34384153915a83d7009418581eb004a07a406a80230b762c9a0f5c02501ea1f7401383290df607ac3cb87b313fe4e9440c89e50f6e0a447f4899b027a11a448385b50a9e091c9fb47b38462009407a87dd0cc24c44317802503d214244fc87ab8d7e519a3cbc02503d22494284892683d707ac05c8023004a07a42d08b2683d700940f481eb2a5e1d8c28485c3124a4f2c4f946fb804a07a420dc9c90a12273a0f5c1eb124e))) (q (ReplayFast.packedGroup 6 0x41c6f182ab1b850ce67d182a71f950cd634286870657087441f42678bc6099a194c2a924f90c9e3029476804f17e4013432580822f7a190c6231c650bf601c8d9285f7182c57942f587da38ba165c17927390b260bf8334858b1b5c6d742878ce612fa140c12d118d03f600b82ef004a03f2133c5eb296509961e2927284c30f8c957419b8566528a0ccc3e3264d009e370833880470acc77e401d804a008c00e8261058222ec0cd8265127a140c45b8199004e053c49f42658a22066c49e42618332009c130814f1172066c288895c84c3066c4ae850312bd066e32d8199919e0e6c082801d0046009c012825b04aa179c2fa825704b2066c0cc82c121a243e4839827f050e0c8449791130c0a47ec7a081132a1a197a0ccc19b03320074011802504b6095c12c892b04fe434486c840f0642253c19484a50eb625b20cdc199004e3ce41de876b003a008c012825b04aa095c0cd8e4b1b5a21cc3f0826105820b2c164892b115e258c4b688e3129e1d6c31790ed214a44b4232828104ce099419383251c2509860cd887304b6095c725802304b222ec1cb88df128215c4887419b803a008c012825504ae09644a98931058222c20ccc01d004600944b58945058222ea00ec01d03320e6a00ec25b04b24ad40cc8023003a0054499819b012216c20cdc25b04b24ad4013819b12661da44aa8023231621cc3ef419b91c206660cd865b0331066e013819901aa096c12c92b5004624cc46787fb04c225520ccc2c504b6096495a82fb004d008e013825b04b24ad417a8199004603540cd8427081a0bee0a786fa8337066c17a8027004603541c689c5029e140c4e4419b85ea009c01180d50655008e17a8027003a0054011819b0b764fcc1018ddf05fa0becaa68f3885fb096c12c92b513610bee0118199084e27020cdc0230332096401382f504b64ad4162814f0622270421386fa80470bd42f385f505f60bf40cc819b05f6009c17a825b04b24ad401185f504ae233c0a784c519021becabe83988df726dc28189b4873317d401184c5004a095412c82c1084e41e41cc89c883370bec12b819904b209542b5825b256a066c49984271269066e17a83110336143c49e42fb85ea009c2dd93f31bbe023c12b819904b209542b5802505de196c18a86fb04fe0bec013819904b6096495a89a3085654344c446fb804e066412d8259256a24cc215950d125d0bee013819904b6095c12c8e4b1b5a0bec17482e32afa512c7da42fb8332096c12c92b5004a095417d82c105ce23cc4de85731f310bee12a825920fa170c83d419b8ed60664013825b04b24ad401289bb128a10ac13f899b0fc226a20ccc2f5004e0bec4ae819b01aa06620cdc5f90bce17d42f794c083330bd401382fb12ba16ec9f98ddf00e2080c09e91a3037e009422085f904b6179c2fa82570bde023c49588e30472066c725895304fe0f340b78199273e1e9407787fd12be4f24ace896e8337005c47182f5004e0bec4ae85bb27e6377c03885f90bce17d42f789631582066a17dc02705ea143c281896b029e257a0cdc171004e08e412d8259256a255417a80250882095c2dd93f32346080c0e6813d12ce066c38c87a90cb625ac332876110d61b3436a82fa882703dc8e8440d9376143c4da438d939e143c4e242fb8776254a17ac8e1071a0e6c3b48027004a007412a825704b2005417a88b711720b0421588bd23161f8404888c104fe416c3ee881285eb009c79c83bd07361da41228d9f071a0094220825501ce0bd44958943058210ac0e2892f23161f8419488df1262251c11a816f041a1ee43f582fb0e6e15cc20942f5804e0e6c3b482451b3e3ce41c6802504aa095c12c82f5081a09fc39c802504fe096c12a825712da259c0e286fb2316253c190905d06ce057480346fb804a039c220801d002a024437d88e2881b009407383bd0882096c12b879512da259c4a981c51c9621cc4b1840d11c51e562158795231621cc4c4479588560094160801d04aa095c12c801501221e543f088ef00ee3cac78a82a70f2d1e5601280e7077a110412d8257080226643da88eb1c96071411a8077132e15c40b88c7885eb009c1c6801d002a225c1948dad01220bd44a9842b13110bd6012825b04ae09fc17a894f11c60c8403b8f2c85eb0094160842b05ea23aa1c6c02704b6096495a8025003a095412b801511860e344de88e10f2a0ca46d68955126623cc048898b1346097c03b827f1e250e3612d8259256a0e3447988e10f2b0e6c12d8259256a009412a825710e6255449989a304fe1ce62b5865b29e10e363ae879504b6096495a88c307361ce41c689a28f2b009c12d8259256a0ef41f18f39135d0e3612d8259256a095c72589b90da205c42b98769004e09543ca898b0fc226bc11d86a707191e562b98235004a039c013825b04b24ad422088d10f2a20543dc85b9037e11544d78245040224cc05c807702191ce60c5825b04b24ad44618025003a0054499809100ee09fc40989548df708d45f7840905e910362b88171046a01dc63c4397804e251c6d6893086e30f44209885e8657179c2fa82fd8622197a17ac02504ae096413f80771e550bce9d2923305f9082e35f8404804f009c10582f3122208cc12d8259256a25540e08025088209541cb832b081210344ab8df10652238c4b6875d0ae6) (q (ReplayFast.packedGroup 6 0x1ffc498892b0b42085c10f81ff06461f1c4ac860504d607f426585bf0b7a11ac2e8881f1042171c1b391cf107a1ddc99486991d0218cc68b8e7f08ee15e42ed85090955256673c81e106ce2bda4abc1fd099616846e68dc10d1e180c235803f1499255601f8e7692a70d54708494f8b4216fc2de85c10942153c0318021229125360fe84cb0b42362c6e68dd90d1e047c4a5c03f1a96052a4a2c54b2409250e994853c92830c2418b493f8cb64ffa494c68b0d1a24a46ec49338b421502496c5a11bd237346ab800d027a22842a28929a8b63702440c3591101249669981931d092486308869928420cfa3ffc8670ffd23ce08e8e5690b3180c7d448539a5636e472147ff8b4237e42a3457f83260654697446184fa11841568d1e8a9b1f1c0a38531865236e2291c03d2a8d13b630392df1b79130e11b88f285e703bc33482f288fb152c275854d09da214c2c5443b9baa15e46ec41fd924a07f426185230b7a10ec3ff8931125a24a429888590afe16f449284c303fa24a4291843b0ffe24c4496853110b2169423e4531847205c42b785bd0eca0f5494d8b0f169a2484218850b1bfa28544398b51061e1b442988b1a92631684a274859996e2cea3ffd45314d1130e26183bd0876249479c87ff10b224be5ea8cbb158e0f7462b485989860ef4426c7430ea24f8a3ffc5a126f5130e21d89250b7e24c4261457f8a160c4452744c3898624942d0874b0e86085c10f85bd0b821ccc0ff8ee50a72216467a8ebd0af23b22261c4c30b7e249421d8adf0eba07f42d085bd0b822dac5e08bbd177e29f4368817104724dec2bf8b89174a10c46fe8a210a620c3c5be44c3924a10ec2df8adf098615fe0fe85a10e961d0c10b821f0b7a17049bd8311061a518c100873303fe34943ff8ee50b0e147c49944c38b4224940fe843b0dd6130c9bd823f0b7e2b7c3ae86eb0b7a1704a3184051b8a15fc60e8c1b183e2a543688171108628ac1878bdb0a624bca2bfc23f0b7e2b7c3ae85bd0b82097c9798c6918d6319c55586d102e22134298857e898710ec49285a1180e4dec62b840504be518c6e2443b925e10ec26181fd124a24a43348b1b0a160c3c50a493d80a6049221dc92f087524ee08980431a320252497c5a1042e087c95c457f986a0c3c518451b8032025221dc4c303fa249428d8b51087615fc59d88b387c22bfa2bfc9250b421d2c46f892f125910ee261892503fa2c3c21d8b3b1252249423ec3110a16285221dc5a10e961d0c21d84310e661b2c496443b887611f4492851b16a21b443ae856d0b7a2d342e08dfd102221a4772857f1d79146e3a888b2898707f449287510b7a076c2d2851b1252130c67a88b38d7e22ca261c5bd0ada130c6358161044a085c2de8ccb0a16295452744c38b7a307c1a2865704ea130c5e049358b4239b2498c751126124ce6ee8e9f1c9a3b243dd8ebc926305349db41fd83fa24ae09e85a10e961d0c00187328987097c6ee41fd924a168410b821f0b7a130c0fe892b125124be1ed8afe925b24942de91f8898716843a5874309861cca495c509169e169467947558be2178c32f44c38b7a170426189250b421d543a582290b7e085c10f860d0cbe07fc2f886451c3210842998323028e09f4184892b1cfe38ac0f0892c925724ac3a5821f084224942bc85a51c5a24b65988b0f05822c6a495c74b043e108449285bd169a307c6538c4303c20b0470f4929924a16f42e08ce70b4a2d22493c1e11d0124968f784cf09b23a5a491c05300aa049248ec00f1a31246e345868d12333a6c48bd45b1c8524561dc83bb07d20d021c6cd0b0719244e0838e89054e371a2b5c56b21a23e9417290608dab1b54a37472787ce1c9ca6a83b70e7a1e9a32cc6872b05194e32986590be9243e2de82910ece1c7c3ac890b8caa1974457490987ea556a483c011003202c404881b114d921fe021887e920b0c4445249038fee35f2480c8ff15d615b457348ff8ade339247dc0fb01fe1eba422ce9506850a3e422828e91e705c497f48f184b6095412c90f720e20d5c88448ef8ae2522a476ce4b092923ae293856491d318d4a15807e91c701ac69348e183ae4d5246fc76b2875236e39c81fc91b34c1490a48d7a14e0d6484148d5848a1dac0e68ded0b664daa469c0ff0055233e1f49388919716d439948c7848208640fd88c5819603442fe48c38b5e073446a48338fee13f4a754001800200240a44639906611ea31bc0a729b1173e31c85cf0c6d2276018889c82b3187c97a4017802e0562460c0171d3122f600b8ae88d87005c36141d1802e0742144c017051122ee00b92e89173005c91a48b7802e4dca458c017274d22be00b943c9117005c9a046bd802e1af2439c017187121ae00b951a907f005c5ab4817802e2582409c017186d1fee00b93f88fd7005c98747df802e4f7a3eec01727c11ece00b93d28f5f005c9d14797802e4d2a3cac01724dd14b600b852c8e73005c5924737802e4b32335c0170cd51bee00b924e81c3005c070469f802e46da2fec017236917e600b91b88057005c01545f5802e17f22f3ca9904be16c655687b48b1f16f42ec8ddd1baa37642758cf8898b138477244bf8d3e163c29944a58db65482207c45d239600ec97d440d8b4a2b5a129c11d0d1a094a1cdcf352a8a3c521ccc76526110e5e2cd8b26871b) (ReplayFast.packedGroup 6 0x9ec73a8e5b06d20dac6f28dc4869b008416f427b80521cc402d424da84252020a5c14b06a60d441a780031b6a37e46f4414b863e05240a583591cb6171c7478d3b1a6600c43e38147055a014c492807f0f1620a447b8e7882970c7c0a541fd801e4c0a0a5c14b0d1e37946e4414b911e36720a4c149068a1f1c6fc8de506ca052c0a38eab1c1a20a43c5920d077a25742538d4e82970ef43a8822504fa0ee40a48df90e86085c0db871108b6469a0a4c27b0ea20ef43a1802900b607f4386824d0a6e05241ed83d3044a16fc10b845b235233041dc827d02960d2e6ec854b0bb1052613d81fd0052016c1a58de90292176429b8dd9077a1d0c2df8751049a1c342a586f517950d2e0a5827b877a00a402d853b12ad05261de814912ad07f60fe8de906ca362a0fec36106c636d20a4c88f049a223c1a683450292052e1b1835b1d1d05263e386f9027a0034014805b0a6e0ef43a8822504fa0ee410b8dd91aae370402481f9025a160c19f818b037617ac6e6881d1c1637444278574805308942df8751087600a40a58df9029224d40a3827d077207f413d83c307b20f74649856f129909ee0a58935087608940a381491bf200a40c587c7045216fc10b821f1b8a39a4153944a83fb052c49a81471bf21f1c21d81fd099609ec6e28e5f0c0a0a9c708427b88761d441128935028e09f41dc814b1bf204f43e382ab129a1be423b86171b99093676f83631bb9052e12687c7064600a40ca81fd099616842df85bd1d3e153c49e8859007e046c1a588290f46052c0f08e84849b0c8c3e3843b03fa132c2d085bf0b7a397c301853f0a8e153ca2d8147023638ec1268dc5054e254a126c43b0ea208940a3827d077207f426587c71cbe216441487a3007e396c0f0814b068a0d444908e3a828b4f047344029887609ec01487c7028a051c153824d1c0238ec09e85bd0b7e4ca4254424d84f610ec3a88225028a051c13e83b90f8e00a4302824d04d607f42658323001a14e48d28d651cbe399c71d845d1b7a1eec348881f0c76398a13dc43b0ea208940a2814704fa0ee43e38029054e09ac0fe84cb04f60c8c0a491a512561be429087b50692390c02089a08a431b2c0a2427b828a051c3e38029054e18144208361284e1f2c08d87a10b0e249a0a2c7c7005218140fe84cb0b420514158827b027a0d8470085451c22245a13dc145005216842df85bd064609ec1b183491286395a13dc7c700520514158875108761d0c385860503fa132c2de8e111d561bcc3da816102ce4f3a0a2c7c70052181421d81fd0996397c73a8dbd104a21e40a28e3b06ae1a342ee86ae828b168468e40298052153469b884d1bca37e42a6843b03fa168411287510a42051c13e83b9126202e40ef8037028a1e6c8e0858f04f6253c273427b828e1f1c21d8e5f0556011c74984b1072a09ec721458f8a42051c3e3843b0a9a21346f2893103be397c1558751044a09f41dc8037028a1e6c8e087f30b1e3a4c4298e429263148442686110a9a487c6b64521909a37946fc854d0f8e10ec2d082250ea2397c2a28eab28b60d941db8e430d1a55fc44387ed0c2a0e54290484d9b9a15362a6803f0c2f37943e3860303fa132c426846a8b1f10ec3a8822507720dec4904145828a001408d811d023e0d142c394f31c9115363e3860303fa132c23988210eee15346fc858f126224cc30b8e0b127b168429f945b1c99185e3088029087634bc30b8e3a926737943e3860308760474950834b06a2396a498c5a10a8d24b61ac92d290a70e54258458f9bf216840a385468a434af4290454d8f8e180c0fe84cb08e6163c0a3854d1259163e21d8dc50f8e180c0fe84cb08e620843bb858e909b10ec6e288210eee1f1c0068d570a9a163e7058ddc8a9b10ec6e2882510f21f1c2df85bd0b82051c6f48929185e0d346e08e7b2652163a014c0291bca21346e680350a9921363e3884d056a00a4191826b087608943a880330c0a1534429827d00a60ee403f93ef0f163aac43b8de71261214e1c2814700aa4fbc755454d8f8e213415a826b03fa132c2a688f71b564fac41486f310a521360fe80291bca1f1c21d84cb1cbe371447b803505662ac4414884d0515214e67e884d8f1638920a4c43b109900a609e895f1266516c3e3843b0292397c71d8603023a00a40f08e5a829307f409e895f1266516c01880710f8e132c25387870f161e7c4148853023a0d2c0a444a7856a00c403f84a7127924ce21d81fd099624cc733854d1d35257e09e85190951257673a8db50322353a4acc959007e00d468d49599b4200c469b495792ae25646cc835b1b3925661b083671cb5255e6e28d8b06ba3722493cc8f000a047c49349459bb251fc6c5434d869a0d246f44141907a0502418c54b128a20c4a0e494d887608a41128217043e39a46ee8931a34a24ae0fe84cb1d3e393430583491c21215e022816a8d1f2594747834f1cad10ee21d868f12691ffe1358d708d1f09f40a345ab86ea0e7c20045798bd24cba255cc9519c111de3e3826b03fa132c1b78875104e380c73c800306ce148a21dcdbf0f8e1ffc2d085bf0b7a24ac191843b054e12ac2e393290a7d10ee495832312621f1c0fe89350ffe132c2d085bf0b7a11dc6e6868f0c0611ac41288570956171c99486991a2e10ec2d544ab929a516c4ab4477926a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c0a382a71121000e001803681d700342e840038006051407582af001a05240cb85d103ce3aaa138c50315cd079e00180eb27de248c3e34149800603ac157800d0ba23a7a0a2c00301d60abc00685d11d3e00a402d8535000603ac1578033001a223c2e8800d1d3605146d087870f3e17120a2cddb1c0a0e12075c0eb0052016c0a28d8b0a7603ac68f8ddd000600346f489290dea54ec6e6414581d6347c6ee802900b604f40a4853528b605146f4414981d6347c0018ddd032e3734018813d001a37644a2811f25c6079c3cd85d3069609c20a0c2390da233ba001c00302823a7c6a280eb1bba0034305849908ea3b8415290632b0a042c0a48d7a84531f143bb9484828303ac6ee8d4502821f1a0a4c5bd0b82132c26683fe828300342e0826b12460acc3e0860523f61f140828777280218ca001c003006f03ac68f800d0052016c01b86091a6e01049ea882510f2050429b8d311a8505060758d1f0d4e34dc02093d5104a21e468d85430a321fd40a4407f8e124f0201bcd3701d6347c6a7800d0ba203ac3e38461028d000e1148141000600dc03f80eb001a09ec1c18de91d563b5c2e8427b800601fc075832904f6064c14543298d9637a2145c6cb1b6909ee365800d1d5636d42a1860b2542516c479407f81d60034014805b044a16fc10b87b5155a062c0da853b1bd24c6403f4037801a000c01b87b502371bc43e34037828209ec1ba813d023603ac006828b006e37046e680351a5a487440f883d0ada5072145c00d00661f1c13586f10566512213dc0eb023609ec00185bf044a085c0da828b1dae512a145c00d1b1600c40c989450f4222346eb87c684f71a9c075802900b614dca2d838e828b37046c58dcd0326093a08dc0eb001a16fc2de85d30d1224a4346868b04f60a2c0c98145065214cc08d92a112350ca613d828b032600cc3de87c705664a22145c5bf0b7a4d8213dc02900b614dc1ba8e48806f00a402d8dd90a6e362a001c0eb0e861d443848003032600a402d85350f8e003401b8dcd1bb2000c30192e284530034014805b044a1d0c10b875104521c2429d86c5036a2aa400685bf0ade317a114c00d044a16fc10b93c1036a058410fcc5f029715b43da4141842e08940a080eb1b8a08a410f814b0afe39a213cc2b30ba1052e72f800d0052016c30592e31cce14d4a2d8e75049e38ea0a0c1411b31051601982a51b4d00de00687c7028e00dc3e04141844a085c0dd802900b603ac6e28d2f001a16fc2e0853b028a397c2e882a51b4637d2075c141029603ac13c8e750052016c1148225042e087c29b945b1b3238ec7348e5f0afe093e303892c8283052c13c8d2f049e03ac11482250e8616fc10b821f0ea21c34734944b04f6050414582ad0f8d05063a8814b0e8603ac13c870d001a1ed40a08d2e84f7052c07585dd0f8d050610f8229044a085c7348e671cea397c2a180351b360de440f81411c75051611482250e8616fc10b821f0ea21c340a2427984f2093c075814b0ea21d0c38687c71bca0ad42ee8191150d09e612780eb02961d0c2df87510f8e1c2c6a293c128960aac24e84750249093e0a58225042e06ea075c0eb0f8d079e154800d0052016c2de85c1032e376c9f587870f3e171426284cd1b4903ae014805b0a6a052c00680eb1bca37e40f38e9f1cbe256469b8e9b032a171415589230efd079e075802900b614d41148225042e087c0f3892311ee0ab441483290f16227473441e7807e00346978d431a8a382ca8485c4829737946fc8225042e087c0da92a31ade07ec0a58e791d3e34dc0ee81930942299a0a5c1e71bf2089410b81b50e861d440a585bf049b12849e041e78f8e180c9518df91ade17042de802900b613144ac8de51d0a351475e81dd09aa028423988290f26042c062414b90ce1c220a4c5bf0b7a34ac9948d428243296c6ea407f9d56353c67e803327aa48f403f40378f0a01fa006c27b001a00dc6f48e8f06ce052c72b8121029100360f3800c80ff00cc02982a500fd00360a58e3f006e37241b68d9d025a05241a2802900b61f1c006826b1ad207e4a5881af1d0a39e469986f11a5a267c27941e7806e05240a5836906d604846e04037829600a402d824f006e14d4a2d8e56806f093c0a4814b006e395c69d8d2b0f8e051c7218751044a09f41dd82ad124609ac0a48df90296365401883450c0623dc41488210f161ddc03f863503161bac20040378e96087c0f38421049e09e46f2803706a21f1c1268ed31c6e353c7558463023e094404f892325f623da1a8c345241909e63a5821f03ce10841278345049a09cc6c3424d868a184412641e786a2093c6fc8345042e087c13c81fb0f8e37949c38279057e0d143768d8703ce48346a741e783ba248c01b80a11da6047c2318eab0c06135447b881f1052079c3b9879309e224321a8c24f0052016c3988e8e849f37941b5824f1ad209e61a28272849f16f42df8df906a24ca46f2836b1d02047c34584630f8e18041358345006e093c70f8251013e10ec3df877d124609e221dc02900b616f42e0863d098a39fa127cde506d639e46f2836b290639fc05080370f8e18041a28e31049e09e69068d32849f1f1c491881f0b7a16fc0a48df906a24ca46f2836b1d02047c23183450ee6093c6df839f05fe09e21a8c14b1c7e0dac6ca41498292) (ReplayFast.packedGroup 6 0x51c14f494f80b6051c494829e929b0e9c02d46418c82252e39185f4928b390437185f492871214314493d8892056491d49238bd2248a49ad26b1dd2065477c49339fce1bcc7f24931a4d63bca496cfc70de23f2a495c159092124a637286e10be924960e8859c8cf3292c492467585de009433c8675124f1b0ca33464b8c96016a492c51114ad248e2f886e892431c14383805a923719142fa41898042062248cd0b10de242ba48bc22b2359243622485fd0c6521660cb88588d5f01ac357490782b21cda46dc8db120e460437a917a920f1bcc37c917c91ff09040fd48f3915e1c2a471c0c30182284a46dd14522861bc48a048d78e661d1c31480e0915b1ba4230489d8e8e1872280c0a90a020b62447c0a701b1223630d86f1001918567c08fcf1fba3ef430a92a71b3522262ef829e910f18944d9487f89a2443242cc1912079214e7ab95252281213e13e810704560eb423885f4909b029ca4b483d853e22dc34f80589077086c40ec21303fd1ffe0fb81f100b11fd67ad84048fe7062402c436da28a0db48164129915e04a23e4c0432a024e84231c5fd08c51f1e39683228f7f180c72847bd836206a419747bb8c0639948e5412380a6186c091436586ca429a3d1c32f01b50a860a382a08f4339cc387860d115d1e6e08a810f00b11e4602e94388277086c110813a8efb1df45144787a9ce1ed23c2c1d10b351e069be870c8eff04c40c4477d8a163042340c6d30d011dce1b6917c8eb308ac19f44c98b2e192c26447518e3e016a3a5cdcf05150aee15d84548e8b287c2858bb28e871c7c0ec44b983a212e405b47398dfe0162393d49b04be1c32392c35506c24492389cc630a123172386cc190ada304a37fc1d30df7073c01546ed97ca31546308c33275a3142357c56126451ab605984c68d3709bca69468f82fe04ea340c27f079e478232cc7dd023118fe223817b00b118ee0858f668c67091c07a80588c2f278c46b8ffc8c23564494345dd86661c9a2edc485092d17662f485df0972197c38f84a681fb03f418445d580d2019402c45d3843648dc8d0867309fd171e01a84db1c9d171630091ba8b83045c02c45bf882a01622dec60725cd163e02284788b0f1c84399457f820249222bac5730eba4f348f294508a9b02c402c454b8c5e0f9437f4523848a4b72290c059116e11e228bc6e7030e45d49c8802b0fba074c02c44f189e213ce279819703263fea279cf19032a3c02278d5391e4513168d48b810f6a0f2c5c240018002238a257c00110fd05660008158895b000448344a98002236a253c0010cb111f600094ca88f300048e6447780024c92238c0010c7d118e000957088c30004aaa40178002005a22ec00116f110ee0008d7e87ff000471a43858002569205dc00101750d46000947c86970004678432f8002288a194c0010d350c8e00087448517000497b427b8002548a0d5c001035509be0008d2084d70004389422b80024d9a112c001273504ce0008132842f000439c41e7800249a20a4c0011159051e0009294828b0004711412980021bea092c0010e49047e00091dc81d700048ed40e5800204a203fc0012391016e000875880b30004115405780021a6c8d9403d808a1e0201bc4fd270500a600082570e521cb432a92950be9003630086af27f618d2001c5d5095d000600680010052016c0fc800302264a62000c001064500363c880018052016c52d800300fe4aec000802900b6377400687311bd1003601b803f0f8e00f4072882510f200344948dd6800300dc01f87c7007a0394410883b10521f343d1881f239e20ac13580eb0006003401482a71d6e04946df814709d611e423d80070012016402b8001106a12b44a5818b0bb6070c2c08d6f017a145c340862f2a6e15bc68991f080ff1f1c075807f1baa0a9c01b803d001a385408f8d6f05d239fa08fc7c7024a11d4001802900b617042728144807b00dc3e380eb0006170426584db099a00f46b9811f024a11d40a2c1130243125c44d411f80060a9c95d811e81d700dc01f80eb0f8e180c238411f806e1334014812100b503ae0a286eb023e03ac01b800d0052016c2df87c70c0601fc6f485351bb24b8c0c5944b1bb905164108777006e1f1c1359270823f03ac4108777006e1f1c13592710de2000c95d8ddc81d703ac01b411b94b233ac2858a52806f00dc74f407fa576000a01ec02914b6016a01bc0370e8616fc3a8803d00fe00dc755811b006e00341128743042e1d4408f870d293a06da08fc037001a1d0c3a8811f0e121ed208fc037000606bc2a185191232368401e85c10b7e3b447498eab1236343c0068225042e16f4a0383f319ae338466e8cb30d5a1d9408e800d110e1fb419781c50e3211f201ec0370e861d4438480371d56246c00685bf0b821f1c30086f10d5e22243bb87ff007a142447f8aea807b00dc75586010de2246c00686af11121ddc3ff867f000617040478a5e806f00dc0a2802900b6089410b853b036d00de0a2818b0052016c29a8e9b0006003469d81af1b9a368408f803d191e1e7c01b41458b7e000c0a28e9f1a763734014805b0a76368401e85351d36047c00687c7028e09ac30282a70a4609bca138aad0f8615c41bb883d283a390a0a2ce9f1cbe16fc0a287c7028e0aaca2541458d8a00343a187511a061c443da40378f92)) (q (ReplayFast.packedGroup 6 0x194432b88af13ba1ca413d805b04d2299c3f882ce82531a1c342830f0622007409485d9088e09c459a82d3080a194432b8987125217ac253826b0e521c7c1a086eda2521bb2169c271166a49642ec84470fbe044408b86870d0a007436e827b08e2261c13587290e3e076438584c700b23aa40c38d49074a0b4a138c1170fbe04442ec844702261a1c342830f062200745bc86510cae261c4948ad7094e118413587290e3e4d441384b79803a21ca4fac4470d3e00ac02c81350775176618785d924b24ea4a01831102520fec0898943120a2e924e4c56b145627d430d89c91f1e41c4511c2e72119176608987df02522de408b808b0222288c23c86870d0a00742ec897d0e6d2de6188812907f6250e00e87a18ca21e82094c7df0222045c342801d0ca2195c0948447125209ac25387290e3e250c92c8b3503b2016410b839107420e3a4a1c129088e194432b801d1252129c38f87290d0a1184187826b26a21a1c4c3895f0fbe0444089811706222b5c138cee5088e250c3fb8d7d04e22bce7ba8af31f6a0b8c7cc4af385ce0ba483d4271a76e2bcc60185730ada09c2579cb7910fe3f4c2678fd890ff0b9443f49439286015c29e41298cae19440898687003a04a45798a2294cf299c0834a23a86e0c4448284031ac639641738e1a82530c3ca0186570ca2044c3438311025249649d48a23120a100c5d2c9f5120a0c44201830f171e54fc2b58a6706712e3e8a08fc705ce4412511c01d15e504a618881290cae1944343801d15e617661888403120a2b5c18780850532184c0888113022e1a1c33f85d9092e176c5bb8159276e1c84870915b26a227d45bb93b7139242422ecc4031aea3b9451186e30bb12bce36089788253195c32886870d0a007409480e10e6e100c02d869d0d260e22576caed15e52cae1538b2a96f33e4426e90a296af074435647df8226045c00e87df010602240ae82888fbf195c32887df0226045c3438685061e0c4400e8b57080a2de402285b90402204c93b91a31a0e46848f19351130615ac4828b7713612de60898b5b8b72080a5abc1671cfa080c10e8731197211841c783a308052d062018343070d2c960b3828895e722141748bd11f4d2bb65768885971e22147c94aed854e0ba47f28ae7899a3fb23efc1110226045c3438685062200743ef86510cae22bc57393e507f609ec574c7290e112b9e00e8adf8cae19444578f6e8fbf007404180890fbe0a2410081af034a467c3884ad7890237ca3cbc0d5048648c4a8a8ddf023209bc3cb4ac1891237ca558c16f07312ab679284dd09b23e9a536c4dd099e13647ef4a6789b626c23f9c1e70fe5297e13f8e6a94b754540da4a59a5e620443f28a590a0616a45a04a59936230ec7358cc694af127ca704a5590d65452529c7f7093d293e31b8dde93632ec44d88c3a86a3195c328896b06a2280c2fa4a4d86a253942fa4a2ba20e3f2c17290948c63180c31849fd8ff227f41e983db159d27f64fe87b4944702cc0c48e6900b230a4a254a038dc618a2329c5f90e6a539436f865292ff06044bf4a018dc6250a4ffd0df211e0a9c8a849fd87ca0f8455349fb89b2136c7e4433986723e3a4fcc6870d0a087419581590e6e1b7c24a49f5a2023f0c172908e93e70bec64242f384fe0bca4f8c6712b1127be2228058898b46a426249ed93da27bc15690e72012436473890ee93df45ac8c0912d1ce241024f6cf671ebe3c1c7388f4e93d7402412790d893cf3d947988f671ebe0aac7ab92f106e63c1c1278f4e93cb01ac0be849493bf41ac00f4123a1ba048c89d49db87720eec1b9840493b30394099854293af0ee4a6d83ba93a310740ec49c9808227224e7ceef02463ec24e6c0410c36272615387be937f18144df4123806a048a4dfc033137d048e1568122938f419479049c584b2020c0d48059087602c437d428385063e92318d38f0c612706455808f114926fe15991be937b182c15292d893770f941ef8b3c93734274416909a936f15cc6c149b587ca0f7c65949b3899a20b631e80a309d620b428e46ef83ce01640d486ee936309fc64349af8ade33224d6c5fd005603940db49ab806a4fa403d49a992d2315a4d3cba5177a4aa45be4973888a10544b949a5816200aa4d1c2d9031210ea4cfca7b0ade2ed24cec6e7030e0ee41b98e4a891f1234247899b8bbe51124ccc04d02c2470a4cbce4b29d635f24cad3c129c253ac725499394e629e41eb8a869323431415a8f22898b13143da83e11d45263e16d85e90c9a016c16d843b0be205f4374498b9e5e0e340a3829a897f12fc2a14989864608ac1c749878ca2195c0708960930b332c61d8cad275a327a2aec55d0a7d260e49483b6930324a499e49358442084c0db4931926a24c24bfc52b0ac91c063ad870092fb0c8c19485428c6f012431b479781e21e5a09cc1392401252e222805b024a252a4bdc1570055037ea8180de92f322bc384497780c625ae3b4896b00b525d62668fea9173032c45c497380b225c60988758895b4ea4322948d095925be19780de92db197432a8928831300640c4496b82b2124c4b3c6df0e6d1abe25b91d089ef1abc27b805892cb000424949638baa0a624b0c92900b5257e36e83eb0c3925763b3827a9113470c13a800f1111256670c94b092af19c4177802508921db4457805a92a7) (q (ReplayFast.packedGroup 6 0x244c6148c2f9be60bca614c08f0eda51b4a388ae995d2016a613c1cf0fd50bce6028bd917e60bcc6084c1f952615bc6094bd586220c3c00f827d0fee37cc6088a93180a2f545ec4adfa46639aa4f6c3452a864bc41b989ec8fbf2b7c22386dd0eda1f7c3844adf8622007456f83fa88bb08643bf845d071d306e916870c9807196c5b54c01848e007c2b68b6f16d2023c9164bef8ea61fc25e0c01f061e2f045af4bdf803e39cc36d8f0c97b7091c13991c32a2a4d625eac2371cd648cc2264bd1871a1fc25e1c56d16dd2f0613e87f71cd637cc5b64bbf8c7e02cc3f54ba5aaa630341e38bf8973f42448ad82b31eb12df65be8c0d07be2a7a5bec3e107ca2a425abcbdd1cd6309a598d517183122c645886d90c392c7e373826a9367007ca4389b31d512c7613e829b028f041c0a3414b82962fa24fbc0f101e61eba4d9c247244a131c92080b3035233b2483c769120e37ca4b2cd3f02ca18c2481ce4b0fee3452092c5e90be21ba409248c5a42a2314a8a48ab82b225922ecc9031c950d1e00f8a9882832a646058c0d02822a42034ca95180e307461182371d8d007e034928b009a004495192bb061e0c449d48ddf13ee39f493c8c970cb619444fb806925464aec918928b00220c3c9d486870622003c342860f04aa0d1c3a3892912d637cc6ba801f115e254c455913d227e437489d89b321fd0d1e03492bb2546377c9458011061e4ea493c865b13ee48c41888685094e118438f9595068d007e03492bb25465454945804d21ea2c74034860f2516013495192bb0ca248c412a85d9003d2c76034860f04ea0e04328868704aa25e24dac9b5158a0f8456d4aada2d641048c0824f2259299e8c28fe294b33d7c15690e693ef01a44e7d2bb094127163b4898705352706932955080d3196c034486b84fa041c08a879b10d6258a4d3cf9505ce41da4c7d0dd054e450a4c5c01d0402080c02288b6930b428c7b182b322fd25de1728f40920b3e6c173907c91cf0ba41718fb68d3b450484882e91f8d18c610c80b70d3d17ce37886308aa3008405987f284e3271c1718f351e8904a62178b1e80d301a422381290d0e1a141878311003a194432b8987125209ac253846126a21c7c2a88c3d04e2263c4c29513192e032c068869f0f3617cc14b869d1e4921fe213843516611bb606580d113e91a7626c84cf21520b8c88a455182520c3c342865100d2007432b892904d64d442238461094e1c7c1888ddf0aa2263c18d87f71be63b944c2951327e2325a2a8c1292a2a0c3c342865100d2007432b892904d64d442238461094e1c7c3948687130e0c4433f810509362b5c3fb8ee5063615ac1dc83bd0aa2544c442907505d20b8c17d89cf1f7115465be8b9f0582269a1a3d51313090c6eaa182cfaaae3cd417389f680d3195c328827102520c3c188801d0dda02e49d580690aa23cbc5c98ba316f62ec416787f1115e18742228347063625dc5c38b9d06b6239a167cba311562eec3af89c10d3901a6094830f0dda0b3c13e8299020e01a443f869a8aa304a418786ed27560b3c32b865104e21a14188801d020a24145d18b7b176215441fb88af13162e1c1358431173a0b0470e455197460ff45dd83450ebe27045ce82c1084e15447a049c1a6e23a5457e85a7176d262e32b86510d0a0c3c188801d115e09ac253871f131d2416094830f0dda4eac16789c524f221fe31b925e8ddb0b3c123865104e204a418783112462377c08c896325a23b8c2b59279138a26c45ce8ba316f62214160842710fe3eba167c2cf0ca209c40948687061e0c4400e89052756045494689770fe22704797898b0532258c39487210e3e006c31b92c71b621bb24e0d28d17262e8c5bd8a7b177608dc3af8455102a2004680831f296a1a7634e8b9c920b0b3c13881290d0e0c3c188801d2462377c3f8890514b23cbc4c5829923621d1c00780192776270252ccba317622ddc327927910e6109c5ce49c98c6e0e3a2a8d0732216154486849c584e204a41889543192e053caa09488938304a4187868504d64d4413883112462377ca8a84a708c21c7c4c789c1053246c400c826f1be635d464b9513195a29648e249c18ad62ab44d8498f973a2e8c5bd93ad176d25de72c8e1b05c6370a4b9c427086a2c72439cfc1211a0b9487f47f18cae194434388af11e61f7e39484a68d3b109ca8e4387a2223f6417290a2859f0c4400e8873080509c625081298d0e1a1400e8117022204a43288657059e09c4223863f1252260413584a71a0e1ca481342718252023c089830f04e250dc1348a671ace35741718d5484e30b3c32882710252044408b86870d0a0c3c1c3898f296a10544b981ab16b10e1e1879403059e194413881290112020c3ef81130622007433f838716ae27045bb89c8870f023c0888113022e1a1c342831100b249e48e381ab02ee2bcc1ff8387043e46a464b9504859f195c32881290222045c187801d035e0b4c16784470bb324a4a0b84a685a70224a1b89c4859f04a40d7808f061e0b3c094811315e60c3ca01856b003a045c08880830112023c32881af03520b4c138831107fa17644d888850d3a5394a4d8aed16551a7632b86870d0a0074070873700b61a74a8545d9803a06bc0478685282e25da169cb5700b20b3e1348a67059d09c6094808f02261a1c342830f003a) (ReplayFast.packedGroup 6 0x50442f8c09109237cc23a858483c3196c603417f803e0c44063817e82832a446058171047230342b98b7d1952050442f885b0f521f940d082ad1cd5037e13e827f178e2fc2063c01f06222de45be804b00f6031c11f92f312d2037c40a87a904c255ec21f865b08a6078421985a9091e2f9a0f0c45303c216a40ce816f17e909860258b79018e037c00f831116fa4bcc40a88010f5225a411f876500f60c3c1308347087e123c2f9843303c211445f445f396322c4c58281710da22342247c4470ed201ec00f801d0522196c4c386e529ae114c2d48bfe88a72c442818b0e887f007c22943478b4208fc14b81e10b5216941a38bf703390d1e5478a951c4e2a6a14bcb13160652f4583426180962de40638769003e0c445be89690b4200741878df309021fdc03486570e6e3cbc07094c504e9037e00f831116fa012c00e89690b42204c08980df01a2035406581130486012c00e8311061e0a440a992a300564eac1c68f2f0baa4dc44e28a4f0bd60a5c5a040df84e62e7a063c01f06222df41878a9906fa55ec97988110fca037c2b980c71511037e5ee8bf904fe2d5a025c311003e012c602801f0622012c5488b79181a100c202826116160d1c60582910cb638e406f434784721d74187801f06222f5c2208447003a05c436887690522261c3728ad704d6016c6048bfb0e2a070421f42618622007c025817f8cb6053c06fcc070a063022025cb7901be0c44201804b088e101400f801d0ed20a4432d89871582521a091c01f0cb6053ca4340df96f2012c1888403030e111c202801d0ed20a444e9898680972de41a383bd00f6007c09192f312d205fc40a85a10f52012c6f994871526304c130845103c22c32025cb79068e0c44201801d061e1fdc0f592f1091e19bc483951514aa56ac02580de82ff0ef45bc8123093e0ef45bc834702460c3c3fb817f03d5119e3b4898683d7549c23390f3054a4312091c34700f6007c00e8071022601a46f9896903d61684409812308a72a5c281865b1529048e97988150f5225a43b2812280d311d40898071068e007c188896928b2196c034412397a6048c9e1444f8e52016a226c24301aa0462130d3f301aa377a0f5d2f3102a1ea454993bd182506ce35f8e0883330fac13d87291019048e0b881e11625031e54b8a5f151901ee00f807b16d2128400f807b0246031c088831116ce00740cc8b7518021d7c8a083d707962d845b185e5088e05ec57a881704622dc4229881910c223d20ccc0c71285048e00f807b14e206640918b748333031c038801f062201ec5b383e30ae61d7c4f588ef156220445b78b630fca2f045e34123803e0c4403d8b6714e2031c3b68bdf02460f541e48b6112be2d8a091c0711562351c5b140c7803e01ec063808f16d1031e03880c700f6007c1888b67077a29c411b844d10221f945e0880916ea100c2b9875f0332111c477816d04122dbc3738e4b13ae0c7c5b284110e2a129a063c07b003e2da403d801f06222d9c1de8a71046e113440887e5178220543d4811700e2007418780850116048c06383eb0a2d048e5388b6f1e1a4ef2063ca71077a2d9c1fd8b63156207ac786407b8246091c063844f04c2007c18885d700f62e944cc81b280f70984063812303160c3c0828f57228644ec156803521ba1fdc89e805500f61e2c41488f68247031c130830f0cfe04142f98122818f1c44047844f003e0c4499d811304c2007c06347118226098400f8311089e2df4063cfc1061e04148a1913b09b600ec30191cb10521e4c063945d014243fc327913e889f1c44227812304c2175c3f78bda82470984188801f0cfe0414602812315260f7c5ea471184c20c3c33f8105089e17ce52981228baf175c2f990a5055e3d922f9c2b1056a3c6a2ebd143211a0acc7ab41238246175c7b282a921d9175e15a82ab1e61048e8a1913b1eae180c091444f84c21db418792bb05e64cbc36c871085e70bcc846906105564292179c98f05620a8c876426193ce1f7c1de8311061e007c130827d0fee37cc2f9426184c2062c179954313be4a021ccc01f166109863ef8311080a0d1420189e705e60ef400f8bd52a864bc44ce837307020d1c60989ed180a2a4c36881710ebe113c1308399102a296431682ad100243bc80490d90d1a175a4f5c75f089d279e17984a093bf550c978837307022ab44f38a59055a27ac877417f861e1fdc1888403080a26740bf89df0306545424a85df243d277e188840506e60c3c3fb8403133a4f7424a800f251505fe1888403061e1fdc00e866f270a241ca8a817f0096540c01549078622100c2238405003a277c6f08747120d145e22385168be730646028bd918221d7c7359233089d0bce1798df3003e17cc489c65b290d17ce24b82f380c60c3c3fb81170fbe007c00e831105e610141fe920d011e0224223958d0a2e1c32179d2bb0be60c3c3fb8111022e1f7c00f801d0622244cac68b310e1a0fa40d791c705e63aa424480b30fd604d409b838f24c21a4cac345f3a5760c443ef808f0806111c045834500c60c3c3fb81110226045c00f801d0cfe563496b83470bb21b9c0c3837713ea01649bb95770166418485288850c3617ca3efc7df07e20fdc6148a5b06220c3c00f84a12a861fdc6174a5b848e09cc9788a5a98531f7c1f883f7241a0c3c047801f0622)))) (q (q (ReplayFast.packedGroup 6 0x143c4da4ac786ce3ada539d4090fed24064808aee93f31ed44fc87b517020f445394ac58a0630922eac02b026304c42ea455f8abe125a560ca0101c12ae636e8708956f342453e43bf94ea0efc53c49f987ca27e2559cb8707ba29ea558cb69183218bc60b4aafa06242541aa9126955b0f645c84aa197c62a2c1ef8b60953753cc34c89ef826a04c44f7833c952f1ed45c3862f18c52a4632384c6951f0f0455c4a898ff20f0c5cc43d387b20f4c5484a6d87b20f4c1e08ab2943b2dd49268a708e171d9c3854a058f6a28741f28a050a2a2aba533cac90a122b323a8c76b0ea1192ea5d83228c8f191c32549278c8e19dc4934a1d943a14545c54a5f95a2333462d8b3f0ec23b02528d5892b21292e5258a510a1633a252dd25114e129665f691ca94a732d4076876517a527f67688def0cee104a4c9c9fd1326294c1f194b894a7511c5d7427b84f6254a527c2c50f2a0502526c74f0826495250cc12d16a9145e28b825b1c950b8627d84f92766084c11082e08c931934324892093f30f3c55249ed9412145457149eb888e1b7423849e798da145451846c38e0e1b0a4efc76712861c224e9d315149927166098a930ae230624dac50319f526ce3b3873292c3111c4b049af9fde07748294971852211824a8c447110e250caa8491392262a144b88bac92272a844a8443f8c9a10fc16f45759226308c54a857517e926762d685328a9f153c5ca499b8b86424a0a0c7670281263e8b3903d225645f4450917892031424480498396a6142c50c4979907e13fa4bacbb1199e18bc6664973969e14245a4497187c62f3a4a5c9b52add25165a7862f16a1250e306872d08e2197a48ac0b509f9244e6108b6b0c5e308a483c90706ce0d3c8144907a25a0d5482048ef91de241c85684d71f25241e26984d51f3523be7cb90a909be42e2361c70508e21b0a0ccc76d1aa60662468c21103f500a632e80288513007414448cf97c210c44b94587844625c2133c5f104cd0c863b58586830306049b4406b80d60c82463c6570ca200742fa414784fa051a3ecc3cf0fb11636321858c918b1b9c8ba455b847e156a3e7c2ad0f9d204e00e88128f6752ac3d9488b89fa1fda406d14d099a455a3efcedd22a11f6e1b3836920651e0600892468ebf2df4ab44737815a02c40d5451b8022146a2a7cc830a9d1c564c1825707651c4626e84d91f9d0cd653683348dbf17a400c922a8c670f841ef8aea8c533b6484745f3a956222a2f2c3d515b5123e4fd848f09ba3f0a2eac13500b1153e56383c7156d12fe00e87dc891f27ec8a744539a4640f485083552255008e8bd90a11ec2008c8b8443f882e0e3a212c2430b5e0802205d3ed15890f2e620827f19190e6629f81330a9d0d1e25f8546866b299c8c28974862326bc568430f8db64f92169c6570ed21cdc0708e40852f251402d4261915e05320f1ce83048e1754319922a83c30a6c4cd829882b719c4ab9414f8e1a1e043a38944828322bc22789788247175491540bb81960344015407b803a1b0a025c1851171007e091801f0622012c5b3807b061e050457a842908662d945b0865101750506025801f029e2db42818c028247012c00f807b06222d9c0918b63003a050457a842908662d945b084450e420a44135815b16ea0f2c3b486cb0e66195c32885a1128a2f0c4b4415b87ee1fc20a0c04b003e01ec1888b670246053c5b6815b16c210945b2927b0a062daa091c04b003e2d8c538816f06222d9c1e4823700f60074979881910221f943b4812315ea10a45b284450e4210cc5b082910d9609ac39986510b42195c4a28f0d12d1048e00f830f00962d7c03d814f16da4d9470382bf081652fa06fc23108a9031e0f68dde8097007c025831103c2301205dc3332969012e5bc804b048e007c00e830f0ed2031c0f0814102fe048c48992f312d203dc6f9866f102a1fdc32b86511002037c31f89290175037e32b8275061e37cc3fb807b0622007c1fe8f2f01be044c14b81e30671048e0f0812282831b2c0258161048e05041f491d325760e420a0c7690ca2196c00f831116f2031c0f086cb009605841238ba5122625a407b8ea90b421ccc3a6871f187a26cc7438390818f2de40258247003e0074188830f03c21c340be870304c2031c60d93f507fa05440af84470bb21b9c69489150fba471c3908334818f012c0f08b79003e1c341308247003a0c3c0418089018e35f43fb8516818f2de402581e1003e1c34130817f018e0c3c06f814084c31c0c0be8247003a0c3c14881610d96233c9fa81b72806044c08880831d0e0b4c39b838f282e150c3718ac10c5251044fc842083c3012c04784a0818f012c00f80c70e1a05f40ae85b9242a044c101417f87a60f843da415b803a056a063c0c70095056e12385e502b6231c0da414197b22fcc60892f304fe2b7a063c08f00d30074462404b803e031c1888c05018e007c034804b1226037e3b4807b003a0c443378ac10e6e195c36f894b192d012e063801f009637cc4894069818e048a025c04b003e0c4406f8b7d018e0e648ad830f0fee01a43ed40df809600743b688b117de1c2c9c38bd0818f012c188830f003e2de40638c0d15222f5c2b9823902fe2c2c0f08ca90282216cabd80df0fca39ac60441e18b5207820a0c311003e302c5488239181a15cc1878bd71952) (q (ReplayFast.packedGroup 6 0x4e437dc16709424f045a38563086a10bc29b840b06423292278c5d714561bec1598f8f05ce41c20cbc131068506560cb81950ff213c2157d0cd055e3dda29ac5470b6a361429a492d89e2183479786bb0bae00a41718d8524cd222e365813890a74c2c2b445358a6a499a3fcc2b11e1d1e5e44592c88e4b156c362c4a12a7d156e3f781388a6b0b9c429416982d225ea279c92d1f9911f62da854680ff043c03f43d98b4a2f3209cc4a102710f4e1e98a87078a29d21e9c3dd15110efe55683be878f190c14243c194da0f0455383c715490f061ef83cd188d0d461719140850b20fc20942658caa03720d1d38b1e5d04e609c835102722da409c8be5034604e44da83d30d7e0f043b790b6834704e41878c1e827304e45c381e9050a07a409c953f034609b413a8a8e827307a409c8787050a26d209cc1e90272296c4da413983d2097c0d1813915b60a14940878c827307a409c825f27824a042798f2f0a6e158a0d1c3d9170e07a41ec81392a7e16841428bbb14f61d7411c855b19522ed442f826503450f660f48285270e07a409c89b5278214d42b18f2e8347068c5c943c3803e28ba09cc9cb02720d4659883d9136a2da209cc9cb02720a161e187f915b60f6c55441398d8a4e1c4e5899b050a1a9c8ac89b5212209b45dd8939170e29ec3ae82390272156c5da87250d3219ac1a88563040a2c7c90543518ed224e45e3847d0eb2161c390801b06a11c969008725253e2e4a2adca7b04722eec3ae8b870d4e156c71e8ba31e7232f209ccb8717761a9c4fe8bb5170e2eec353879717262f1c6be8c5902724804ac78bb7290216949b88afc8f2f2ee453d82390eba24e43cb929e93fb2ee453d82390eba24e471e8797aa7a145465e8797143d266e9e0953f0f0e097c79785630a7213c456d83db1335158e8f991b10ac61594312930a8627110c189499193220abc1588f7293971afc36249c186fa0a643fb829b030a53924dac26d04ea2e7a1ecca1d0ff22a7c1ed8a8a87872acc5dd43c187860f641e08a8c878729c41e18b628dfb03d4a4646c5936a27f44e586fd138227f436289cb22522a3c57793c12a7e097c846843708562814186837d040a14f2502c3171e5e1e3417f8ca526e22d1a4fec9cb138226d45028b31160a27f2502c993160e1e1c3da8a05061a236c9ae82e905c650d41588b86960f2c14a9f8a5b8ff20f6c56d49c1936a007c4e58a5b14be2a3c598955b13812c16a1690a106be431a1b6c36d2119272e4e589b295df2a3ca9f840b04be10c48464aed8ee22152550cf3906392a3e848914106d2457252fc787152e456a4e0c9c12a7d296eaad899293fb2a2c3fc8b6093af04c41a043d395420f4c52d49c18bae10c420549b5a41e470a480cef91ec20b9c7a348bd8ff20f6c54746fd8f0e2e7c5c346fb9e323d5c1748ef28d8b397478c8f571eba0da45f246b3907e13e22ccc5151449107620e841f05aa1bea2c4d2bb00790c562119414807b00f4189c449028b1664189403d807a02643599259003e044418a814508061b1437381871afa159c0318589117a13f4acd941a8d8b05142028403007a026400f83150222496435983bd0d960a444eb89c106124ecc0389347066650541c7896d1201066693a84fc828b051436e814c828b00f492c83fb0d8a02641488b350222045c00f8315028a0e3c359821724ca0c24022802b00c64ecc10c92cf0dfa0d1408983bd00e24d1c3bc8d7514be1bdc4da819915da3cca4dac9b52a55275e14894b713fa3a44a0a92da8b131624a5b8099003e0c5408892591cc253ac2f489d7241116264e18588828b1d9c96383ff028a016c18486db082a1fca574ccb30c5e32c2573cad302863a32539d2c70e6526e683989b920c1294e36d82910ece2ba2348d0bd0d224212526c5e9252e21724f5cf9b0b863e62480c13d120232d43ae876319ed218e153917e807b00f424b4599803e0c5222ec37504cd00f62cc801d007a007c22e83fb10c61c1c30689eb149e0c52431c59908ba0fec36e89dc88bb1664362859907d600f4a3391b10222007c00e83150612191452780630222045c8d89467003e0c5418486450cba141c00f89df0ece1ccc36d8a4d24aa2b5422e8cec8c2f3fe430b476d89b62b9a0cccd050bfd00f6031803d0f02166418e83130eda1a140cc83fb0d8a1634704886309fa12524d2c907214924064808cb517a603b24a8c72d0e5225822edc67b29e916662ed831d022604442cc8951062a0c74202840305de00944b6829112e25054ac5830892a316642ed8315063a022c08b8111022610142018063074a26941cf8950934b0bbc01280e5005611dc273853714e52546aa8950b005124566a884fc91a3270ca7a45998bb60c541778025063a022c08b8111080a100c03182910b320c246c285df0d9223441c78e4b01ca530c48a802a91a30e8409889a500b1166620185db062a0c740888117080a0a443aa82ef004a022c03183bd110e0e944a884611286016409e80e50a7a07440158533016611fc18e811300e20cd40768a530ae6166225ac481096a17d23fac21911a1176e20286cb003e018c01e8ea708061fd42ed83a9030e2b7e1a384a68bb7007c2a185471d4e37844ce85db118d2b5e2dc854694bf0c4452f4acd89f656443398ad494bf32b400f952b14be0a44ac849b595a6) (ReplayFast.packedGroup 6 0x6e4246870f26be498c9218f2f03c60c74165876704f5078e00e87f0834701d40dc8999091a05142078307003a0c4c03a81a302f60a5494184670639068e29a840f034601d40dc81e30e1a158c0b08be50a72081489441e383c6068c2468145081e0bfc40384f083c701d492d81b9062612340a2840f02ba0074024855b003e078c48680cd28e5156e246938101b905fe0bf8cb307b63152246c1a3062601d492d824924321ec420791b112c60c2c1bed3b327fd068e207831300ea496c0d181e30c4e127a0d1c1a3028a103c1838313063a1a1c1be43d187a23bca207c0750372266479742d785ae0c221e8cfcb05663e3a0d1c0750372266403a9219034504e6790882d1e2901d609c87ef07a2123403a840f0ebe12842ad440f881e556c03a848d16e6145450d440f87a2123403a84a1081e156e558915a891b04e43f783d1003e01d42508e5d1eb22da4207ca9307ca30621e8c1390fde01d42508b30879b4b2449e885c80eb156c03a412d92520ee203ac13900ea0abc1e6812d15e62404945804d171e0f4415a840f094229ea207cb8f0dbe24021e8cff122f60b9c88f424d978e12346a48623077106469d48af280eb064409c812d00ea0f3436283d1049a0a44aad888a849b103c322830b05b612842ee824c832301d418b82ef063a04e409683cd0d8a0f441a285ff2516183c016804d1e724a3c10981910b3f3614a5283088323132c39287a703223c2c7b081dd09422bf20c8c19100a605cc2cf87d3208e1e24a324191a56640340c88a608f4f3dcc8bd9055032235da392cef91fe23f842988faa8dbf24c442c819105ce406a2ffc6df15e60f442ff84cb1b0a3ce430687251f323eac7f98b330de65522392c0c30182283236fc6df22f517fe2ff86df1d960ba479190ab0b3e41a236fd0c505d23fc2362cf5922b63f1c870914d0b3e0bbc18b955b0289167e0b989490fa6030475d43cd8272167c09692a30a6a01d436f83cd09421b1236fc2af254642441a891048b3f04e41a2812d00ea4a8c2cf83cd025a01d425092a30a6a1b1650f85151771167e29a8f592122456c87080530c0a1f043e191c11a220bbc18b810520c5103e250894a87a3517c36f87251e6d0f36250955b1295094633d858c827f2ec4062c511143d01d62ad801f025a04e41e683d10b3e0abc343860f251612840078013005a013403a894b061a270491582990bd2051c06287a70e2903161bd834680eb12847ac915b1f8e453481791050d8a180c26d8fa904a2027c0858829140e1e4c03a80c5027e103a2cfc3d1079a04b4945802d009a167a36fc2ab05523dca2cfc01f09421b7c33f859f1ee63da477c8f370c360aac26d87be8b3f1b7c3928a7b0b3e287a392c2b5055243ca36fcf5921c2456c15686c4849b093453d43d1a5460f36096813907a20abc1e68af28d8b3d647e385d78216287a29ac991173d0df600e837c879b04e4096834509420f344a59091229a2e7c2e843d18a6a128409685d7028a0bbc1e845d78ee221540f5801f0cfe287c57e8511017a3fc47cc8fab139a3f822c6c101061114d61e6814505de128409683d18cfe252c7ac909121c2456c57c87ce879b007c3b8885526fd09365c983d1177506562d09292825b04e40968195062609342ad84a10d961a1c945800f002201342c6883329c2505c4a9424d8ab604b400f8535094254fc9e085d7178e1b14452877110aa0f341268a0a8d8b14d42ad84a12a7e175c9e08313032a04b4945804d0d8a266c17394f68d8b1a14343860f003a1914a0b82968baf25ec77682b505523eb229ad2a3032b156c096801d06260654a2593c11e5e1a14343837d893e189c4c391b0855f0bfc50281450bba0b6c36f82d8832b175c189855b025a007429a8563032a0df42ad8a0523621274a9f853909e20abc1e68ada832b04b42ad8535062600740ca837d86fa0a543388466832b175c2ad853523621274a9f86c5032a272a362ca0509e1175e096801f0bae158c34284a10a4e30f441984f90cb6226a2ebc55b0a6b3cbc362412d82721b2c096424d879e2ad2096c139025a09341c58535178e150c2a385ad265114d629a824d0272151c1c5812d075a0c4caad8317060e118229ac24d0a8e1c3c29a89130e1e16d41bcc50f166d0936096870f06f22f1c1264379825a1c3c09c85d706f224e237dc4a11065175e38787250bae04e429a86fb055f1bd437c82ae825b1c3c29a8725027222940968f2f143a0e2c2a185470b6a51044fe860f1b092876392812d1a1a3cba096c5350e1e229409c91b1025a0e2c24e93c10ac6510450289fda51e083c93c412d9a1a46c429a870f114a04e41c4812d093a4f042b1853713f9281617f8dca93fb4b1c46f43cd8ae60f3464649cb956a0f3c56d495580b605643744939a40209321dac9290769222e0a2831d01ea0c2229ac88b127214d4392813907221c3c1a292a309422b6c4da88db2062457c8a88fcb03ba181c4aa49b595b218bc56d49399a1a24e24cdd1071e7e0ab4867497b9f963bcc1568fa292731c94797855b0a6a04e449c84f10092059c7979575094220cc5698a57125b13e427e95728ff3091418e4535925a1fe409c92a30c1e24c43658534925b34343fcc7f902721c94189892d07211fe609c86cb0ff124e621182ff2ab60c5a3fcc1390e4a1fbc79785d70ae6))) (q (ReplayFast.packedGroup 6 0xd2a451c8b70401211621b88cf08562cb23bfc77f09cd1f6e0088c7c8c7718ec0b2c16502aa00aa3bfd275016a193c9f38e8b0056120c9d9459183fe071c0e685328ac3191496843018b220c046f8831c86030d8c18044d38efe228a21fc5ff076d0ffe174907505c6134c7d9435f8c8a52d49a8434daafa2caa180c9cf07fe16443aa838f06be50dc18e84a1092e1dac1f38781095a115c1818301087e4d1c1a68955082a158402c435f8b220e3c1ff831d07ce19e422194730eaa0c5c22b8859020204c4422835e869b0d3402d4595922a09421ffc59107220e2c307928b00260c746c294a528e60074221876b13fa4a3c1ff82130fb60c5a2c8c595063a106ca3585908b2b16442ca92ed094120b62e281892b2916463f88755250219e430b85430a8e24c450c85ad0b2214ca3edc84f0b3d0cf63229351291a068ca5a4135867e0cf409a92788253233c627812917c51bce05e8be68bbb030450845c58d5a1774aca45958b2a2b5c0248eb103f21eb40f99473063a34942218f390f46274418b459596b6057418e8f3908020914189831716b61d5400e85b9233a468c2fb859504020eec0e482950526059441e458d91ce0e1a1b6d067105a42ca1b2c6f30b890d7e77295950cf6163400c829e86bb0db41adc35b06ba0d947fe435d86be0d74801436d86da1f6c84b836b1ff52bde0468901810e00aa320c73f12010cc601d833086c7125c250806325550d86320842086b70d841ad8363208527a6098833a8ee71dcc4f494931ffd274e31789d286a70d4caa14227844e1d5c8e847a784261e9a577c4810cee13e231dc1c9016d159e31d8fdc844729b411194430acd1dce81e877321412b6e2b68c689593474427d867709252b0655b8678925b46c4496497b89fa1fdc4bd4ab781f620fc8e84ab591f613fa304cc33170e09fc6244093808a06bc04942fb8c120bec8588601215d2ace122898a955b03ec27f4aa7888a0cea357c02b01f61aba552c62326e92a3629e8a8d0a651e3e085878e89e307cc2784a9f86761a842104a8da9fe151a40ec4ff0ba62072544d16909aa45da53aca170a1e465a536c999052d296e22187510b5a17da525c951080528d6a95850f19a928ae1cf946092f713ec27c80ff2a9d19e633c8a4a92a72d1c2b68b4289bf0e841d18419065601621a9c97b09be0d4c4a9905d055a422250ed0a10de2429a006c61b0019234e1a791348cfb19f402d40fb81f6234a50bd1991999137626e84d91f25283627f80fb2b2927dea8a8247023227dc0da47ad8e821eb2064c0c92135282e9e081ea93f332b42198b3e8bef1cfc2fb49ef8a12285a4f3c489140525eeaa184df12f5159e480856683eb07d40f780588cfb051c33e49d38eb63b0c38049d1a47e03f24e5c6f12a910a768d8829d12c113468c384d11fc927063508cfe8833016420c89d693371a7c1dd460985f61824302919093331d2456044df869e0da47aa82b32271135e26b84df22c5264603b8bd2930f46b419f81770369165610192771dcd04de09b859492f73ca486682ad20dd254e79483531e2d252617d91ca927b1bc47ce4939a13a37ec83940c9a16a3e54064907691d715a4475874713a100f61fa83f7007924c62a182050c2d2436486893106a65682498d137069e431a486d17d22560d5c85049018e8e1d3c3a982968d5b190c35648e393de0cfa45ed3b32362094243fc3e907ce162242cc2512362475242ac1590be91fc63f889e690a7428c7fe81df1f21201ea3387590c2d1fc62878a348c6746c424b43d78c6632fc1f283d68f6307cc3d1464d8536051c390864c8e87177c2f485eb1dce2602326c27d020e0a6c14c8963028e006400d8742882f2f9c61183dd15290d363268417069a0ffa3d3c21b044e22aa3bfc87f19322cea0ddc1bb16d100fe01f80351e0d1536173945c815b02b42a6472581ae033c2fe46df865e31da318c63124d90bae16082ea8d8b385c0a2466b9f9a136c8a9463191c636a2037c18500dd179631894d10bca1ed2037c0ff00dd18c6a7e8cb28bff088431845dd815e01622dfc7c70e520564463455b9a122adc55583db15c914d63bf85be89e305540f68001005512762978d5a87a70f4c45e89f8881f1ae436385f487af18cc56443d387a627e21e0cd7d10a505fe0bf8ba3170e0f5c5dd43bf87820efc766424d8682185a0ddca1f017a2bf20dcd4eb0499068e098833e80eb07a40d1934d00e9068e0dd81a316ea103c5b3807503722bd40b091f716c210cc1eb908d285e44ea0eac17d052e274c3a781d5195506ee03a81b902c247dc0ae840f0346496c00e81bb05964a0c3d7817b093a14d49d7814505aa49e224ec0750372058420781bb250605ec262817d02ba068c92d91a509424a44a4d8c97228106ee00e8075037205848fb815102ba103c0dd81a3093a14d4894831d028a1a1432886570ed21d644c38929052a4cca24ec01d00ea06e40b0840f0e5a1ca430686b9093a131418e86510cd6258224ec40f063a1ae403a81b90e521cb40d181bb081e13c40b091f702ba231c32d815901ba1274a4d869c89e305848fb815102ba1c0c278853522520c743428341163e0cfa29ac7b515ee2e1421a88da89e31c0c29c92610dc61236463831c881f106c03a421584921ec20ddc215044606ea0f1c2930289068e0d1831300ea) (q (ReplayFast.packedGroup 6 0x383c00f826707e60fe418582992a7a07ac10f848d1261099e12393f5130e091c0da808f003a081400f826724be0b2ca9e954328e63a0a165d291192d081606680d30bf906ae3ae8680834b2da421b8afc82ef10c421b8b38811f117400e808f044203c407987af02224ada047c52f003a1174123817702fa06dc0b0808f088e14aa047c45d048e4a3c22e824702ee05f40db852f059600740d281770e0614bc044928b08ba091c0be81b702c2235c00e82cb0f5e023c00f8313028a1cdc23b88590e2505de29780892516023c22e82cb003a091c00f8177088e05ec31f839d135a06dc46780b302c206ac306851f13020ecc2bc85f123aa00a451a41ab848e05ec0db801d0c7e233c3a182cb0112111c4d680b10166023c1ce870f003e53bc0bf8c9710e61bda0bbc45d048e4a3c2978089251611740bb86cb204d05de2978089011e1174165801d048e007c0bb81ab034b183429d87af034a091c00f8313028a1cdc23b8a4d219506ae00e845d0596007c123852f0112023c0bb87af25160c4c0a281ab0ea6233c4f9871282ef4a2c0db821902ee205c2a18347040a107c38784c4902f05dc10c928b29e61afc94884c48a5714ac8f94743811e022400e824708b60c2c39f8743240d13162628817155e54144228ab0902f2a5c09491428347068ca5d82c48ea72b2405a88bc8bd7007c548452f80ea11764fb845d01124a2a22ec01d0a5e27dc047845d088602240d481af048e044402c88cf0bd51b1e4838fc5134917ae35c86c70e62007400f853f026604dc2738ab7146914be4fb845d07e6023c1fc801f07da06bc4988a97003a151c2a184430352091c088830b00b2500c4678137087613442da8be7171230d4625827f0ad5117600e89f7035206bc22e83f107d214bc1f4844713ee06a40d78111102e1cc422382470a7e14ac1cc452f888e0074047801f0a860bec29589230c2e2a5c10f905522f63fc489a90c5023a29aa22ec52f13ee1b2c00e8089035206bc123838f0a86117450c83430bd6510c3ee88cf238d14be4fb83fd003a06a40d7814d0d7e1d3c3a986db0a5e150a4fbc01d13ed2a7e2d28c14953b3a44184825129bd1dee303877a952306f451a49878d960e3c595854684cf06d40bd8267130d12363aa848c908b21140944a8b9d1a10dc37b4579a56215e438a4a6d862601621b4d19506d2431251dc31312dd28b665781e51d19280608c80f5028927be8bd8f61055a43a24cbca9f130d25f6443859e927b2a742878ac48fd703dc56645eba886248a297c52f0112020c1238111028a04cc02c87eb0a6602c42f5829f01f914ae0478089048e14ac3ee87eb238e2b5c0e9920b118a13f44cb492384b64ca4297c2470a5e24dc3f548cf83a6309a3d8cbb70b4a2bf23acd4ed16791c1e0e491a112462a42336cadb0f69176e51d85db14590b1e2f4829527ba0b7c16345db84fe28922ecc03b1dd115763368a0083ef03740fb87a288d7180c235448da8e61ba44a143cd927a3e7a162caa70eb1075606e80490f61021e043801d03aa183438387050e520b1424b8313044711c442a41d5810e07541fc82c513ba1b6424641d583aa2e0c04384a11d4e162458294670ede150c4be8e0914b614ca0eac08707ea162425040878bb21cc430687290e5a088c250801d063a0c4c18b83cd035e021c1f684970aba17c419181d50bb515763ca805b0aba25521e6c223062e0c4c2ec860d0e521cb400e88cf08020e1424b83cd0be20c8c37086990d2e0a7433d8af8879b0e1430687952b0e17d448d805b09fa1b9c1e648cf8d96176611184a1142206bc4f7854684471a1411183130d0e16fc24b42238d0a088c32b86510ed2007458285d907fa505c4b045d9894200743b486510cae088c5458497160a11d42ec831314da0fb458f45d9862601c4940865b0cae194400e85890f023a9c200830d24224ea449485d908c2233a545c3130942195c0308887094e31c424b482386260a5a111c4a110fe18cc95d8b050cae19443b4801d071e208c342822290472c14250887f092e018c3b48ebf06262c7a1a6c34d0ad5176630b85d90f6a16c45798a8b17d2208c5b04103814a040a596d07521312cae2a185ad08ba286429943858dca0e1258fc97d282e2552241c00f0036120a0cfc81f0a92067a585c4710cf928ce51987b48e874cbc3a194028c77467431d4b078df22682582d46b06c52be68f99490946715b451947378e6e1eba431cf0720820acc7fe476da1d6218c8514331a396136c19844d18eda134209dc309027603f2222c9f311ae44a4222822a815f02bc4bc478fa0823ff480a8f071f0218143c74467888e119a34dc69b123927ce9d7835c86cb0aac1b249e7803e197a212c1cd08491d4606793b08b5f19dc4f3449d8b5e127216bc4430ea103e607c82d6899302cc264491b84b2246a0a7c14f1661259635389f2907b095c41e47c984422592376c2430dd918e600e87c888bf117c31c4ad7848e2efa435c25710d512b6a1b84ac909f096c427425386b2094a458c01d116113de3a984f6942327bc1b1854693df16d418049d186424d424c1c67b09061aba482c6f90dea3fd417490cc91af0d748f491288907120c55642eb885e0baa2c6c76b11ad0e1e2c68905070d24564c1851513de260a473d5591e351dd63ba91ca919f110c3d683210ed6) (ReplayFast.packedGroup 6 0x67c034944b0b56013400e81570fba0c2c12584430942044c3f9841f01622bca006c07f02ce00320cfc01f257d06760a88494801b01fc1fa801f001a049e3b09454801b01fc093804d003a055c00681b304321f7412584432a5225ba006c5a100fe0f9c1fa837f05fa01340ab800d06ea04f41de819d0a1e16d45e2419d8496110c00e87dd00b205b42d08069033a4a440cf419d8ae608e4472819c85fb01a400f8a85179e2e5c2b9823906e232a20cfca6114ee10bc5384127801a01fc1bf838306ea0fd41a28069022614dc17e819f024e1a448558f9909b62592093c069033e54fca2584970a9211fc2b189190de20f3401d8d9b2112049c85f419fa18e42c47cf90c12116512c0cf894885fb01a42e882fd1fce463c174952c85fb01a417e944b23123f8401c8d3885fb1524446918922623f84a0e8db705f92236034801f2a7e125c23f85630de23f9417492be8ac7007c5e781ef8a122f22006c07f06fe0e0c1fa8345129a07bc29b8563001a1744873916522da45ac345888c801b427c8539061214a1a2c50e800c83df01fc1a2837f03dd2536034944b03df42842e8916680ff0134125844300d2254c03f83ef129a07e4087847880ff110c0f781f900fd07be1258069061600744a9804d088607bc23c87db01ee044420f84a1133d07be026824b088601a40aa81ef0fba1fcc0d9495380d214dc8f984010ede1b6c29d8708929b01a4200944b129a16e43ed494da5e20c2c00e804d0496110c034869f0322107c5b480f7037a0214290441f803e4bc40c892be8367092c00e8658809b0044024804d061625340c8841f002a1164034953f0366267a4a6c41f002a2da22d5c01f1e65054622186230c3e51cc2308150883f01142504015808a0124185804d0022107c3fb8977002a0114185841f0fee013403481eb0942307a00ac0150022003c03485ab0db61b9c4a645ab808a1284022830b083e1fdc02680690b562cc40f545ab88b216ac75285390e11032640f882910561e4c90280c88b5701240229514883f01240229515008a012412581bd12a60114024830b009a0054008800f00d2107c4a683e71afa234c2d58977a7520c6a2d5c04906160134008800f00d216ac6af899515e5234e034801f156227140f5917b218a16ac4698be4883f254c022804906160134008800f00d20fbc967829903d6550c20f8c1e92a7011424c494d82d21002491c3ef0b11242e22184471149241e38f8b2691d72f1c1a14831a29a448c86f91471062452a473c03b1d724d6a46bc46109cd21464289336919f09a46b18dc32a6a386a2dbc069068a0d7489485830b6e4fca456c069003e2b4c65783c919112116024806901aa05aa40bc09900e9171627c84ff044217123d7c03923351de601992fc8ea7292405e8b4686b30d64729474385fe0abc9014737a5020dcc9458011268e1cdc00f80872b3e0bfc32d859511351cde945801125020e04307873725024a2c008934706e6183c948821b0432083c3908d8507024aec034830b2a520bfc2fb89b313b6100a39bd3471b0a0c742da83208e4f305c28a8a288e47004c00d80948e0729cc1c7409380c6024a33ec4890ad116be2d782d28ceb0e9c14d463f9dd6239c1748976899354645a341ab874a0e9c02c84c9035501fe034807e8a5f1d7429745fd99b633420b2c01d02c9165e02d83a7054115e68d192770875124e2498c0e83bf077c7c289ae83bf40f47eb81df22f114be3b08c2c8a57007448589dc878f0f1c32f450180d2007c2878ad8898b01a400f8ae6859727a447181cb0e460b2c21044bf81524e0a249c50f182d123606a81fb8486377c0fd447780d2007c9e8857315a5117622e958521e2418c7b4445da15641a496c8f2281130e84044805883eb12fc0fa44338eaa51cc456441fa7520b3a0d2c1a5170d0f660ac849286570f64580417f816605fc195439d93f2316a1b0cafd168e18bc5a24199833222f2165cc750a0217c447142898e521cb44aa426789c6531c8e8424784ae01b40154205803a0d820f2ccbf0a1233120d5c6470cf9068e18589d082ff165c2634179912e2ac20a8c2d7164d023e183894c811302c420a8dbb13ad020e34c813480df04c40d1406980d20224041806f02ba091c089828880d301a4037c08f022601ba075cb450a1e2cfa037c01d00de091c075815102be1f7431f817b011e111c19787af12de058413980b9243212840df8161027a05141498d4d02fe07940f585b5278903ae037824702f606d2037c08f022601d4250808f021e0074123801f02f205840d3815f02a24bc4189832f01d61ebc10283f90616116413381ab0e0646b420f806f15161c4a0d5c247003e06ac32682ca83571ed454b8c4918be2e1c619821f03550b2e0d281eb0e1a10dc4a94267803e08141fc8179003a069c123808f06260cbc3d7805102be28ec265810f02c203ac97881510316041413382cb068e1c0c8d6839d083f46c450288ea873b550c0378f32868f1c9c10f42cba13226ac78d42679ec226ac8b3420582f2069c123808f0626043c0af816101d606fc51d92f1077a05141fe82670cea0812133c779192d081604780b9027a05840f2801d003e550c8d88ab50e2632bc3b28a2c83cb2e8c5c38afd0eca07920bbc177161a10cc6024179811e4a8c12393f5036a05e4047801d040a))))) (q (q (q (ReplayFast.packedGroup 6 0x446c08885c121a6045c03088210eee010412b80691c520ac442083270e76509480c911d068a1bac022858f0a421cc43e483d2822b170486980811f66182c8e588290f9a446c4bd8111022e018412b80691c5220cc8d887970fee1aac04581870dce0c2c09984df0b1200ac88183b703a61cec1a2920a8103446c2ec8115021e3d14159860b0b82434c13c901912f602040c99118810301a400f8105150a02042828a7e84f317647a282b30c16170486981051c52039413c9221222d09e6024825700d201b412380bb019a25641a282788bb3170486980690b0117062e0911b054e44540898fb3221a136c17493fc8b833d1488d82a50066014c03481050c361814831807d068a1e0c3c591c110ee350431a83930dd60f1420091028b2321fc94b458789b6042c4de458380aa4d0a2bdc06119a508a630282b3045203a22bcc6dd0e15025604a8069012d00160028563a57601d229fc0110a6d001689c912f000a3d549518fbf2266180c94580110a6e43f4173809f0b8d14de39b93a883171ef43c04005a57600142bc9138800b14dc29f8563035e15ec0c58fbf211640ac897861703ba44cc56391ed000915ee28d908b0086036c89984cb0c2e38522bcd08b0ac606bc29f85370af2436c15391330c2e363a2bcc51b00c2360404a90fd008623722b1c53f0a6e026229fc0870a6f395489c853701164aec0888113022e422c7df912f0c0a0ba40638dd30f96209c8e59132818f01a42c48345018e185a29bd13900d2041489986032576044c2c4925921163efc18593a9225e010417484db239630ac87e44df822217021ecc29707b11196239846f0bb1117640e9228889f164429f4425880a5064201441f803e205a0b2c20103920592025c01d0096468a1e6c74f0eae250c3d6439788ae01621b8caf303f906de02281b686d30b94883433d8f1a1be437a90cc85fb0cf4044c08906bd0bee2218069009a11e2111c069080a2ae41fd420789be238a0fec20303be055a0f3c01f010d06065bc831c82af055c53180690301067e1f6845a82af055c586419d87ea22c20abc157033e2c640ce8b130302007c71c9560833b2bd41f2875d02ae060400f8b170c5e14240ce419f8d7e14ac5bc8b0f0a1e2c5a0cec465162211d4ac8415782ae2c5c337819f1621055e58681570a2a283a0abc74f1222007c58b81e70a122c4423f8157161e36440ce85f92425079eaaf8b130cc219bc33d8b17160611043b081570a2a2c3c507806901ee298c3d58b1915ea1b4431783e525f226dc2328899112611d442588692a3e4f642bd8b1483671d5c3a4874f094d067e00f850b141d067658680d301ee022c08c824b138506065078515162e055c32d8b0e82d7214442d416980e201d20abc50f0a222c5c00f8a0e825f01a400f8caf15a64f4474687130eba4d3a095c6432ac501fe02f807f00d201340b5812b0886092c23c80f7025e1f6c8ef8e8a82ab0e1c2e1819080ff139c026824b088601a403f80c780be11e203fc11100fe092c2f5407f80d20134409816b025e0c2c2c1807f0fb6110c125847901ee07f4088801f033a126a02fc04d003a092c02f80190b72228a02fc155018e4bc422c830b003a01341258443003e055c02f819102d22f940c093630a7a0d2c0cf83ef1562431489a834f22f5067e03486bf080106060aa801d03ea14ec34f8587121905a601580850cb1017e0ab801d009a0554015805f25e21164185800d088605a422780690e0a100454c93c1074e02144bb4169818e256a0abc01d009a055401580c70616110c3a7874929ba33fc0ab86b90d4a14f49c9818303e9055e02f81570e921d3c00e80c708b2110c034895b0d7e18349e08223092d055e3a4830b29ba33fc3a7801d009a055401587dd25e2092c221819102ae275c063895b00be4bc4185801d001a14ec0b481eb2ae64b2c1f788d282d31d3c034801f010a495c24984010dee249c273415782aa031c02f800d02d214ec8d1815682d34bc4185800d003e1a949c98a2b07de07acac6808517ca2ac41b44157a5e201a429e94810d6e100492b83bb2596234a063c05f08b20074026824b088604bc29c87dd0a6e10943d6805680bf059c06381130496017c4a9898a80bf031c185824b0886079c02f806303964b3c0ab40c7809a00740aa824b018e032c32c40c7809a00740aa87dd0496110c2fc80c700b1055e03488c5080101fe0c089030801003603f8157170e007c5dc800d009a092c221806902d20c2c9788b6916f614245d980f708f24d8c2bc8b9d070e10ac16085c3221d05a60ab807f021e007c125844301ca2114a9e4157803a01fc006804d0496110c034815701ee007c103800d021e013400e87dd025e03dc078821b072e1ca429e415788f2204c06584f10226127a03fc3f500d201fc0b4953f119a01341f383f502ae01fc034800d02d254fc22c801d0fba0e0c17d80692a7e0c2c125801f0232500c00e873313321974103416986fe0c2c1ba81690b56067c0d982fb822612820d9c35f15e505a603f804d02ce0dfc185838307ce0d140d9806902260bec23f849680ff013400e81570fba0fd40b3837f06160e0c1f383450496110c034944b00fe06cc08987f305f602140b480b30522104a17dcb6924b206420d9c24b003e04140de84a12aea435449682fb08b901fe1f383f506fe) (q (ReplayFast.packedGroup 6 0xeac1d8873d0bd2391469a40278c6607a407780850116045c147829502260c2c17792bb2a965014088825700d204140e7898b091e07140ca84d30caa197427389510bea009ca7c80b30b6e04a20e2c8730389073e12b85a10e621184373896d07620eb402c83892252074435685b116ee26a20e2cfc121fe0b4489d41958dfe49e20b5c4b512f103be07780f9877a556a077c27b032a03e40e283e501de007c0f240f9832a07141f280ef00d2022c0428111022e044c13d80f9039e552c00e801f1226242c27f8e3912f6563c3138cc102d622dc41e931d06f105ae034875f09460f9400f8913137608b43b0856f245e2cdc8d78759198605ac2e641c581de0654034808b010a044408b827b039e007c4898acf0c5e071453281450ebe10bc0e98557159615b48bd41d381de0c9a0e2c069022e09ec4c980f9003a021404588b7114a04444858059055e1a7c00f8913038a01a413d801f122608c40ca40ef832a01a404580850222045c089827b01f200744c988a512160f841ef80ef14de22dc02c869f055e02dc034827b114a007404581170222242c042819507c20f7c0778a6f116e016434f801f122602d40e982318a120f5a0e9c06904f6229400e808b022e04444858085032a0f841ef80ef14de22dc02c869f003e244c0e2c75106f103be0ca83e100d209ec1ef808b010a044408b83bd1216229400f89131326007407c81cf0ec610f458488191022203c077802b0d3e1ecc47c86cd0dca2bc4997871910d2198c57581d309f903be00f806904f6244c04580850222045c08980f9039e2c2440c880f102210a411881c1032a0f841ef890b003a1d8c203843d038a2bc449b816d041a09e417f958f016a0b8455180ef07ad09e60e883e1097202dc25e8278838b202421e88a50e32485c99c831f057e07142ff81d3894622d20e2c8a512160ef402c83b701661b344bd88690cc60f5a0cac06901160214088811704f6073c00e8993003e244c452890b077a071453c819515021b9c90081870f660c7c02c8937037e22dc5418a610e3210a4584880b0821065600f806904f6244c0e28a8714f2022c0428111022e044c07c81cf003a229448585490da2051417f82950ebe0654015869f107a23e45308a8316122064430944b11e9065653c842703a62984a2581951145074e0108a870eb629e4584881103a629fc27e84bd13062a0c2d38b3683a72a1c3ad843d0cc614144348b370e3212e454141c580d209ec3af827b03a601a404580850222045c08981cf003a264c0e2842f164a2bea0e2c23901f201a400f842304f6244c0e98baf0eb6022c0428111022e044c0e7843d003a2294154816d0d3e061c2ff8ba90da20b2459b84b9096e2eac5d381c50e32198c925886d109613bc2c242c984f601a400f850f12250aa6034827b03a62ebc04580850222045c00e890b00b2074445b8bab15f60aa459b80c30fa10aa6034827b03a600744c988a5077a3dac0a2801f122614245d393b309fa197425a41d380d2022c0428111022e09ec07c81cf087a007400f8913114a0ef41f1876303a606fc10c81d1116e2f34580871908522c2440a881110922024208831f24020edc5e586cd0dca05c4434932f0cc62f249d98475289615620e9c06904f6022c04280f90ebe01a445281170222242c02c818707560ec400e869f003e0f8c08981cf077a109c211843f03a601a4a25929283a7007c03489130226045c2d0898b0656142425e8bc8839f01a40e781d317422e6c1f18a7683a701a400e8993114a1bfca0c41cf80d200744c988a512160aa419981d30056039409981cf0d1d074e0348993114a074ca0c42a985520f7c1f28c9c85532b0c1f08aba81f301a413d8993003e0a4407c8259111503e6034827b13260a4400f888b028a01a413d89930522022c1de88a50592021401580f925760aa41da86c907110aa6034811304f6022c1de88a513260b24042802b016a0a4408b890b015a0ebc1a1806904f6044c39584e705510d0e05a80b1077a22945e389930592242c02d872f0b3a4ca43bf82a9866a2cda13dc3bd00d2045c0888085003e0074189876728223acc1df861d05221b5c13d82a9111604c429a8342864f01a400f8a6684f70ef43b3941104f622741df42a980d20c4c08b8111010a022c00f82910d82294c4458215005603941c5428fa51e051213cc069003e2cdc489850507ae2f2210ac1890159075636c86e50801054e3a3873f028e19d208ec73f07460b1208ac5b90ed609140b386cb0fc2543c0a992a30e0503a610a8316810308840ea87a300864cd203cca0d1dc9005603c8f45002a4aec83c407981d2005483c8d0d068a005483c901900f2440c1c08373223a43ec08e911923561e7c4128d2d222901e680c83450102434c029801520f2041415480790f0647043f68115223a0dec87d8395023a0a3a08ad0190102434c08280790f1621dc04090d306ca446a074c015250241e2040d10d01023ecc88a801520f205a4978901903ba219c88e888121f60dcc1cf8888810300549519078802b445488d8081002a3d147d9860b239620a43e680e905d2443200ac0811f66182c8e588290f9a136c2e090d304ae01a47148061022e044408a91030b12443418582e9158e0a649fe9019074a21fc00a8520822b045488b80811f66182c8e588290f9a) (ReplayFast.packedGroup 6 0x128c14690112576400c7c49059054e09a40ff8b68851b414413492bb200601844bd809510660044021904d1b023e24275901f05ca3042143d2bb2006412c26593fd2576400c27181ff1f1109ee275851d1bf6404480f851b1b0109a6134904a84f30c341f6940284d34aec801826904df21d4413941e84d34aec8019059004e021c81982b10e1e415c37c85990b9d08760219566833740440cd904a840f349456041ff85d2410a0f2c2e32085066e156861b00a601f42c3828d1f120bbc0cd93fd20864eac171901e8337014c156861b00fa0a3417785871f1218149d5901f20860b8c192819b0f8a144c970407d80a60acc30280330fa647043c4882710de01f423785131861074600e85ae838f48044278bc68007473c415805509d6000c23d40679d2209440338a9c832b01140e2955b03290716013809500c618443a088bf1385065629d91a3008a009c8f1824324ee147c1d98201039a087492c8b271d160cd42a78195004e0d8a0cad1a32486011404a809923c6018c13781cb0a3e14e42b288310d7e4f048a08fc721220714892416b9cba2f946f88c048273090400e88ff27722bdc92f40a7848200740ff820324be029c0e38043120103be686854681db1a2c22f40c79e2604e478f40b786260ca2059c01f078d022e03483a702a60c2c2014085804e127a02cc4a1004f01a400f8111022e009c2c484430616016406384970fee02140e889d90a8e150c077899c810b125c03480270b12110c22c8059018e505c0ac830b0fee007408b8111010a022c30686c30d721cc40b5891b080209a4476405980d2009c2c486cb0522296c185808510fe0fd405992bb003a11640898443022e0444045801f13b200ac0ca80b71c720dd41af8af301da16d402c40ed80d2007c0f280ec832b015c29e85b5086502de00e8543071e157c39c94408167009c05b80c7070601a42c483f510fe022c00e8085022e110c08880e50056044c038801f032a016413c83cd11be0cd452d918d105a11fc2e2405989ce1544059849716ba01620cac01f00d2009c2c480ef016e125c063887f07ea1164221872b0b6a0a444aa847f127903be2da8754818f01a41038026816f01a4013858908b2007c05b80c70eaa1c6c46540c7816e03bc03492bb004e00742c48443022e0444042808b032a031c43f8197071d031e05b80ef00d2044c0138589257611642218117022202140458269018e09ec5f3801f0a1e2faa13dc0b708f909a600e81310682074c37f935283a3009c034858908b20c2c08b80850116382428b8400816f1b2c00f8085004e01a42c484430616044c22c806b003a045c088808b0e521cc405b802b02661e14134816b164e24f20b5c60d003a044400f81d102d604aa134c6930d6a27d420041d1803a044c00f84e70eaa0a1205bc01f02261cc430680b70166139c32f8287127902de00f80690226009c2c484430e520444077830b08b2007405b812b096e192cac38159092d03be03480270b120c2c2218117022207441af869901dd07460348117004e1624221830b275202b40888085011609ec1d0826903a109ee034858906160d7a13cc069003e15d2134c55f0a8508c654d8452842b01a4103c5890226045c088805f80be0bea0f2c57329c5074e115820683a300744d182150dfe14d497240ef86be0ddc17e406ba65e1ca40a34027a57601ac0778113004e1f7c0e7cfcb224e42548a89143038b0ba41a78e14820f00e4172945c804f041c95d806b004e03bc08981c51f760ce47c78fc300823f1c0e98fcd039e56141a78fc0839f1cc44fd41c5820e4aec03580ef0226071431484db091e00e4891914d0e62074c33541c5a57601ac0778085011604140e2908f0076180c2399091105220943c98879039e41c4511945c839f4aec089801f04b2073c3068d8506be1cc439484e7083a49d20e7d08f0c06420484b833d0d1a1aa20e2c10700d603bc0828039054e54c40e2912327fa0ba489041c5820e0a9c95d806b01de044c08b8111010a022c0e2914d2b0a0d3c1ab831303a245720e2c107054e01ac0778069039e09a488082590c8a074c8a9860d06be0714394872d28960c0c14b41d386ae272a0e7c107054e186c03492bb00d603bc08981170222021404581cf2b0a26841a2834f06aa1bac18981d1206623c42c785212626512c2af89e083a30d140348731131611e4a82410780d24aec035802701de044c08281071f46438c82f90d721c2437c09484db04b219140e790e50c1a43741af81c50e521cb41748303052e2a620e7c68d06ae1bc42764129a0be433c172809f21c6181409484db21bd07169af8140825329644ff81ce80d704a424b825b004e044c08b8111010a022c1898131005601ac37f80b705aa0a3a035c25b0222045c098802b0226007c0f28645015a0b6c27e830300d6118427394730eaa08c2094c1d32576125c12d802701de044c08b8111010a022c08281d1038a04c401580b3003e04a421081e5a51e0792118c8eb09290796098801f111623445e382910675074e12d802701de044c08b8111010a022c00f84cb1d3a2ddc0e881d30bc64a3c44581950522275a0e9c01f2445074612d944d016a17520e7d151211e54c488041c5871a233a094c73d0e92116c4454027a80a045c042801f004e108c17f82af1abe02b4502845b265e))) (q (ReplayFast.packedGroup 6 0x974307928125764a2c68680e112120f9c00782a1199e25d464389b10eb61f6479d8193201d01be03792a308861dac307865f08e2025c95d82751be250fc7b28ef512ea4ed43184097aab60c2c940815307ea0f9c4ba89b121d901be221947300de285c125955b0616044c5d89543024619d414d863712860f9c1cf861718b501be037957912ea225c04c943f0c7d01bea39955b061655e44ba806f07de0a6c2b5406f93620fbc4ba4015828a01bc265806b01ee13a40138069020a496404b9383005a01140648b2d0356180c239881f239e00548398f911272027c2708853146d005603580f700d2009c92c938300de032459681ab020a025c301804501f23e347fb81dd146e028400a84e102a903e62658b2d035601ac2748069004e025c016860308e6207c8e782e71bf63e5c27089ea819301ac06487f7069a009c2da84e7070e2acc25987b0819301ac07b802709fe13eca8f958909c20d341c38ab30f6101be265806b01ee13a4013800f00a200643c8806300c24e0c0a284b309c207141c3806f069a003410187b080df2cb403780f905ce426c06490a481f341dc83f80c990e2180c3ba406f9f3a3e540ca887080d7009c034801f146a132c037854901f2044c2c4925906164aec37b8f33275201ac03180610ad60d34596815101920b9c7ce8f95240a0656415881f08d5032626589b9214a3e442708603007603248e5415189963e3483f803b0c0606a4239406b80d203e42c4830b004e496400f8a3502264aec37b93a900de1524265809702a200b40358b2d032a4cbc0d484730c0606ae7ce907f05ce55e20d4c56b0996207c064882b09c248144d389b8834319740708296832b01ac03480f9004e025c022801f0226162492c830b146a4aec37b815108b20c4c088811700de1b8ca568e8d032a280c1488713098a06a20cad589280611840d584e680d701a407c8027012e01142c4830b24b2007c08992bb0dee4ea47998459069a097c03594032aa21c4a0a8c151092103e6037830f00de009c07c81b91af903e6013801f27a201a4569810500e2044c92c80f906164aeca01819483371e4c4148e02832b1bdc79983e506724ea4094812f0c5e322c13f8c3e825f0da484a40f9803e4f4451a84cb00d22b4c65788a50eba08dc22a88150f521f544008c8902de34040d0831f250a54fc31781cf04ba0af2051c477025d01be0378027014622b400f806915a632bc1f193d107aa257c38940a381f201be0138069003e2b4c0378caf046e17f403892f3102a1ea4051406f8226007c013806f0e260c2c0348195257649640cd87ef2781066e7e390910dee0b949d49104832b007c013806f0e260c2c03483f524b24f0437b92bb032101be00f8027146a01bc06a8195027a52b20cac069004e01bc92c8345241a007c51a830b01aa066c0ca85231ff63dfc16c901305ca1bda0cac069004e0354464819527822a3a0cdc345042a01bc00f8027295e28d2037c3450496110c0138069003e3a34262830b0226044490692590b1e066c037899f183e097c0d4c4371ff901be1a2920d02220c2c3b783450496110c034801f1192248c037845283374f0482a81911561028e2b7932c81270c4c96882ff1b0228140a280b1074a0e5a01ac75d0eca32ca019c67709f2188c2098aef044e13f40198093028a1164a0b805a806719dc8e882210426086c2098aef044e0a2c0db8098800f010c089956a8007000c00392a31f11001e82c800325763c44085828f209600d46dc88290f26001c81992812516476400885370065001e147904b00064aec788860302160ad42988ec52022001c3a1826f0b8d00ce2a6901e8007412c0d4800304d2028a001d00300ea3c441de90590066066c1598f890a4a407c0f28105094206a400182c883cb021c0f240338c0a066c157904d03fe00ca0d4c1a91e22007c114905905660ad415690032066404495192810e863e248ec8087203e042c1738a28845341640d48f1104523e2495190030336149480f827b093641640d48f112546400c0cd8685003a189c23391b084f74a8c80181e583ca2da2114d0590cfe08a4808861b0f76412a114c1a91e22042c1149003003e1d0c50d826fa03e0b9c8214229a0b206a4788867f0336042c4df82af209906a611481a9209908a61348229209619fc95d900320b2273415f90108453007c82581a9209a08a48c941a9a576400c82590590c0a19fc0d4826f290906a682c92bb200611d400f8db305620a9c819901100c2221c13480990e4606a42b48ade8453010c26d8f8880670acc02a80330ef2466c8ff8d3d045208d43e1875b1c7a50a2051d2bb2006416405184cb1c0620a43c9827b020a044c7c48107203e0a3482880b51b024044153828684f7028c95d900304f63e2482182e90e4d09ee95d90030996380c40f91cf1056010c271905104f6464c82640a394ea4aec80181131f12136c1544003a096138c82884cb2546400c70189bd103e40442928833203e4134051800285934a8c801905914ea044c78882b32a790abe31382ae857f01b431392bb04d2025480180431f120abe82c82bf00da0abc15882b3053e40cc7888591073e09a44f18be4857f0b94ac7901e855f18143d787cb104e472c825428784fa066c7888269050e0a3c154c1ff181d0a3e26d904a850f066c1438f10851b) (q (ReplayFast.packedGroup 6 0x2a05ac6b125aa23da050c37f200a05141f381e080df0e944b1405f81a601ac05a80a100be01bc0fd8059019a218c26280ae816b085c05a865d00de377c00e830b0496110c940886707ce0a444b185b50b1902d610b824b00de046407880f300b21164221892b0e56241a050c059003e1bdc044806f1bbe49e402f81fb00b2007c746842f016a328a02fd2f1001a0164037808908b20c2c00f8443019a079402f811101e602840a9954b08c1034e02c85aa819b0f9c037805900d60224185824b0886377c4b185ab003e0282037c21701aa043c125806f05f6116495181130616007c22180cd00b23a3438986f71e6610dcaa140cda546044c087801f0fee054c435849b1616086438987290266185a037c3e708b2085c27292a3021e092c221806f06ea0ddc098406f803e01bc02c8f3280df0f9c22c92a302260224185801f019a0e3c3948b1d00b201bc37b40cd842e1394087824b08860e0c07287ad019a0074069802b07ce0354272808908b20c2c12584430cba193495a8a5b03b200042c64217803e016451a413182621c0a0ffd40b0fcd017e125805e83cb01fc45f41df96621b6c60f41d7819607b434f879a8293111c373814883a3022425641cf8502245a0e5c6e129f504ce3a68132823b1d3c08e41c58dc619f20dcceb10113007c04441b7868a201a0d4c25d07fd068e1a28930832b11245274185809213c20bfc2570539055612188b882a3007432941338d421062091c3130dbd045e3b485be81f318344a840db803e022495a40c780c2262a058c5110a1e28bc00f8c62815f3174389850b078502b605682dc8147131c05784c080f7143c2818b5280df0e6caa182e31e3a043c051876b062600740378f2509b2025c32a865d01a603342718271016237dc03d832104ce3a3421780b58a12328203dc0690ed63cbc22b839b0e5202d4063815900f617d434986bb0d3203264cd8400818f1364063846d06d902d634b81330bea00ac2998159030a53a2058c71f1b12167439989250d2e086442a94e880df0e6c797954305c63c7408784572a5201bc26682710b5a30f2051d5430736028406a80cb092601bc1718f1d09b2133479282710b665652050cf2f2a86115c16781bd0ded024e7ed8fa51f9e3bd47c8807d02e50226050808901621c3c0139437014601a4aad9259166a4aec08b934724f6024c064899306ba297a058c08900d203e2049c027286e01a42c49259166a045c1c880c9268d0226051865d0112191437e80a3014201a412c829100ea14ac049872b0e5e258406d84028127028c05085f702a202c49f984a10c8a01a405080a30a5601d42fb8151034602c421282db0806022414880b5082603fc049953f2782048caa1829529d60f020a8c0a1014614ac03a808900d20542049c0a10bee01d4051852b011201a4049812302a34ea49a3830b062a100a091c0a1014614ac03a80690162068c2128c9681ff14fc94540938142028c03a84cb020a19148bd917d1ec2180404990e913de014c7629166811303fc185808900ea047e03483fa81ff191437e80a301420514125952913a10226a1b864525a203fcaad824b0616022207fc0a304b219744b68a55028a50dc034864504b20c0c17f812d077610143b3895d0e424d1c010834a81b70c2c12593ab0231028e06d8069014603e62c48645004e01a4185925c8147556c05080db0e1e3614307802700e203fc07c81cb082a075c0a284230712165405140ff804e01a492c934681f3028406d870f1b0a183ca1b802700d2096408b842324b22cd410b8391132609b4a9f878708162cc421882f281b701d432292d101b604641258ddf1b0a183c25094370142051418180f924ea104c51a40f980d210943b389df04461b6c07c40db9b0a183c05080692756504c185807501fe101406d842481ff3614307807528264eac185943701421d9c4ef82230db6036c07cd29106ea261a06dc4151391032612c88570712105410b40a181421834322825925a250dc394872d0192246c0ac897900d50326a1b87c70d320c0c1af40a18c1a01a432282590d7e01d405083030616292a050c64525a201d430686bf0e5a1ca43988d85286e01a412c93ab06be0b749a8864f0d3210541bb8011004249ec207811f067e05643598a57093e077c7464097812e01bc53a409780de226c3378771181e110c4ea86510cae025c0508b3f0c62036c947830d1db603242e284ff0e3e3a5407f859712c2327c4d8842f1f4903261868c3b1db601bc4ea8097014218c459f866f0ee2303c22180c90fee564c0e8821b0f4e49e438f8c9f05d6332a06dcc0f00de083c1248099287e3bd4217830d1db649e464f40c988861dc433785bf0ca2303c1868edb0fee30ec0e880c90e3e1c843958ccb193e16949c640c98e662b5445540a18cae19443378771088609146cf830d0b8a1fdc0e880a1094e258445587a7115e1c1c8e840a18e8e1cac8ce820102fe474204bc66f0886037448e950301b609146cf8049187a1714ac9896b0e5620ea037c24b003e110c607875528e6556c18580970142316c03793a901e20bf2037c06f086e10ac59f9371193d028600f8ccd061630ec332955b077a01a4568890907ce333c4ba8c8713620a6c369816f20da43b41719506812f007c1858c3b1762110caad876b28e601a45688ccd13aa) (ReplayFast.packedGroup 6 0xd2430690230d3200fc29293ab12364024177861328d20dba01fd039003a40546f58dfb0aee40ec275920b265240dc24384850dfe0812018d03f0b8640f2004c07100ea00247c092a31ffa40d4820803f201201f40b982ef27564054038886301e600c45b484cd058240e45ce8e95187900fe03880091f024a8c4319041206a180c292816901e6014c5d8803f09c63b144198055206d014e5b4901525463ff426c84cd207e40e473d8c3d0e623a545ce82c10ba22dec30b9239276500260389041003a014c7fe860f206a180c08591cb09b6207c41487ed0f16037c940902d068a0ad42988ec50b06402400490372362189c1c986fb0c8617d43448337065a408a029d0410566181412e80b900e240d4085858709b63b14804878f00aa563c81b403f9ffa3c1c159803f201214c481680f3006100fe783803f02163e0201fcf071ffa380c41487cd0f820acc08288210eee207c8e7860b007e149480a80ff0b9e1efca428613206e01b402984e3207237ec27484a10921014e1898525202a0d1400e80dd1a4a04242748dfb207230f402984f51d2a1a1c1a586172b0e1cc434a410980da1bac1a284912592021cad1902d07ba24bc5768ae281ff4054082867f00a640e42868dfa80a70d14ab584e3187a004c3aa812b1d2a0932018cf071b7220a43e6803f11220d1441087770f16207c8e791c10c06014c30d80311a8205cc4de839305de23a404b850d02163e0427193ab207237ec80a40f380b2021a078c4cd207103be013808681cb05dc5f28c55086a2c82056c313015900be4778387035200bc2f640df80064a0206dc33d26ba424201dc113020a27fc19c803b09b6036c05a88290f26022409482a720e2517417382f281b7044c19c8105011242544ff84db0076441c097819b28b902d670184730c064252059c76301bd02463fb8a508117000c9064031855a3b52016d2110226062a005c0270121001618e80690b11000e005800306e60e041bf928b25464aec07f800f0116021c01680b5016600c41738157171a0b9c04f8bfd081200147a98f510c020cc2059cf431e9a220479e402d87020dcc001800b25464aec07f928b005a0d1405981dd1dee3bc47778eff081216f4953835881673d9c7a7868d1ece03347af408b8626007c14881fb0266222c443808b12e23bea045c0b50116118405940b59ece3d7c4408f4e81673d0c7778f4d1e7a22847a4408b82ae0b9c018cef71de2220477f400b80160dfc9518b5a8017002c04380ff003e00c430782550eaa02cc02f928b001e0a441c083131116221c4b880ee805f135c544400b80624a8c30780ff00164a2c007802f294a01c418981331116221c4b880e4805f183c00580310cbe190c1b980ff256a4a8c0018381068a097418b831d09fa112c1fa83e707e600bc0b5400b81fe00c4951837307020d1400f92b50c62022c59780f3192e05ac1f9842f0015022e7e78fdd1f7a02d47ed40318cb6022c02c8030819b1dec6cd40318c1e022c148825506e64a8c07f92b5251600440078003006201c41c0837f0266222c0a28c97019a13f445e93b30c860b1c03385f518e214a40e540cd82660a444458887246201a41a294eb019a0e4c1f58a570c2a11844c740cd80d2100c078890f1d15022e1b992a301fe4ad4001838104ba021c18b831d07ea0f9c1f988bd1cba00be04383bd026210f4005842f038200bc5038a47143e292451c8a4303261b4c33189d2805f01c405e822f0ace3f3c7de82ed049e1f8c084818d0419002ea648a1280070dcc1c0837f068a000c04583f507ee162495180ff01b641047c390291e1e407406682e7209e18f4005881f209200bc3038c7281b7022c95183f507ee1624375838106fe000c1b9834501b63c14774868d1e1200ec90e40db81164a8c1c0837f00060dcc06d8f7d0d1a1bac00183452a763e0a098c087294e28f206dc38106fe000c300808b01fe4a8c1fa83f70b120fac37580cd01b64a2c007814505de21640788087063a397433f87cf0262054c26a929d08c9054e3098619053e12448054131a06a0b9c80b40f18626007c148888b053e221c46b9472819b033404540db86fe0e041b9808b00061bac1a290451cde4092066c60f04aa190c13040a1909a1e6c0fb408b939e4a8c95d837f011607ec04581db06fe4aec95180ff0702000c0508f071e1e3ba47848f030c02036a050c08b03b60dfc95180ff0702000c06680a11f0e412480e860701b7136c04f82e711cd02861bf92a3251603fc1b9800f0116076c0668b8d04060c4c0508f7d1ef6102451e8b9d194a01dc156862f157a3de465183e902b6221c23040a186fe4a8c07f83730116076c0668b8d0bae042c1568a49145228f431782e7084e291c050830d147d03367c09015206a410404f8603021628da045c37f06e64aec30792a301fe0e0404580db27020f9c1f9865b062e22f40668e5d256a03c47c0904103761d4c085862f148d03c6079842f122903367838f0f1dd2033478140db80060d1406d8133192e408c7839035016a4102045c31301e24ad4098801f052225c4045888b0267115c0de805e826318c47748f811efa3dec20480f3947a325c5ce83f3292903c6001834501ca18c47c18ee91efa3e1c05ac6030d1a02d2072c01f0522197c3218413066a54aa066c2e71561002e41b87ed0d1a)))) (q (q (ReplayFast.packedGroup 6 0x116a02bc729005e05e418b87290e5a00bc02d801d0ff5012e394872d005e016c0bc860d294a007406a80a30096021c02b40a38d320a1c18b404b8e521cb4017805b02f21834a5280d5003a012c13d93fe80971ca4396802f00b605e430694a501ae033c06a804b003a1afc18e8317048a116c18380c880af3ce43fd831880971ca4396802f00b605e400e87fb00a500be30680a3014e1cc4025820300ae00bc921812b1b0a17ec5798147181d029e02b87310096467410180a30d261d3c00e896d0052469499880a724ea2502053c7310096139a02bc7310096029c349874f003a1ca4121820100ae1954133959128ea139a02bc04b0e62090c1018069011214e48d1802f01461afc095828b00ae159424380630bd5015e0959243027a1cc43538af30bf6308c6108c1d152a1d6c11c8e3d0d96105a025c0a30d26007439886bf00ae07cc0f68049018e043c0d480d503ae012ca3986e8818f029c61e80a30d261d3c00e8729018e099c27c849727fd031e02b8049014e30f40518693003a18341034057814e30f43a7872d018e090c209805700be116a02bc0c70e9e01a430680a300ae3614394872d0d7e0484047c88b011e0512090c289018f028c02b860d0e6220ec396831d123a091422d897d062d015e398883b014e028c349874f003a1834396865512da00a406a80d70c82015c0639357032e297409d8316818f0354122938080af1fe402b40a78d261d3c00e8731190237b4ac386430c4614e410184e308b900be349801d0c1a1ca439886bf005e19541338641092e4f040538241089d029e0ae93c0805f028c349801d0c1a1cc435f8d85018e188cac380a70242080c921828b005e122c2438038805f2a6401793b68517080c00e863a828f021c55041218d96029c00e86930c46561c30680a31b0a1d3c39687310d7e09cc09086e7260e46c479c888a8243512c9db87970bce222c122845b005a3c9426789c6814f1cc4034815d040656ac053891d19a64852063c6cb014604ac30686bf014636143a7873102420c7444580690486101403a8289018d048635f80a30e5a4a04349860d28e63614398824508b6048437383ed15324edc017802d14ad0486374840102ba4fd4016820281471a4c3a7801d0c1a1ca439687310cb619444638929028e1b2c0518c8111aa238493a86c48147196c00e874f022e1a4c30686510146045cad3865b003e0482144c11300e90a1e17780250f290a061fd8295111509ee35d86c9107d09d635e81c084df24fc44d408f811e100a135c77d003e1bda07ec747003e349406e817704d6504c07e8309009220ea0e9c1d30c2d09a6321956b09c6279a133c60d0e5a19540ac85f4844f03040ab415581ee0554acb41ff83fe229a074c0e9028908961de8b370a9e1b7473941c9844a089a09cc8ff039204e2130c04303e21d2a12cc961058909560a18006849f0ce412782a305623eb2127cf9d05563e2a0d0c3130341075e18981d680df0c4c03741978626065a126c3132861062e189818a81030c4c040423786260f62117c31309bd012e189804a83a70c4c0e9422d86260b2a0fac31303e908ae1898288811f0c4c0474185862606120dbc313036d045e189811684530c4c3ff42278626275a0aac31302a9085e1898648840b0c4c32341fb862625c20fbc31312850796189839883c30c4c16941dd86261b0a0a0c3130281076e1898988829f0c4c0a741d9862626b20e5c3130ddd070e189896a83830c4c49041bb86261f1a0dcc3130d3506a6189879a80af0c4c02b4029862600a2000c3130001066e18984ae82b30c4c0ac417f862612a20bcc313094d05de189846082e70c4c21d416b86260d2a0adc313065d054e189832282630c4c6764129862608aa02dc31300b5042650a80ff8a162d22078c04523c6009c95640a18386103204ec313129d01f6638817e80ab47dc001845a80a701a418b4051852a051201fcae9174500e651a801f113500c6116940e801305ec00b40078062002478390350072001c0784039a06a00c426d8f8080630c4c82080091e0e4aec7fe8605007e3e0401c803100a6015481a80f308e64ff4ac2902d103e0b941ae834923824054306872920461a64396891b0052014202ac0091e0e014c95d8ffd20820ac4079902c80a700c40048f0725763ff401f8f81007241043028053054e402403080950022360481a901508e60b944148793020e041404c865b02f20c72029c053007e3e040048f0725763ff48208105011254c480a4053806200fc7c094ad03750146309900902b2268481b83c5096100c60188051205a03cc0048f07007e3e0495d8ffd20822ec404b8c0f054e0514172900905fe4052028d0352082002478392bb1ffa0ac4ac2873106b500fe18980091e0e4aec7fe90410086001c01f84e5014248440dc809d005a0144816402d862600b2028d039202a18f411082b100a240d481e8041106a2c1c27486130c3627942c0900880a340e481b84fb09d62ef201fc0091e0e001c81c81130086410495d8ffd0c0a40d40208473103e47048e7803f00a240546fd84eb232640da028c0091e0e044c95d8ffd2082504c05485252756158480482ef0c720a9c0288d10807f41040048f0725763ff43029035008211cc410877710521f3440f91cf2382001c02180f3205a0ac439d834506b6) (q (ReplayFast.packedGroup 6 0x44402f9383002a15aca9e8085079615cc0c840c180e20ef4060802716622a4c5f98c19047214bc55891e68183021c39340bfa14a41cc84d909d01c63c6a054c0bf044d015e342846680a31cc438780510c86016432a85f10bc20074142803880a30164034809d2ab61cc402885df0cba183c02b81fb0bc9015e03480a90bca0e2437383af00ea015c6f787eb007102a603488a480a301a404e955b003a014449488a480a3556c034809d0e6207ec028409d8b6a0274398870f0b7202a40608631253213cc5248ce30a26333a060c0a90b721cc43878061013a01a4aad85ad006a2cc4648840b0992169c2878cde81531cc4387809d00b20c0204ec09d0152194432b801d0e5605e432089290e621e8432d872f0182158c1c48aa5092d0306342801f00c203049408444818328cc33680c10295039e02a85dd02ad02762dc801f253202a400e86850f42196c00f873109e6046c24186510cae1cac0bc89290e5e16b403a809d25763e8c12785950bb602d62888bc48153194432b801d0e561e8432d872f00c200e400e866f104625849e085ad08360514053c59505fe22f204fcc870a1e322a042c0690a022b42030c1691eb2021403080a9013e007418e8317060a029c7e380430af61604319824902f6056c0ec40a7a29a029c0b48f592576424470188290f26207c41b80a9013e0c5c177808501d2441402082e5059a50cc70a842d228102168a680a70012456c0b48f5921c24aec84889cd08d24ff4286869d229a029c701881f239e05a47ac826d008609a404291571bf64412054c1691eb209b4054826d02d23d6405a8fc7008609a433f914d014e456c70189cd103e43848e7813501ce125c31392c913e218cc34381c681cf05a42bd8f58816b19fc8a680a722b605a47ac826d04ee42444e690e101d2441417280b50cb6303a05ad14d014e05a47ac826d04ee42448ad867f139a4384342801d0c6603f424b4009a29a029c0b48f5904da0024054c2772121029e04f81691eb2132c40684db043a3f1a004c09f02d23d6413681071f8e010c1349157014e4414004867f2aca097402080b5103e20dc1a8889e801305a47ac826d020e3f1c021826922ae097402080b5103e473c05391051bf613ac8aa806322b604d404f801d139a43842c0862725921aac3fb91b102fa039c0048264814f041c7e380858152504c0b48f59013e029c021826d04d2097402080b5103e473c09a88210eee00748ad80e90ac2438423189cd06de19fc375808527fd041e12e8041016a20a43e6879322b6180c0b48f590172041c88280e908d21a743d7409fa2b605a47ac826d020a09dc08990911f8e1814044910505ca027c8a684db14b104d68ab84e909fa37ec9d59104821f044c0cd410d9bbe166a028c0511325042e19d89c1067d04261a281d306b9040e3fb8f2481ff1ca4396815304cd03f6313846681db1ca4396805a81d302246c082ff01d21e02073c6a30e29038e21c84eb107220ba046c4e31b1a18dc0d440518af20efa017c02f077a1afc38585b90bed00be1de8f39011a01444c985bb1e72058c01780e30f66033ca8740518b72039c00e808d077a3ce40a2831d005e1da4338805b1e72119c028829501fa468a017c02f0bed03460f880d101961a7c0d440e7811a0ef402585b91e7217dc06b80e3801e00640f185f281af090c9b6801d01760594101408d877a3ce445240858096284203dc7690e3e4b04017805a80e719c43b4838508cd015602a8a69020601ec5a58571010a007c50a8aff00ee023411a932d0f4a211c9ec85190f52217c763847502e2042465492490afe1684071821b163611043dc857d23be2d3202ac0850206035c03d8b4b003e285402a8b3b011a142c5a492f3102a21244b485a104761a9c0a2857f08ea47f42a94055810a007c50a823d15fe023403d8b4b04921dc418681571636015407f80e704fe4f6c40288030f321f5c3f4810d056e0b9417b405582062bfc087862d0c5602141868b1b003e037406b8a15011a01ec5a586d1123e01cc1568055165205d49ed81ff100a1ff433486671096224c36a933f01da1c5a02ac0710ee209241f682f500aa042c1e8410f849202143b881030eba0c3458d8aff00f62d2c06b868101ff067c59440d780f62d2c2b68102810b01ec5a581030ada2d3c0878b4f011a040c03d8b4b0da21bac57f89450e022264425806914d2161423a8085167d023606b808d1651035e08183cf15fd02360468b3b020603fc5348aff07b62c8c0b080d681ff03fc081408d9166040a03dcb3f026a01ec50a810315fe02345348077021211fc2ab92491636088409d8b290dce484a09dc3e50da651440b7827f263d04d65a7810f00f7007c03d812188fe0212081c103142a016459f410382062de45a840ff87ca2bfa046c08d01fe127a046c069142a0074046850b169231bc23f874f12fe2ab2087c5151429040e28a8b4e81ff01a450a847f01fd035e124817b0f3902de29e80b715190196032810281ab010c8c940c989fe08842b440c7803a1aba053c0a9274101ee03d8972814701a405184570616029c1d1876b0d32096c306872900be20fc02d40a786ee1a6475781350802085c05640a380d20ddc1054057845e01d2028c0510771012e02b87290e5a00bc02d8731009600743fd82030486016c148814500fe) (ReplayFast.packedGroup 6 0x4dc4104816f02e2203c64f8c8719921c648f985190b1500f603e859480132754034802f007203dc082803d0012474427d80030e82187c3398291081e088a026c5110a1e168c522801f19bd00f61218069020a00bc00480030b1230f408c40378de628c2015c0e70152030c513402196ea00dc0108bcf00562c0401e85a10b520cac5e2931703dd00f60108bcf0b3200840938bcf00562c041198069007a21942e685092a7e512c0908bc8807b206c6ff8baf0ed622fc02c8002806f00845e780370a1e2f1201bc02b16022e845ba842f00422f3c4a385b5006e2ebc9d28819101e2eec01e852d03dd00f60158b01179a0cac05093370172128c273403797422dd40108bcf00562c044a385990a12092c5dd8bc90616009c2968b7f037a2f3405c82ea80671c7c2d688de805700ac2cc8021179d00b618182df0e3a016a015c01f179e14242878bbb17922f1401388a88043007c512865b01690056568800d00b227b2006c00d00422aac53e8a9504be007c47e928115a2021c84687a10ab5003600a8a95061a0084555877111fa10ac21b8abf00aa1c8467f86850cae194400640218042005400f8a0900562b943ae81150d9601540168a95061a1a1405e8a5b15c24f2c217850b157e2b7476d89fc805b007c0438ad08057067400a4021802a1dc4010831119220fd4252402180422b7400f850b1411008600f8087092e11fc3f793b6802b0894568801503ce018200ac1b315a22de49db88fd0ed2007c0f086570ca2021c2ae882300ea03c4a0b400da6a24ea41af872100420962003c06900061622002ca752b4e226a001c005000648341398132800b0034034800700a6017c07b830b000a2cc45b48015005a00aa00ac005001a2da40348b31000e014c02f80f7061600541f3802b805607aa00ac0691662007c558805308022f94363839f03d50036034800700a6017c07b830b000a0fbc0158b6900d207ac0ef814c800f04cc006803d01fa001c0348b3500be03dc00e8459000a092c5f28215036e00543828c1f040a566c4604015807a03f410a8453153606da006c05f01ee01a40999259166a001400f8ab1166200341f3807f17ca45ec862836720a90036034801f0181001e099805f08b2001400f841329de00cc3c886731bde0254022800d1562001c26883e700d22cc46078be509ce1cc43b9400d803a2302003c05f082601a41488400800b01a4002830b00be193c07b84bf006e49640994005849601a400f830b00be007407b800700560134089856b000a0d3400a80e3012e51cc3aa809f042a2214471827f2b0e185c6194005809a01a402f8007003a0034394800504ea1002002c069003e0012006c069009a001c0068b35003e038c5c3805d0216185a026c1330616017c07b800700560264026839b05c63c7405180b129de09c4266809709ca040c2e181ea8163092c00f8c3d09c63a5404b87550256065c14883530161028e02f80f708b2092c00f84ff082630f4271812b05ae1c7c399859309ed013602f804d001a026403480a30e9233fc5ce829108562e1a04cc30b00be03dc003802b0496007caa1800d01321d3c3a480d5091a33fc3aa81f7032e0a4430b8b8681ab01a400680a38522017204cc30b00be03dc003802b2a8601362098133003e138ca9e402b8fee55cc27f400780be03dc1858069003e0f9c1f7802b026600b40038a97009a0d8402e843704aa26d2026c01d003e123406580d11c420734aca83cd082500b61f3801d049601340eb82fa800f001c363839f013200b4800836b0146433204cc1051eca45acaa190a521da182c6ac4007803e01a41de87b518662aa44c68c63170e19943ad868310fa220c43d87d5112a1f9497c8c5f030e06a40df80d504c602647b29543000e444c0c9839f05860b044e9854b225a1b3c12940d588823c9c83f9001057206340c782f1041902661718f4b054a0be2015c01f07de0f9c02f80f7061601a492c8b35022601fc0158a97012355e40d582e305d23ee2015c113005655e40d5802d85c60d9c80e402b8226024407b824b003e00ac007802d15661cc400a86170eaa1fd40e4402d80d2007c016402b822601a459a9259003a007c34f802b0262018c3c88099005b0d8402e84370059026610184e10ba501fe1f3801d0496013417d807f0d3e07d202ecb87034a32f4003405382260262016d2bb05e603bc08d80430226062c669802d01aa026406c805d09ca06bc0d88053039605440e681e482374aec17980ef25ae563414184db025a16d408d412da5760a0c17980970b1200e403481450c62230c2ca411b8b861db2083c4fb124e13fa07ec3f1124503a647d89348017002c04a4029a51e084c20d876b003a00a418b867b03d228443068729037603a407c882304564eca074c6450c8625ec42e402981fa00a432e86788053106c07e881700524a3c07e801d04260c5c2cf865508361dac07487fb0ed6106c9478213062e167c32a80e9003a0844096820f061206ec07f849925763a9c3c09347252246945ac833e81d300744798a10805303f401480e9062d00a633c82570cba03843b58317060e232c0a9802881fb017caad40e98c4218940bb82d7052a0c2ca3980e90c66146c2bd8b2681d30c2c313849f27fd014e034837d00a5038e04c800590fe000c01e8027000a0c2c92c81132806))) (q (ReplayFast.packedGroup 6 0x1ca454684890191000e0008a750cae19443b480390cde007411b8179000a4ecc03c814514b600cc00481d5081d0006000800d02ee007c0448059000600344458001002e051406f80690b12041439f8747110e0e9c047800f003201b408f88bd0db63db41a28ddf0842325c1358023012218fc4cf80390566132c27080be8003016400180690b12003400f8089111600b4201802529d60e941cf80df0001009602c800300d200b42018025068a005c06f8589020a00c4a708c97004500c6044956c805b003401689b3001a141c016c7290381009600f808900b2000c0068145003a01a4202828103ba01a400f80590112000c006888b07f60e9c4ee8404802f0164001814501ea01a42c4844d04860164001814501ea007c044800d111651cc91f804b00d2162450080470452151a006c0590006051407a801d00d2162400f800d048611341e68291140203441fd400d81be01640018145060e01a42c4800d2a86270c00f8caf1d1a10d4135400d80b2000c4e180d2800305149d9808904a201b4177802500ce055427e8643138622f407c92b5192e000404681a9026e1512000d3b304a2189c03380170e2200b4048800105de009498d800d0f623b3c3b384aa805b303c0ab931b153d005e1c3898516d10056079801d27fe0c5c18e84fd02024ecc33d845909c2190c25b865d01fe01f42fb83210059004e09f801f2a7900463b4801307d2037c0088009028a1a140ed88c7002a4ecc0cc872102b1004e32886570cb61da4004801d028a004c00a871f007a4eca00ac06904dd004e039895707f900460d6806902ba069c0918009003a196c32b865125e218c40a2819502c2051417780e507fa015c14a80928013012400481af002a0fb43b88685039e05741248069034e048c1f980112386079c18680130cb60d7c04b831b0189004e0098be4802b00241f687710d0a073c0d381af07e600448e181e7061a0fe41248069003a01243068031009e045c328814e80270d4c5b440098012079c00e8013266a1a1430681bb0cb6045c4bc80388027005c0048069009600540094031a386012c1af865b0c9a28ec18d813e802f0fe41f683f303ce2f9400480112386092400b870d00620884118403187f2079c00b870d07da0fcc5f280090022470c18687710492014c0418452802f01a40f38011049205f49fa801d0a36464c39a94e512cd00261f980112386079c1f6805d00120fcc00891c303ce0c343b883f904921a1400981b5266a4fd400b81090061004e0f383f307da0fe403482790a361c8c02a400987e600448e181e7061a0fb41fc824900d2004c49d80dd123a00249fa8299045a185c018c21f03d62e1a009c3f30022470c0f383ed049201a4009801518ca494c447809b0062265c30b80ae802701a400e8725242a09842a3401183ce0c341f983ed07f2003c00880130532013404581af0086015402d805d83462f9202dc3f907da0fcc0f3801100260c340078299009a06bc02180550ee20074342860d022e1944398814f03f90156045830d0ee200740c8805501160c3434281d10c1a03b432d86510e62190404b8387068e137202ac08b0d0a0744162856b0c2e1822027c1eb16d1013632d804f00d2013406e404f81be057c027405382e60494056404d8b7248540ae95aa80930c343b883ed049209e400b92150c99005600a93a0806f0274399402b81ce00ac01b404782ba059c023804903021012024c04703f2059c00e81ed02ba01249f980d7019606e434f83fa808f07cc0fc936d02ce00740f6815d0092043c02580472546029445d80fb0fba0614032849f0e8a02bc9ff81eb06a61dc4026811d0e11013652b8400808f012c0f981ed02ba043c0b3801d009229b40238401030e1a7c1d283a903060e8437680cf01564a8c026835328962432026c5b10fe207acac98a20808f1dbc6d681f303da29b4025815d008e38240c440478ede07cc0f68a6d0096007402481850bf207e400e94670a0e041c05b8e7b265500b60168308806319bc0634017843201ba004c06900110056089818a801b19540d0400984260202000c009001a007c03480010e3e021407585a9012e54cc00b83d507924d1462d8015013d005e006801f0b42002400080eb0b52025ca998ccd010a1c7c01c85c90b8602cc40a8849002e0a44365959108ea00c409e85410a32149c2aa8cc88063002400685c30002021400f80eb0b52025ca998ccd016620543d484510062332462c809e802f007c66680b310321edc40a87a918b60e749a78143098647ac0388cc90172149c086401585222572000c00d0b4200e40009591003e0f32000c0090072168400680f7002e12f40e6824d0486000438f8ded093a4e542f78014802f47443a4932a802b02ec121817f2b2d003600480390b86168453a871f0cde31ec00a84bb0ed2016c00e800d0d96103c31193b309fe3b6c940821b01ba477c29c8370802b1da4399400d8cde01ea004c0390b92172c2e185a1009a332c2d28055001229d404b89d5028a4ecc2ca80a705263a440068187077a005c017400d80c22ec465680150ed219bc5208053001a05741f483f111b24d5c62d8723250e05ac023845280a7115440a87a913aa264403b8843027a4cb40b68cc9029207142078546802b290466582130482564c01780152436128c6a888431032) (q (ReplayFast.packedGroup 4 0xc0008007000a00a2006c005102d002e0028a74800f0c74002c00100ea009c00380050e1e1afc002d2bb004e556c01a8069028a04440898005001a01c400f8011001e01ac01f959b13864ecc11f845500c6205400587a9008a004c5e3803b004229eca288b9280274a5c373805101da151a008c0272ab600d4002807100d2007c5b48a93180a2ac401d823904fa0aea002c0272ab60012007cfcb011204ba002c94b00d2001418e4003800a000c24b40058cb600e4001868509fe007400080e90002107a001c00100221a140098769022e000c03a92c100c612543118177016d000e0098685022e1da432b800f0cb6007c00e8001090203840018037002a00140174015aa063ab2009c00f0cb6007c06e8685003a000432b87690f42045c0098481118e03843448129006e000c95d838922521ed401588db01b624cc9bb8041019a24147f940138d0a045c3b48011000201d403184950c4605640bb871f016d0046007801d090a1a140f0400f8002007c03a9193008a51b4031801d282e070a006d3c100c1002632d8059000200a49c0400582ba04e2001c075000303cc000865b0005000600080150007000453a80390cde1da432b86510026037c00e8141000a208c001800f0032006c9438aad0022091c50540058e8e0384395871b0e3e) (ReplayFast.packedGroup 0 0x50012000c003800108360032002c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39882 : (runProg 6 (evenMask 217) (s39882,get4 s39882 0) p39882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h84 h86 h88 h94 h98 h104 h106 h108 h116 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7050 u116 116),(R u1 Z3 1)⟩,⟨(R Z721 u94 94),Z4704,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1444 u84 84),(R Z5360 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2543 49),Z6262,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3830,Z7215,(R Z167 u36 36)⟩,⟨Z924,(R Z4931 u84 84),Z924,Z924⟩,⟨Z1797,(R Z5598 u36 36),Z1797,Z1797⟩,⟨(R u40 Z2876 40),(R Z6512 u94 94),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z346 79),Z4090,(R Z7424 u98 98),(R u79 Z346 79)⟩,⟨(R u88 Z1158 88),(R Z5071 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,Z5835,Z2029,Z2029⟩,⟨Z3096,Z6731,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z551 79),Z4358,(R (R Z7731 u94 94) u116 116),(R u79 Z551 79)⟩,⟨Z1329,(R Z5222 u84 84),Z1329,Z1329⟩,⟨Z2304,(R Z6090 u116 116),Z2304,Z2304⟩,⟨Z3327,(R Z6890 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7095,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R Z4775 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1497 u94 94),(R Z5387 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6310 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R (R Z7243 u94 94) u108 108),(R u1 Z201 1)⟩,⟨Z969,Z4955,Z969,Z969⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R Z5664 u36 36),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2956 113),(R Z6554 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4154,(R Z7567 u94 94),(R u1 Z421 1)⟩,⟨Z1236,(R Z5105 u36 36),Z1236,Z1236⟩,⟨(R Z2105 u42 42),Z5966,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6756,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z590,Z4416,Z590,Z590⟩,⟨Z1370,(R Z5256 u84 84),Z1370,Z1370⟩,⟨Z2348,(R Z6132 u98 98),Z2348,Z2348⟩,⟨Z3418,Z6917,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R (R Z7125 u94 94) u116 116),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R Z4859 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5471 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6410 u98 98),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z263,Z3998,Z7282,Z263⟩,⟨Z1025,Z4999,Z1025,Z1025⟩,⟨Z1918,Z5741,Z1918,Z1918⟩,⟨(R u126 Z3004 126),(R Z6618 u116 116),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z465,(R Z4230 u84 84),(R (R Z7638 u94 94) u108 108),Z465⟩,⟨Z1286,(R Z5149 u36 36),Z1286,Z1286⟩,⟨(R (R u106 Z2185 106) u108 108),Z6006,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3250 127),(R Z6782 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4514 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1396,(R Z5280 u84 84),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3467,(R Z6971 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7177 u94 94),(R u65 Z117 65)⟩,⟨Z876,(R Z4904 u84 84),Z876,Z876⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5546 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6460,Z2806,Z2806⟩⟩,⟨⟨(R Z299 u86 86),(R Z4056 u84 84),(R Z7338 u108 108),(R Z299 u86 86)⟩,⟨Z1075,Z5024,Z1075,Z1075⟩,⟨(R u118 Z1958 118),(R Z5781 u36 36),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3057 127),(R Z6692 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4284 u86 86),(R (R Z7688 u94 94) u98 98),(R u106 Z501 106)⟩,⟨Z1302,(R (R Z5194 u84 84) u86 86),Z1302,Z1302⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z6834 u94 94) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z690,(R Z4568 u36 36),Z690,Z690⟩,⟨Z1412,(R Z5328 u86 86),Z1412,Z1412⟩,⟨(R u113 Z2526 113),Z6220,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3531,(R (R Z6996 u98 98) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7057 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),Z4742,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1452,(R Z5365 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2550 49),(R Z6274 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z178,Z3843,(R Z7224 u116 116),Z178⟩,⟨Z935,(R Z4937 u86 86),Z935,Z935⟩,⟨Z1808,(R Z5609 u36 36),Z1808,Z1808⟩,⟨Z2912,(R (R Z6522 u94 94) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u40 Z360 40),Z4112,Z7433,(R u40 Z360 40)⟩,⟨Z1181,(R Z5076 u86 86),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5890,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6738 u98 98),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z562,Z4370,(R (R Z7754 u98 98) u108 108),Z562⟩,⟨(R Z1336 u94 94),(R Z5226 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2319 u47 47),Z6102,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3357,Z6900,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7104 u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z755 79),(R (R Z4789 u36 36) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1503,(R Z5406 u86 86),Z1503,Z1503⟩,⟨(R Z2645 u116 116),Z6318,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R Z7249 u98 98),(R u65 Z226 65)⟩,⟨Z978,(R Z4969 u36 36),Z978,Z978⟩,⟨Z1886,Z5678,Z1886,Z1886⟩,⟨(R (R Z2986 u42 42) u62 62),(R Z6566 u98 98),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4182,Z7577,(R u65 Z434 65)⟩,⟨Z1247,Z5118,Z1247,Z1247⟩,⟨(R u106 Z2112 106),Z5978,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u126 (R u118 Z3208 118) 126),Z6763,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z599,Z4458,Z599,Z599⟩,⟨Z1377,(R Z5262 u84 84),Z1377,Z1377⟩,⟨(R u48 Z2363 48),(R Z6150 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,Z6924,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R (R Z7134 u98 98) u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z790 79),(R Z4866 u36 36),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5511 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),Z6428,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z272,(R Z4012 u36 36),(R Z7287 u116 116),Z272⟩,⟨Z1037,Z5004,Z1037,Z1037⟩,⟨Z1923,(R Z5755 u36 36),Z1923,Z1923⟩,⟨(R u126 Z3009 126),(R Z6656 u108 108),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4247 u84 84),(R Z7644 u98 98),(R Z483 u42 42)⟩,⟨Z1290,Z5157,Z1290,Z1290⟩,⟨Z2189,(R Z6018 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3254 127),Z6789,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4522,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1400,(R Z5290 u84 84),Z1400,Z1400⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6192 u94 94),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3493,Z6978,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z7183 u108 108),(R u65 Z128 65)⟩,⟨Z885,Z4912,Z885,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5553,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6474 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4064,(R (R Z7348 u94 94) u108 108),(R u15 Z309 15)⟩,⟨Z1093,Z5033,Z1093,Z1093⟩,⟨Z1977,Z5793,Z1977,Z1977⟩,⟨Z3068,Z6713,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z505 106),(R Z4296 u86 86),(R (R Z7693 u94 94) u98 98),(R u106 Z505 106)⟩,⟨Z1306,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1306,Z1306⟩,⟨(R Z2240 u108 108),(R Z6060 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z6843 u98 98) u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z694,(R Z4584 u36 36),Z694,Z694⟩,⟨Z1423,(R Z5334 u86 86),Z1423,Z1423⟩,⟨(R u113 Z2530 113),Z6232,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3540,(R Z7011 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7067,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4754,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1470,(R (R Z5374 u36 36) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2576 113),(R Z6282 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3854,(R Z7233 u108 108),(R Z188 u84 84)⟩,⟨Z943,(R Z4941 u86 86),Z943,Z943⟩,⟨Z1814,Z5640,Z1814,Z1814⟩,⟨(R u49 Z2932 49),(R Z6534 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4126 u86 86),(R Z7440 u94 94),(R u88 Z385 88)⟩,⟨(R u88 Z1228 88),(R Z5080 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5930,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6747,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z579,Z4388,(R (R Z7767 u98 98) u116 116),Z579⟩,⟨(R Z1340 u94 94),(R Z5236 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2328,Z6112,Z2328,Z2328⟩,⟨Z3378,(R Z6906 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R Z7115 u116 116),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z4817,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1511,Z5419,Z1511,Z1511⟩,⟨(R Z2668 u36 36),(R Z6332 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3915,(R Z7256 u98 98),(R u65 Z237 65)⟩,⟨Z985,Z4977,Z985,Z985⟩,⟨Z1896,(R Z5714 u36 36),Z1896,Z1896⟩,⟨(R (R Z2990 u42 42) u62 62),(R Z6584 u108 108),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4202 u84 84),(R (R Z7592 u98 98) u108 108),(R u65 Z446 65)⟩,⟨Z1261,Z5129,Z1261,Z1261⟩,⟨Z2128,(R Z5986 u94 94),Z2128,Z2128⟩,⟨(R u126 (R u118 Z3220 118) 126),(R Z6768 u94 94),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z608,(R Z4474 u36 36),Z608,Z608⟩,⟨Z1387,(R (R Z5268 u36 36) u84 84),Z1387,Z1387⟩,⟨(R u126 Z2382 126),(R Z6160 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,(R Z6936 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7151,Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z4873,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1629,(R Z5522 u36 36),Z1629,Z1629⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6438 u116 116),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨Z284,Z4020,(R Z7296 u94 94),Z284⟩,⟨Z1046,(R Z5012 u36 36),Z1046,Z1046⟩,⟨(R u40 Z1928 40),(R Z5762 u36 36),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z3024 63),Z6670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4259 u86 86),(R (R Z7649 u98 98) u116 116),(R u106 Z489 106)⟩,⟨Z1294,Z5163,Z1294,Z1294⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨(R u127 Z3258 127),(R Z6808 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4544,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1404,(R Z5313 u86 86),Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z6200,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3500,(R Z6983 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7190,Z141⟩,⟨Z889,(R (R Z4921 u84 84) u86 86),Z889,Z889⟩,⟨(R (R Z1736 u36 36) u42 42),Z5561,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2841 127),(R Z6484 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4072,(R (R Z7357 u98 98) u108 108),(R u79 Z328 79)⟩,⟨Z1141,Z5049,Z1141,Z1141⟩,⟨Z1989,Z5805,Z1989,Z1989⟩,⟨Z3085,Z6718,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z519 15),Z4314,(R (R Z7700 u94 94) u108 108),(R u15 Z519 15)⟩,⟨Z1314,(R (R Z5203 u84 84) u86 86),Z1314,Z1314⟩,⟨Z2252,Z6070,Z2252,Z2252⟩,⟨(R u127 Z3299 127),(R Z6869 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z706,Z4628,Z706,Z706⟩,⟨Z1430,(R Z5341 u86 86),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6244,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3557,(R (R Z7028 u108 108) u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7074,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4765,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1492,(R (R Z5380 u36 36) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2597 49),Z6298,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3863,(R (R Z7238 u94 94) u98 98),(R Z192 u84 84)⟩,⟨(R Z964 u84 84),(R Z4946 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5654,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2947 113),(R Z6546 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4142,(R Z7463 u108 108),(R Z401 u104 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5086 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R u63 Z3140 63),Z6752,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,Z4402,Z586,Z586⟩,⟨Z1356,(R Z5245 u84 84),Z1356,Z1356⟩,⟨Z2342,Z6124,Z2342,Z2342⟩,⟨Z3397,(R Z6912 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7120 u94 94),(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4828 u36 36),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R Z2673 u36 36),Z6402,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z247,(R Z3986 u86 86),Z7268,Z247⟩,⟨(R Z992 u24 24),Z4989,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1906,Z5722,Z1906,Z1906⟩,⟨(R u126 (R u106 Z2997 106) 126),Z6600,(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4214 u36 36) u84 84),(R Z7631 u116 116),(R u65 Z452 65)⟩,⟨Z1277,(R Z5138 u36 36),Z1277,Z1277⟩,⟨(R u106 Z2172 106),Z5994,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3237 63),Z6775,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4490,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1392,(R (R Z5274 u36 36) u84 84),Z1392,Z1392⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6172,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3460,(R Z6943 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R Z7171 u116 116),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4881,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u88 Z1650 88),Z5540,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u118 Z2791 118),(R Z6450 u94 94),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R Z294 u86 86),Z4044,(R Z7321 u94 94),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R Z5018 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1935 40),(R Z5774 u36 36),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z3049 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z496,(R (R Z4274 u36 36) u86 86),(R Z7678 u108 108),Z496⟩,⟨Z1298,Z5180,Z1298,Z1298⟩,⟨(R Z2214 u47 47),Z6038,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3263 127),(R Z6824 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R Z4558 u36 36),Z669,Z669⟩,⟨Z1408,(R (R Z5317 u36 36) u86 86),Z1408,Z1408⟩,⟨(R u49 Z2516 49),Z6212,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3515,(R Z6988 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z162,Z3823,Z7194,Z162⟩,⟨(R Z914 u84 84),(R Z4926 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1786 u36 36),Z5579,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),(R (R Z6496 u94 94) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4081 u36 36),(R Z7412 u94 94),(R u79 Z340 79)⟩,⟨(R Z1151 u24 24),(R Z5061 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2024 u104 104),Z5823,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3091,(R Z6726 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z543 79),Z4334,(R (R Z7723 u94 94) u108 108),(R u79 Z543 79)⟩,⟨Z1322,(R Z5211 u84 84),Z1322,Z1322⟩,⟨Z2300,(R Z6082 u108 108),Z2300,Z2300⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩,⟨⟨Z715,Z4642,Z715,Z715⟩,⟨Z1439,(R Z5350 u86 86),Z1439,Z1439⟩,⟨(R u113 Z2538 113),(R Z6252 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3564,Z7040,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7052,(R u1 Z4 1)⟩,⟨(R Z722 u94 94),Z4724,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1445 u84 84),(R Z5361 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2544 49),Z6264,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z172,Z3831,(R Z7216 u94 94),Z172⟩,⟨Z925,(R Z4932 u84 84),Z925,Z925⟩,⟨Z1798,Z5599,Z1798,Z1798⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6514 u94 94) u108 108),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z349,Z4092,Z7426,Z349⟩,⟨(R u88 Z1159 88),(R Z5073 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5855,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3097,Z6733,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z555 79),Z4360,(R (R Z7743 u98 98) u108 108),(R u79 Z555 79)⟩,⟨Z1330,(R Z5223 u84 84),Z1330,Z1330⟩,⟨Z2313,(R Z6092 u116 116),Z2313,Z2313⟩,⟨Z3351,(R Z6891 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7096 u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z752 79),(R Z4776 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1499,(R Z5388 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2634 113),(R Z6312 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R Z7244 u94 94),(R u1 Z213 1)⟩,⟨Z972,Z4964,Z972,Z972⟩,⟨Z1871,(R Z5669 u36 36),Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R Z6556 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4156,(R Z7568 u98 98),(R u1 Z423 1)⟩,⟨Z1238,Z5106,Z1238,Z1238⟩,⟨(R Z2107 u42 42),Z5968,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),(R Z6759 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,Z4422,Z591,Z591⟩,⟨Z1371,(R (R Z5258 u36 36) u84 84),Z1371,Z1371⟩,⟨(R u48 Z2350 48),Z6136,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3420,Z6920,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R Z7127 u94 94),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R Z4860 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5476,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6412 u98 98),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z267,Z4002,(R Z7283 u108 108),Z267⟩,⟨Z1027,Z5000,Z1027,Z1027⟩,⟨Z1919,Z5745,Z1919,Z1919⟩,⟨(R u106 Z3005 106),(R Z6620 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z471,(R Z4234 u84 84),(R (R Z7640 u94 94) u116 116),Z471⟩,⟨Z1287,(R Z5151 u36 36),Z1287,Z1287⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6008,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3251 127),(R Z6783 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4516 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1397,(R Z5282 u84 84),Z1397,Z1397⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6186,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3488,(R Z6972 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7178 u98 98),(R u65 Z118 65)⟩,⟨Z877,(R Z4905 u86 86),Z877,Z877⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5548 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),Z6464,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,(R Z4058 u86 86),(R Z7340 u116 116),Z300⟩,⟨Z1081,Z5026,Z1081,Z1081⟩,⟨(R u118 Z1960 118),(R Z5786 u36 36),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z3061 127),Z6700,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,(R Z4290 u86 86),(R (R Z7689 u94 94) u98 98),Z502⟩,⟨Z1303,(R (R Z5195 u84 84) u86 86),Z1303,Z1303⟩,⟨(R Z2236 u108 108),Z6054,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3273 63),(R Z6835 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,(R Z4572 u36 36),Z691,Z691⟩,⟨Z1413,(R Z5329 u86 86),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z6222 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3533,(R Z6997 u98 98),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7059,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),Z4749,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1455,(R Z5367 u86 86),Z1455,Z1455⟩,⟨(R u49 Z2551 49),(R Z6276 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z180,Z3847,Z7226,Z180⟩,⟨Z939,(R Z4938 u86 86),Z939,Z939⟩,⟨Z1809,(R Z5614 u36 36),Z1809,Z1809⟩,⟨(R u49 Z2920 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u40 Z366 40),Z4116,(R (R Z7434 u94 94) u98 98),(R u40 Z366 40)⟩,⟨(R u88 Z1216 88),(R Z5077 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5902,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z3119 u116 116),(R Z6743 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z565,Z4374,(R (R Z7759 u98 98) u108 108),Z565⟩,⟨(R Z1337 u94 94),(R Z5232 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2321 u47 47),Z6104,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3359,Z6901,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7106,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),(R Z4790 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1505,(R Z5409 u86 86),Z1505,Z1505⟩,⟨Z2656,Z6320,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R (R Z7252 u98 98) u108 108),(R u65 Z227 65)⟩,⟨Z979,Z4970,Z979,Z979⟩,⟨Z1892,Z5705,Z1892,Z1892⟩,⟨(R Z2987 u62 62),(R Z6568 u98 98),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4190 u84 84) u86 86),(R (R Z7583 u94 94) u108 108),(R u65 Z437 65)⟩,⟨Z1248,Z5125,Z1248,Z1248⟩,⟨(R u106 Z2113 106),Z5980,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6764,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z602,Z4460,Z602,Z602⟩,⟨Z1381,(R Z5263 u84 84),Z1381,Z1381⟩,⟨(R (R Z2373 u42 42) u62 62),(R Z6152 u108 108),(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3436,(R Z6927 u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R Z7136 u98 98),(R u65 Z67 65)⟩,⟨(R u79 Z792 79),Z4868,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1606,Z5512,Z1606,Z1606⟩,⟨(R u113 Z2743 113),(R Z6430 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z4014,Z7289,Z275⟩,⟨Z1038,Z5006,Z1038,Z1038⟩,⟨Z1924,(R Z5756 u36 36),Z1924,Z1924⟩,⟨(R u126 (R u106 Z3010 106) 126),Z6660,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4248 u84 84),(R Z7646 u98 98),(R Z484 u42 42)⟩,⟨Z1291,Z5159,Z1291,Z1291⟩,⟨Z2191,(R Z6020 u116 116),Z2191,Z2191⟩,⟨(R u127 Z3255 127),(R Z6790 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4524,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1401,(R Z5301 u84 84),Z1401,Z1401⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6194 u98 98),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3495,(R Z6979 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7184,(R u65 Z129 65)⟩,⟨Z886,Z4916,Z886,Z886⟩,⟨(R (R Z1733 u36 36) u42 42),Z5554,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u127 Z2834 127),(R Z6476 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4066,(R Z7349 u94 94),(R u15 Z315 15)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5034,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u40 Z1978 40),Z5794,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3071,Z6714,Z3071,Z3071⟩⟩,⟨⟨Z506,(R Z4302 u86 86),(R (R (R Z7694 u94 94) u98 98) u116 116),Z506⟩,⟨Z1307,(R (R Z5199 u84 84) u86 86),Z1307,Z1307⟩,⟨Z2241,(R Z6062 u98 98),Z2241,Z2241⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z6845 u98 98) u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z695,Z4590,Z695,Z695⟩,⟨Z1424,(R Z5337 u86 86),Z1424,Z1424⟩,⟨(R u113 Z2531 113),Z6234,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3542,Z7012,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7070,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4758 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1471,(R (R Z5376 u36 36) u86 86),Z1471,Z1471⟩,⟨Z2594,(R Z6284 u116 116),Z2594,Z2594⟩⟩,⟨⟨Z189,Z3858,Z7234,Z189⟩,⟨Z960,(R (R Z4942 u36 36) u86 86),Z960,Z960⟩,⟨Z1815,Z5641,Z1815,Z1815⟩,⟨(R u113 Z2940 113),(R Z6536 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4130,(R (R Z7441 u94 94) u116 116),(R u88 Z391 88)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5082 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z2046 40),Z5950,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6748,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z580,Z4390,(R Z7808 u108 108),Z580⟩,⟨Z1341,(R (R Z5237 u36 36) u84 84),Z1341,Z1341⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨Z3380,(R Z6907 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z7117,(R u1 Z38 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4820,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1512,(R Z5421 u36 36),Z1512,Z1512⟩,⟨(R Z2670 u36 36),Z6336,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3976,Z7259,(R u65 Z238 65)⟩,⟨Z986,Z4980,Z986,Z986⟩,⟨Z1899,(R Z5715 u36 36),Z1899,Z1899⟩,⟨(R (R Z2991 u42 42) u62 62),Z6588,(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),(R Z7596 u98 98),(R u65 Z447 65)⟩,⟨Z1262,Z5133,Z1262,Z1262⟩,⟨Z2135,(R Z5988 u94 94),Z2135,Z2135⟩,⟨(R u126 (R Z3226 u94 94) 126),(R Z6769 u98 98),(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨Z612,(R Z4476 u36 36),Z612,Z612⟩,⟨Z1388,(R (R Z5269 u36 36) u84 84),Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z6166,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,Z6938,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R Z7163 u108 108),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4874,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1630 u24 24),Z5530,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 Z2782 118),(R Z6440 u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z286,Z4028,Z7299,Z286⟩,⟨Z1048,(R Z5013 u36 36),Z1048,Z1048⟩,⟨Z1929,(R Z5763 u36 36),Z1929,Z1929⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,(R Z4262 u86 86),(R Z7651 u98 98),Z491⟩,⟨Z1295,Z5169,Z1295,Z1295⟩,⟨(R Z2210 u47 47),Z6032,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3259 127),(R Z6815 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4548,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1405,(R Z5314 u86 86),Z1405,Z1405⟩,⟨(R u49 Z2511 49),Z6202,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,(R Z6984 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z147,Z3797,(R Z7191 u94 94),Z147⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4923 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1737 u42 42),Z5564,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2846 127),Z6490,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4074,(R (R Z7389 u108 108) u116 116),(R u79 Z331 79)⟩,⟨Z1142,Z5054,Z1142,Z1142⟩,⟨Z1990,Z5808,Z1990,Z1990⟩,⟨Z3086,Z6719,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z530 15),Z4318,(R Z7706 u94 94),(R u15 Z530 15)⟩,⟨Z1316,(R (R Z5205 u84 84) u86 86),Z1316,Z1316⟩,⟨(R u48 Z2261 48),Z6072,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,(R (R Z6875 u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z708,Z4630,Z708,Z708⟩,⟨Z1432,(R (R Z5342 u36 36) u86 86),Z1432,Z1432⟩,⟨(R u113 Z2535 113),Z6246,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3559,(R Z7030 u108 108),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7077 u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z4768 u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1494 u94 94),(R Z5382 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2598 49),Z6302,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3864,(R Z7239 u94 94),(R Z193 u84 84)⟩,⟨(R Z965 u84 84),(R Z4947 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5658,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2952 113),(R Z6548 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4146,(R Z7465 u116 116),Z406⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5093,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2095,Z5960,Z2095,Z2095⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6753 u94 94),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z587,Z4410,Z587,Z587⟩,⟨Z1364,(R Z5247 u84 84),Z1364,Z1364⟩,⟨Z2344,(R Z6126 u94 94),Z2344,Z2344⟩,⟨Z3412,Z6913,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7122 u94 94),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),Z4836,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5464 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6404,Z2700,Z2700⟩⟩,⟨⟨Z255,Z3990,(R Z7269 u116 116),Z255⟩,⟨(R Z995 u24 24),Z4991,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1911,Z5723,Z1911,Z1911⟩,⟨(R u126 Z2998 126),Z6608,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z455,(R (R Z4216 u36 36) u84 84),(R (R Z7633 u94 94) u98 98),Z455⟩,⟨Z1282,Z5139,Z1282,Z1282⟩,⟨(R u106 Z2181 106),Z5996,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6776 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4502,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1393,(R (R Z5275 u36 36) u84 84),Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z6174,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3462,Z6959,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7173,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4891,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1655 u94 94),(R Z5542 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6452 u94 94),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4050,Z7331,(R Z296 u86 86)⟩,⟨(R Z1071 u86 86),(R Z5019 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1937 40),(R Z5776 u36 36),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z3050 127),(R (R Z6680 u108 108) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z497,(R (R Z4276 u36 36) u86 86),(R (R Z7679 u108 108) u116 116),Z497⟩,⟨Z1299,Z5185,Z1299,Z1299⟩,⟨(R Z2215 u47 47),Z6040,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 Z3269 63),(R Z6826 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R Z4560 u36 36),Z671,Z671⟩,⟨Z1409,(R Z5318 u86 86),Z1409,Z1409⟩,⟨(R u49 Z2518 49),(R Z6214 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,(R (R Z6989 u94 94) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z7197 u108 108),(R Z163 u36 36)⟩,⟨(R Z915 u86 86),(R (R Z4927 u36 36) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1788 u36 36),Z5584,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6498 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4084 u36 36),Z7415,(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R Z5062 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),Z5825,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3093,Z6727,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z544 79),Z4338,(R (R (R Z7724 u94 94) u108 108) u116 116),(R u79 Z544 79)⟩,⟨Z1323,(R (R Z5212 u36 36) u84 84),Z1323,Z1323⟩,⟨Z2301,(R Z6084 u108 108),Z2301,Z2301⟩,⟨Z3324,Z6886,Z3324,Z3324⟩⟩,⟨⟨(R Z718 u94 94),Z4644,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1441 u84 84),(R Z5352 u86 86),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2539 113),(R Z6254 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3566,Z7041,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,Z7053,(R u1 Z5 1)⟩,⟨(R Z723 u94 94),Z4737,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1446 u84 84),(R (R Z5363 u36 36) u86 86),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2545 49),Z6270,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z174,Z3832,(R Z7222 u108 108),Z174⟩,⟨Z926,(R Z4934 u84 84),Z926,Z926⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6516 u94 94) u108 108),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z353,Z4104,(R Z7429 u108 108),Z353⟩,⟨(R u88 Z1161 88),(R Z5074 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2033 40),Z5860,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3101,Z6735,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),Z4362,(R Z7744 u98 98),(R u79 Z556 79)⟩,⟨Z1334,(R Z5224 u84 84),Z1334,Z1334⟩,⟨Z2314,Z6098,Z2314,Z2314⟩,⟨Z3352,(R Z6896 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7099,(R u65 Z30 65)⟩,⟨(R u79 Z753 79),(R Z4782 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1501,(R Z5394 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2635 113),Z6314,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R (R Z7245 u94 94) u116 116),(R u65 Z221 65)⟩,⟨Z973,Z4966,Z973,Z973⟩,⟨Z1873,(R Z5670 u36 36),Z1873,Z1873⟩,⟨Z2961,(R (R Z6558 u98 98) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),Z4158,(R Z7573 u108 108),(R u1 Z424 1)⟩,⟨Z1241,Z5113,Z1241,Z1241⟩,⟨(R Z2108 u42 42),Z5970,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),Z6760,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z593,(R Z4432 u36 36),Z593,Z593⟩,⟨Z1375,(R Z5259 u84 84),Z1375,Z1375⟩,⟨(R u48 Z2352 48),Z6140,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,(R Z6921 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R Z7129 u98 98),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),(R Z4863 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5509,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6416,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z269,Z4008,(R (R Z7284 u108 108) u116 116),Z269⟩,⟨Z1031,(R Z5002 u36 36),Z1031,Z1031⟩,⟨Z1920,Z5750,Z1920,Z1920⟩,⟨(R u106 Z3007 106),Z6628,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4242 u84 84),(R Z7642 u94 94),(R Z481 u42 42)⟩,⟨Z1288,(R Z5154 u36 36),Z1288,Z1288⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6012 u108 108),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3252 127),Z6785,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4518,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1398,(R Z5283 u84 84),Z1398,Z1398⟩,⟨(R u48 Z2466 48),Z6188,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7180,(R u65 Z126 65)⟩,⟨Z878,Z4910,Z878,Z878⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5549 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),Z6470,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4060 u86 86),Z7342,(R u15 Z305 15)⟩,⟨Z1082,Z5027,Z1082,Z1082⟩,⟨(R u118 Z1970 118),Z5790,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z3062 127),(R Z6706 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4292 u86 86),(R (R Z7691 u94 94) u98 98),(R u106 Z503 106)⟩,⟨Z1304,(R (R Z5196 u84 84) u86 86),Z1304,Z1304⟩,⟨(R Z2237 u108 108),Z6056,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6836 u94 94) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z692,(R Z4578 u36 36),Z692,Z692⟩,⟨Z1414,(R (R Z5330 u36 36) u86 86),Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R Z6224 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,(R (R Z6998 u98 98) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7063 u108 108),(R u1 Z18 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4751 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1456,(R Z5371 u86 86),Z1456,Z1456⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6278,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z182,Z3848,(R Z7227 u94 94),Z182⟩,⟨Z940,(R Z4939 u86 86),Z940,Z940⟩,⟨Z1812,(R Z5615 u36 36),Z1812,Z1812⟩,⟨(R u49 Z2921 49),(R Z6530 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4121 u84 84),(R Z7436 u94 94),(R Z374 u24 24)⟩,⟨(R u88 Z1217 88),(R (R Z5078 u36 36) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2040 40),(R Z5910 u94 94),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3120 u108 108),Z6744,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z567,(R Z4383 u36 36),(R (R (R Z7760 u98 98) u108 108) u116 116),Z567⟩,⟨Z1338,(R Z5233 u84 84),Z1338,Z1338⟩,⟨Z2326,Z6106,Z2326,Z2326⟩,⟨Z3372,Z6902,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7107 u94 94),Z35⟩,⟨(R u15 Z759 15),Z4811,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1506,(R Z5415 u86 86),Z1506,Z1506⟩,⟨Z2662,Z6328,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R Z7253 u98 98),(R u65 Z232 65)⟩,⟨Z980,Z4973,Z980,Z980⟩,⟨Z1893,(R Z5708 u36 36),Z1893,Z1893⟩,⟨(R (R Z2988 u42 42) u62 62),Z6572,(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4194 u84 84),(R (R Z7585 u94 94) u116 116),(R u65 Z440 65)⟩,⟨Z1259,Z5127,Z1259,Z1259⟩,⟨(R u106 Z2115 106),Z5982,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6766,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z603,Z4464,Z603,Z603⟩,⟨Z1382,(R Z5265 u84 84),Z1382,Z1382⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6156,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3437,(R Z6929 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,Z7144,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4870,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1627 u24 24),Z5519,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6432 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z277,Z4016,(R Z7291 u116 116),Z277⟩,⟨Z1044,Z5009,Z1044,Z1044⟩,⟨(R u40 Z1925 40),(R Z5758 u36 36),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3018,(R Z6662 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z485 u42 42),(R Z4254 u86 86),(R (R Z7647 u98 98) u108 108),(R Z485 u42 42)⟩,⟨Z1292,Z5160,Z1292,Z1292⟩,⟨Z2197,Z6026,Z2197,Z2197⟩,⟨(R u127 Z3256 127),Z6792,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4534,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1402,(R Z5305 u84 84),Z1402,Z1402⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6196 u98 98),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3496,Z6981,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7185 u116 116),(R u65 Z130 65)⟩,⟨Z887,Z4918,Z887,Z887⟩,⟨(R (R Z1734 u36 36) u42 42),Z5556,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u127 Z2837 127),Z6480,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4068,(R (R Z7350 u94 94) u116 116),(R u15 Z318 15)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5042,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u40 Z1983 40),Z5802,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3079,Z6715,Z3079,Z3079⟩⟩,⟨⟨Z512,(R Z4306 u86 86),(R (R Z7696 u94 94) u98 98),Z512⟩,⟨Z1308,(R (R Z5200 u84 84) u86 86),Z1308,Z1308⟩,⟨(R u48 Z2248 48),(R Z6064 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3295 127),(R Z6851 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,Z4600,Z702,Z702⟩,⟨Z1426,(R Z5338 u86 86),Z1426,Z1426⟩,⟨(R u113 Z2532 113),Z6236,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3553,(R Z7013 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7071 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4759,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1490,(R (R Z5377 u36 36) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z6290,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3860,(R Z7235 u116 116),(R Z190 u84 84)⟩,⟨Z961,(R Z4943 u86 86),Z961,Z961⟩,⟨Z1817,Z5645,Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R Z6538 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4134,(R Z7445 u98 98),(R u88 Z393 88)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5083 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5954,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3124,Z6749,Z3124,Z3124⟩⟩,⟨⟨Z581,Z4392,(R (R Z7847 u108 108) u116 116),Z581⟩,⟨Z1343,(R Z5238 u84 84),Z1343,Z1343⟩,⟨Z2339,Z6120,Z2339,Z2339⟩,⟨Z3394,Z6908,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R (R Z7118 u94 94) u98 98),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4823,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1514,Z5422,Z1514,Z1514⟩,⟨(R Z2671 u36 36),(R Z6338 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3978,Z7261,(R u65 Z239 65)⟩,⟨Z990,(R Z4981 u36 36),Z990,Z990⟩,⟨Z1900,Z5717,Z1900,Z1900⟩,⟨(R u126 Z2992 126),(R Z6590 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4210 u84 84),(R (R Z7624 u108 108) u116 116),(R u65 Z449 65)⟩,⟨Z1264,Z5135,Z1264,Z1264⟩,⟨(R u106 Z2168 106),(R Z5990 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3233 63),Z6771,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4478,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1389,(R (R Z5271 u36 36) u84 84),Z1389,Z1389⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6168,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3455,(R Z6941 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R (R Z7164 u108 108) u116 116),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4877,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1631 u24 24),(R Z5532 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6446,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨Z288,Z4038,(R Z7304 u116 116),Z288⟩,⟨Z1063,(R Z5015 u36 36),Z1063,Z1063⟩,⟨Z1931,(R Z5765 u36 36),Z1931,Z1931⟩,⟨(R u63 Z3037 63),(R Z6674 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4266 u86 86),(R Z7655 u108 108),(R u106 Z492 106)⟩,⟨Z1296,Z5170,Z1296,Z1296⟩,⟨(R Z2211 u47 47),Z6034,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3260 127),Z6817,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4554 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1406,(R Z5315 u86 86),Z1406,Z1406⟩,⟨(R u49 Z2514 49),Z6204,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3510,(R Z6986 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z149,Z3799,(R Z7192 u98 98),Z149⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4924 u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z6492,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4076,(R Z7392 u116 116),(R u79 Z334 79)⟩,⟨Z1145,(R (R Z5057 u84 84) u86 86),Z1145,Z1145⟩,⟨Z2015,Z5809,Z2015,Z2015⟩,⟨Z3087,(R Z6720 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),Z4322,(R (R Z7707 u94 94) u108 108),(R u15 Z531 15)⟩,⟨Z1317,(R (R Z5206 u84 84) u86 86),Z1317,Z1317⟩,⟨(R (R Z2266 u36 36) u42 42),Z6078,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3318,(R Z6878 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z710,Z4638,Z710,Z710⟩,⟨Z1433,(R Z5343 u86 86),Z1433,Z1433⟩,⟨(R u113 Z2536 113),Z6248,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3560,(R Z7035 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7079 u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z749 79),(R Z4770 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1495 u94 94),(R Z5384 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6306 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3866,(R Z7240 u94 94),Z194⟩,⟨(R Z966 u84 84),(R Z4949 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5661,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z6550 u98 98) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u36 36),Z7467,(R u1 Z414 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5103,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2096,Z5962,Z2096,Z2096⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6754 u98 98),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z588,Z4412,Z588,Z588⟩,⟨Z1366,(R (R Z5248 u36 36) u84 84),Z1366,Z1366⟩,⟨Z2345,(R Z6128 u94 94),Z2345,Z2345⟩,⟨Z3413,(R Z6914 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R (R Z7123 u94 94) u108 108),(R u1 Z43 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4839 u36 36),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5465 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6406 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3994,(R Z7278 u108 108),Z261⟩,⟨(R Z996 u24 24),(R Z4992 u36 36),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1912,Z5729,Z1912,Z1912⟩,⟨(R u126 Z3002 126),(R Z6612 u108 108),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z459,(R Z4218 u84 84),(R Z7634 u94 94),Z459⟩,⟨Z1283,Z5146,Z1283,Z1283⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5998,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3248 127),Z6780,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4506,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1394,(R Z5277 u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6176,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3463,(R Z6960 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z7175,(R u65 Z115 65)⟩,⟨Z864,Z4896,Z864,Z864⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5543 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u126 (R u118 Z2796 118) 126),(R Z6454 u98 98),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R Z297 u86 86),Z4052,(R Z7332 u94 94),(R Z297 u86 86)⟩,⟨(R Z1072 u86 86),Z5021,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1939 40),(R Z5777 u36 36),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z3051 127),(R Z6686 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4278 u86 86),(R Z7681 u108 108),(R u106 Z498 106)⟩,⟨Z1300,Z5190,Z1300,Z1300⟩,⟨Z2229,Z6042,Z2229,Z2229⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6828,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z688,(R Z4565 u36 36),Z688,Z688⟩,⟨Z1410,(R Z5325 u86 86),Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z6216 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R Z6991 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3828,Z7198,(R Z164 u36 36)⟩,⟨Z917,(R Z4928 u84 84),Z917,Z917⟩,⟨(R Z1789 u36 36),Z5587,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,(R Z6500 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z4086,Z7422,(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R (R Z5063 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),Z5826,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3094,(R Z6728 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z545 79),Z4346,(R (R Z7726 u94 94) u108 108),(R u79 Z545 79)⟩,⟨Z1324,(R Z5213 u84 84),Z1324,Z1324⟩,⟨Z2302,Z6086,Z2302,Z2302⟩,⟨Z3325,Z6888,Z3325,Z3325⟩⟩,⟨⟨Z719,Z4684,Z719,Z719⟩,⟨(R Z1442 u84 84),(R (R Z5353 u36 36) u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2540 113),(R Z6256 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R Z7042 u94 94),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z7055,(R u1 Z8 1)⟩,⟨(R u15 Z727 15),(R Z4741 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1447,(R Z5364 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2549 49),Z6272,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z176,Z3842,Z7223,Z176⟩,⟨Z934,(R Z4935 u84 84),Z934,Z934⟩,⟨Z1800,(R Z5608 u36 36),Z1800,Z1800⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6520 u94 94),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z354,Z4110,(R Z7431 u116 116),Z354⟩,⟨(R u88 Z1162 88),(R Z5075 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2034 40),Z5886,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3110,(R Z6737 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),Z4364,(R (R Z7745 u98 98) u116 116),(R u79 Z557 79)⟩,⟨(R Z1335 u94 94),(R (R Z5225 u36 36) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2317 u47 47),Z6100,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3355,(R Z6898 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7102 u108 108),(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R Z4785 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1502,(R Z5395 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2636 113),Z6316,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R Z7247 u94 94),(R u65 Z225 65)⟩,⟨Z974,Z4968,Z974,Z974⟩,⟨Z1885,Z5675,Z1885,Z1885⟩,⟨Z2965,(R (R Z6560 u98 98) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4178,(R Z7575 u116 116),(R u1 Z426 1)⟩,⟨Z1242,Z5115,Z1242,Z1242⟩,⟨(R u106 Z2110 106),Z5972,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3166 127),(R Z6761 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z594,Z4438,Z594,Z594⟩,⟨Z1376,(R Z5260 u84 84),Z1376,Z1376⟩,⟨Z2357,Z6148,Z2357,Z2357⟩,⟨Z3433,(R Z6922 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R (R Z7132 u98 98) u108 108),(R u65 Z64 65)⟩,⟨(R u79 Z789 79),(R Z4865 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5510,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),Z6420,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z270,(R Z4009 u36 36),(R Z7286 u108 108),Z270⟩,⟨Z1032,Z5003,Z1032,Z1032⟩,⟨Z1922,(R Z5753 u36 36),Z1922,Z1922⟩,⟨(R u126 (R u106 Z3008 106) 126),(R Z6654 u108 108),(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4246 u84 84),(R Z7643 u98 98),(R Z482 u42 42)⟩,⟨Z1289,(R Z5155 u36 36),Z1289,Z1289⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6016,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3253 127),(R Z6788 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4520,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1399,(R Z5289 u84 84),Z1399,Z1399⟩,⟨(R u48 Z2467 48),(R Z6190 u94 94),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,(R Z6977 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7182,(R u65 Z127 65)⟩,⟨Z879,(R Z4911 u36 36),Z879,Z879⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5551,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2821 63),Z6472,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4062,(R (R Z7343 u94 94) u98 98),(R u15 Z308 15)⟩,⟨Z1084,Z5030,Z1084,Z1084⟩,⟨(R (R Z1972 u98 98) u104 104),Z5791,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z3063 127),(R Z6708 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4294 u86 86),(R (R (R Z7692 u94 94) u98 98) u108 108),(R u106 Z504 106)⟩,⟨Z1305,(R (R Z5197 u84 84) u86 86),Z1305,Z1305⟩,⟨(R Z2238 u108 108),(R Z6058 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6838 u94 94),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z693,(R Z4580 u36 36),Z693,Z693⟩,⟨Z1421,(R Z5331 u86 86),Z1421,Z1421⟩,⟨(R u113 Z2529 113),Z6230,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3539,(R Z7000 u98 98),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7065 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4752 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1465,(R (R Z5373 u36 36) u86 86),Z1465,Z1465⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6280,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z185,Z3849,(R Z7228 u98 98),Z185⟩,⟨Z941,(R Z4940 u86 86),Z941,Z941⟩,⟨Z1813,Z5620,Z1813,Z1813⟩,⟨(R u49 Z2926 49),(R Z6532 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4122 u84 84),(R (R Z7439 u94 94) u108 108),(R u88 Z382 88)⟩,⟨(R u88 Z1218 88),(R Z5079 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5914 u98 98),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6745 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z576,(R Z4384 u36 36),(R (R Z7762 u98 98) u108 108),Z576⟩,⟨(R Z1339 u94 94),(R Z5235 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2327,Z6108,Z2327,Z2327⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z7113 u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),(R Z4816 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1508,Z5418,Z1508,Z1508⟩,⟨Z2665,(R Z6330 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),(R Z3911 u86 86),(R (R Z7254 u98 98) u116 116),(R u65 Z233 65)⟩,⟨Z984,Z4976,Z984,Z984⟩,⟨Z1894,(R Z5709 u36 36),Z1894,Z1894⟩,⟨(R Z2989 u42 42),Z6580,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4198 u84 84),(R Z7587 u94 94),(R u65 Z441 65)⟩,⟨Z1260,(R Z5128 u36 36),Z1260,Z1260⟩,⟨(R u106 Z2116 106),Z5984,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6767,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z605,Z4470,Z605,Z605⟩,⟨Z1383,(R Z5266 u84 84),Z1383,Z1383⟩,⟨(R u106 Z2381 106),(R Z6158 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3451,(R Z6935 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3729,(R Z7149 u116 116),(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4871,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1628 u24 24),Z5521,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z282,Z4018,Z7295,Z282⟩,⟨Z1045,Z5010,Z1045,Z1045⟩,⟨(R u40 Z1926 40),(R Z5759 u36 36),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z3023 63),(R Z6664 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z486,(R Z4258 u86 86),(R Z7648 u98 98),Z486⟩,⟨Z1293,Z5162,Z1293,Z1293⟩,⟨Z2198,Z6028,Z2198,Z2198⟩,⟨(R u127 Z3257 127),(R Z6807 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4542,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1403,(R Z5310 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z6198,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,(R (R Z6982 u94 94) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7187,Z139⟩,⟨Z888,Z4919,Z888,Z888⟩,⟨(R Z1735 u36 36),Z5557,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6482 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4070,(R Z7352 u94 94),(R u15 Z320 15)⟩,⟨Z1129,Z5044,Z1129,Z1129⟩,⟨(R u40 Z1984 40),Z5804,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3082,Z6716,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z518 15),(R Z4308 u86 86),(R Z7697 u94 94),(R u15 Z518 15)⟩,⟨Z1311,(R (R Z5202 u84 84) u86 86),Z1311,Z1311⟩,⟨(R u48 Z2249 48),Z6068,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3297 127),(R Z6860 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z704,Z4616,Z704,Z704⟩,⟨Z1427,(R Z5340 u86 86),Z1427,Z1427⟩,⟨(R u113 Z2533 113),Z6242,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3555,(R Z7027 u108 108),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z7072 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4760,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1491,(R (R Z5379 u36 36) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2596 49),Z6292,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3861,Z7237,(R Z191 u84 84)⟩,⟨Z963,(R Z4944 u86 86),Z963,Z963⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R Z5653 u36 36),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),(R Z6540 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z396 88),Z4138,Z7453,(R u88 Z396 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5085 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z5956,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u63 Z3136 63),Z6751,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z585,Z4398,Z585,Z585⟩,⟨Z1355,(R Z5244 u84 84),Z1355,Z1355⟩,⟨Z2341,Z6122,Z2341,Z2341⟩,⟨Z3395,Z6909,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7119 u94 94),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z4824,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1517,Z5429,Z1517,Z1517⟩,⟨(R Z2672 u36 36),Z6348,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z244,(R Z3982 u84 84),(R Z7267 u108 108),Z244⟩,⟨(R Z991 u24 24),Z4982,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1901,Z5720,Z1901,Z1901⟩,⟨(R u106 Z2994 106),(R Z6592 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4212 u84 84),(R Z7626 u108 108),(R u65 Z450 65)⟩,⟨Z1265,Z5136,Z1265,Z1265⟩,⟨(R u106 Z2169 106),(R Z5992 u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3234 63),(R Z6774 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4482,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1390,(R (R Z5272 u36 36) u84 84),Z1390,Z1390⟩,⟨(R u106 Z2392 106),Z6170,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3456,Z6942,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,(R Z7166 u108 108),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4880,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u88 Z1649 88),Z5533,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6448,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨Z291,Z4040,Z7320,Z291⟩,⟨Z1065,(R Z5016 u36 36),Z1065,Z1065⟩,⟨Z1933,(R Z5766 u36 36),Z1933,Z1933⟩,⟨(R u127 Z3045 127),(R Z6676 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4270 u86 86),(R Z7662 u108 108),(R u106 Z495 106)⟩,⟨Z1297,Z5178,Z1297,Z1297⟩,⟨(R Z2212 u47 47),Z6036,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3261 127),(R Z6818 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4556 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1407,(R Z5316 u86 86),Z1407,Z1407⟩,⟨(R u49 Z2515 49),Z6210,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3512,(R (R Z6987 u94 94) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3800,Z7193,Z158⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4925 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1783,Z5575,Z1783,Z1783⟩,⟨(R u127 Z2849 127),(R (R Z6494 u94 94) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4080,Z7411,(R u79 Z335 79)⟩,⟨(R Z1150 u24 24),(R Z5059 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2016,Z5814,Z2016,Z2016⟩,⟨Z3088,(R Z6721 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z539 79),Z4326,(R Z7708 u94 94),(R u79 Z539 79)⟩,⟨Z1318,(R Z5210 u84 84),Z1318,Z1318⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨Z3320,(R Z6882 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z712,Z4640,Z712,Z712⟩,⟨Z1436,(R Z5346 u86 86),Z1436,Z1436⟩,⟨(R u113 Z2537 113),(R Z6250 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3561,Z7038,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7081,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R (R Z4774 u36 36) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1496 u94 94),(R Z5385 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2632 113),(R Z6308 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R Z7242 u94 94),(R u1 Z200 1)⟩,⟨(R Z967 u84 84),(R Z4950 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5663 u36 36),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2955 113),(R (R Z6552 u98 98) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4153,(R (R Z7480 u108 108) u116 116),(R u1 Z415 1)⟩,⟨Z1235,Z5104,Z1235,Z1235⟩,⟨(R Z2104 u42 42),Z5964,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6755,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z589,Z4414,Z589,Z589⟩,⟨Z1369,(R Z5249 u84 84),Z1369,Z1369⟩,⟨Z2347,(R Z6130 u98 98),Z2347,Z2347⟩,⟨Z3417,Z6916,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7124 u94 94),(R u1 Z44 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4849 u36 36),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5470 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6408 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z262,Z3996,(R Z7280 u116 116),Z262⟩,⟨Z1023,Z4993,Z1023,Z1023⟩,⟨Z1913,Z5730,Z1913,Z1913⟩,⟨(R u126 (R u106 Z3003 106) 126),Z6616,(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨Z460,(R Z4222 u84 84),(R Z7635 u94 94),Z460⟩,⟨Z1285,(R Z5148 u36 36),Z1285,Z1285⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6000,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3249 127),Z6781,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨Z1395,(R Z5279 u84 84),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6182,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,Z6970,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7176,(R u65 Z116 65)⟩,⟨Z875,Z4901,Z875,Z875⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5545 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6456 u98 98),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4054 u84 84),(R Z7333 u98 98),(R Z298 u86 86)⟩,⟨(R Z1074 u86 86),Z5023,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1942,(R Z5780 u36 36),Z1942,Z1942⟩,⟨(R u127 Z3056 127),(R Z6688 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4282 u86 86),(R Z7686 u116 116),(R u106 Z500 106)⟩,⟨Z1301,(R (R Z5193 u84 84) u86 86),Z1301,Z1301⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R u63 Z3271 63),(R (R Z6829 u94 94) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,(R Z4566 u36 36),Z689,Z689⟩,⟨Z1411,(R Z5327 u86 86),Z1411,Z1411⟩,⟨(R u113 Z2525 113),Z6218,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3528,(R Z6993 u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3829,(R Z7199 u116 116),(R Z165 u36 36)⟩,⟨Z922,(R Z4929 u84 84),Z922,Z922⟩,⟨Z1796,Z5596,Z1796,Z1796⟩,⟨Z2859,(R Z6504 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z4088,(R Z7423 u94 94),(R u79 Z344 79)⟩,⟨(R u88 Z1156 88),(R Z5064 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),Z5830,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3095,Z6730,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z550 79),Z4350,(R (R Z7727 u94 94) u116 116),(R u79 Z550 79)⟩,⟨Z1328,(R Z5220 u84 84),Z1328,Z1328⟩,⟨Z2303,Z6088,Z2303,Z2303⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨(R Z720 u94 94),Z4698,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1443,(R Z5354 u86 86),Z1443,Z1443⟩,⟨Z2541,Z6260,Z2541,Z2541⟩,⟨Z3574,(R Z7048 u108 108),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39882 ok39882)
