import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 936856487451033668) (lf 57349)) (node (lf 1319063) (lf 131954482970736) (lf 9002812830075578630164) (lf 1319063)) (node (lf 14698537163) (lf 9298023790048298139676) (lf 14698537163) (lf 14698537163)) (node (lf 7449960523) (lf 954876377143345230) (lf 7449960523) (lf 7449960523))) (node (node (lf 92918464454791) (lf 3260741) (lf 1044949475577888848) (lf 92918464454791)) (node (lf 10994736874783047434250) (lf 138551552344160) (lf 103360267517988) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 14631108698) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192074449) (lf 1099000913752653832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155233928) (lf 3195245) (lf 801715503818375176) (lf 936836693155233928)) (node (lf 30239992635415) (lf 864770299735310352) (lf 9002920928561263624234) (lf 30239992635415)) (node (lf 1794139) (lf 1080977171810222158) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 1004417076045676564) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1261021641035644936) (lf 878301993096364056) (lf 1098969576328445964) (lf 1261021641035644936)) (node (lf 139101174472861) (lf 102264782405656) (lf 9002947964452679057476) (lf 139101174472861)) (node (lf 1892547) (lf 7600923351756606799930) (lf 1892547) (lf 1892547)) (node (lf 1153060609606910140) (lf 1004417077253636134) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204359) (lf 3359007) (lf 1098986074036666436) (lf 1204359)) (node (lf 4362346525) (lf 864791188308672547) (lf 8707745989688981749780) (lf 4362346525)) (node (lf 15839396036) (lf 981870487116922908) (lf 15839396036) (lf 15839396036)) (node (lf 1639371844329750628) (lf 9298276025712291807322) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885804043) (lf 3457359) (lf 1062972121699680338) (lf 2885804043)) (node (lf 12617883818) (lf 7822122127965194256400) (lf 118760812396580) (lf 12617883818)) (node (lf 64327135158293) (lf 1117024660258488432) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 122608700391436) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 3375481) (lf 7674728314962298044424) (lf 14161240211)) (node (lf 1581209) (lf 9298113855443775946768) (lf 936846585202606130) (lf 1581209)) (node (lf 1126021967331868826) (lf 1135043457082949752) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141303956185305) (lf 105014769303588) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 954870333855924252) (lf 118760409694220) (lf 1269787)) (node (lf 11806492703664705601568) (lf 9150566928849641881624) (lf 936857580318883910) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 116561118134336) (lf 7852564549) (lf 7852564549)) (node (lf 2056415) (lf 936842187357421610) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 1044957722384859206) (lf 4630683653)) (node (lf 417827) (lf 105564055797824) (lf 118757188665364) (lf 417827)) (node (lf 131405532684431) (lf 11544100960) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 127556167467103) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3408215) (lf 129749620613212) (lf 1171471)) (node (lf 8781505959233624260750) (lf 837764098355052560) (lf 134154915053604) (lf 8781505959233624260750)) (node (lf 1098997070630109380) (lf 963870387358842934) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724936103172250681428) (lf 6376095756) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537312403) (lf 3506559) (lf 972892977360420872) (lf 10537312403)) (node (lf 103916399648939) (lf 702645111196188696) (lf 8707755018878469062716) (lf 103916399648939)) (node (lf 12839492374438441811996) (lf 116559910174766) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846315739) (lf 122609505796132) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 105564391104576) (lf 14496268300) (lf 1286173)) (node (lf 11953940565910645915652) (lf 819749700650844188) (lf 118761215197264) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 981890278326222912) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 936853737799548978) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 1044946177043005514) (lf 10134560903)) (node (lf 100617059377319) (lf 113260637192270) (lf 882798990016725028) (lf 100617059377319)) (node (lf 14027448465) (lf 1135007172930797622) (lf 14027448465) (lf 14027448465)) (node (lf 16040911023) (lf 1004411577682149384) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 945830694041518088) (lf 7600842263877932630150)) (node (lf 16308986035) (lf 7895990169053459496976) (lf 909818390368567334) (lf 16308986035)) (node (lf 135804116164807) (lf 954868685662224448) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 801722103908155412) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 10939924496) (lf 118757188075532) (lf 3691192343)) (node (lf 1423205656064114716) (lf 963864888458526744) (lf 1062968271932588092) (lf 1423205656064114716)) (node (lf 843877) (lf 9298276001523035996206) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 129757338239012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 107214598930486) (lf 945837291111481364) (lf 103914654638229)) (node (lf 118211393151111) (lf 783712103512260636) (lf 129756868477020) (lf 118211393151111)) (node (lf 1621361843598311524) (lf 138552693194836) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260675) (lf 909830485197799484) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548869) (lf 3227925) (lf 1004418178778546244) (lf 548869)) (node (lf 1269911) (lf 138551552737404) (lf 7674692292762348781588) (lf 1269911)) (node (lf 14698504331) (lf 119857237147676) (lf 14698504331) (lf 14698504331)) (node (lf 16040960235) (lf 1135020364117311566) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001391241) (lf 3211591) (lf 1062963868517261392) (lf 92919001391241)) (node (lf 129204361732267) (lf 756688309945827344) (lf 909834881834975268) (lf 129204361732267)) (node (lf 133605092909203) (lf 16912810108) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419314385) (lf 12818087948) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 3342701) (lf 945830694041714696) (lf 5570207763)) (node (lf 12282388647) (lf 116557896908816) (lf 9002956957358282653738) (lf 12282388647)) (node (lf 67626206978123) (lf 1080980470345105492) (lf 67626206978123) (lf 67626206978123)) (node (lf 1693423836756623464) (lf 118757188689940) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10268893321) (lf 13087473688) (lf 1098971775351734284) (lf 10268893321)) (node (lf 139100905906333) (lf 864774697781821464) (lf 8707809066472044118084) (lf 139100905906333)) (node (lf 1925283) (lf 9298023806540972556346) (lf 1925283) (lf 1925283)) (node (lf 1056863) (lf 122610043371558) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597579) (lf 3522847) (lf 909835982755938374) (lf 1597579)) (node (lf 6509830169) (lf 927848737836482614) (lf 909808494763917332) (lf 6509830169)) (node (lf 61028197556295) (lf 1116978477548699676) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 9298276037806919712880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3211601) (lf 14967046236) (lf 11476787339)) (node (lf 15839232173) (lf 94569275457552) (lf 118761215098916) (lf 15839232173)) (node (lf 64327135043605) (lf 864786797510000686) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 111063492804620) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 3539321) (lf 8707745983091911983112) (lf 15944596496403)) (node (lf 2039961) (lf 9298140877041540218896) (lf 1098997068280528946) (lf 2039961)) (node (lf 68725987057755) (lf 8855256906177794457646) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 105015977410596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 108857825738764) (lf 6107389979)) (node (lf 565315) (lf 9298275989428408090648) (lf 1062958370959097926) (lf 565315)) (node (lf 16443580645) (lf 131954281152576) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 1044940128319766570) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221666949) (lf 3178801) (lf 1099000917913403462) (lf 13221666949)) (node (lf 160531180961796) (lf 14228676692) (lf 1062930883168403476) (lf 160531180961796)) (node (lf 8781650092566125265038) (lf 819750800967778350) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 1004384089891045384) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3359067) (lf 1062977068226936936) (lf 5301723147)) (node (lf 7583834129) (lf 954857688666898448) (lf 1062977062656868388) (lf 7583834129)) (node (lf 1098995421161226388) (lf 1135007173199233078) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 127558314950668) (lf 16712114419) (lf 16712114419))) (node (node (lf 117108525703317) (lf 878285499884830736) (lf 118756383358984) (lf 117108525703317)) (node (lf 138001260109995) (lf 783718704340123672) (lf 8560199080687033729084) (lf 138001260109995)) (node (lf 778327) (lf 138550143057966) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 14496292900) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 1597608) (lf 127550328897548) (lf 51129237069837)) (node (lf 15369543813) (lf 927836091707932700) (lf 1044949469739319376) (lf 15369543813)) (node (lf 16040911047) (lf 9150666030031676768320) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 118760075051058) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 1062960569982378058) (lf 13355835527)) (node (lf 127005875364007) (lf 116561319559252) (lf 1062942977795899428) (lf 127005875364007)) (node (lf 1728595) (lf 981886984623177786) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 936853734980976648) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973577) (lf 3162467) (lf 1098953083653816328) (lf 1140973577)) (node (lf 1548467) (lf 7084369458605781860368) (lf 7453331375972059414570) (lf 1548467)) (node (lf 9076798002144061571222) (lf 1080969475228827712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 1004406080929234964) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 89619862126608) (lf 103358119837708) (lf 5838921751)) (node (lf 106115557187741) (lf 1116987275789402136) (lf 1098981670956793916) (lf 106115557187741)) (node (lf 876647) (lf 864791190456238134) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 860280998456541222) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103364831715482) (lf 107215270019136) (lf 1062930883167944724) (lf 103364831715482)) (node (lf 1035941177349128326) (lf 7084369465202851627036) (lf 1062977062656868444) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 138552827412566) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326211) (lf 122610043551804) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3375385) (lf 107758515617860) (lf 286739)) (node (lf 1237135) (lf 11678277678) (lf 8560136008302017871892) (lf 1237135)) (node (lf 15906513099) (lf 138548935098396) (lf 15906513099) (lf 15906513099)) (node (lf 16040943819) (lf 1135023662652194900) (lf 16040943819) (lf 16040943819))) (node (node (lf 756688309476966532) (lf 3342663) (lf 118761350226002) (lf 756688309476966532)) (node (lf 102816082649227) (lf 83572547584016) (lf 1044942872669356068) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 981901278274338900) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837136) (lf 122606686879756) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570453523) (lf 3482023) (lf 1062924286098178056) (lf 5570453523)) (node (lf 1581239) (lf 131951059927056) (lf 7674692309255023198258) (lf 1581239)) (node (lf 67626072629275) (lf 119858310938714) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456473) (lf 1044916484390510612) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268876937) (lf 1135014318682636312) (lf 118759872757772) (lf 10268876937)) (node (lf 516155) (lf 117657945423896) (lf 1062968272469459012) (lf 516155)) (node (lf 1876069) (lf 138550948364346) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 1062972118746890278) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 872488965) (lf 3260709) (lf 1004417079401119814) (lf 872488965)) (node (lf 10805813401) (lf 13087752250) (lf 936830092528189460) (lf 10805813401)) (node (lf 100949364644900102929432590) (lf 9298275991627431346204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 122608700391487) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 3162451) (lf 129756868477023) (lf 13624500363)) (node (lf 7449468967) (lf 11275468816) (lf 1098992666072973348) (lf 7449468967)) (node (lf 119311307530389) (lf 95669055127598) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315731) (lf 122609505796108) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 3391869) (lf 909801897694150664) (lf 10182728842672787832836)) (node (lf 1531963) (lf 9150666003643397701648) (lf 7674728343549600366652) (lf 1531963)) (node (lf 68725718605853) (lf 9150422825756193669166) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 108864469516324) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 11544100931) (lf 1098989367538040844) (lf 12550643867)) (node (lf 1614019) (lf 864783497901375516) (lf 1062968272872112202) (lf 1614019)) (node (lf 16443547845) (lf 8855365002464456196160) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 1062972119015325738) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1543577607) (lf 3162419) (lf 945866978798223434) (lf 1543577607)) (node (lf 1315106069256880132) (lf 1335392) (lf 765703198936973348) (lf 1315106069256880132)) (node (lf 53331750412305) (lf 954858789789138990) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 1004393985495842824) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3178845) (lf 1099008059235991647) (lf 9731956871)) (node (lf 167133284139024) (lf 1080958478233501712) (lf 7453250308979743342630) (lf 167133284139024)) (node (lf 47834326425623) (lf 954865387127341114) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 134148203995148) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312389) (lf 94568939913232) (lf 1098953083654471688) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 1134999475275661336) (lf 936852082760745020) (lf 9224227824150620029082)) (node (lf 1827023) (lf 8855392014166615818286) (lf 1827023) (lf 1827023)) (node (lf 68727732084829) (lf 14966030372) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237020685) (lf 13087604832) (lf 1099008059235991564) (lf 51129237020685)) (node (lf 56630687948871) (lf 94568469757980) (lf 9003056057440805912656) (lf 56630687948871)) (node (lf 15503777959) (lf 119860592590926) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 1044957721042681906) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1099000918181838922) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1117010368419266646) (lf 118759201587236) (lf 8486322021408760414342)) (node (lf 102158438020456222141603906) (lf 12886278208) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584194665) (lf 74773166784520) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957261) (lf 3309923) (lf 7453151213295266594824) (lf 5435957261)) (node (lf 16443220147) (lf 9297978747454954586128) (lf 7453367404769078444074) (lf 16443220147)) (node (lf 119311441764505) (lf 14228488276) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577880279) (lf 891817739512496148) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 878287699444989976) (lf 114354578292748) (lf 12282159239)) (node (lf 16980091067) (lf 95667712540696) (lf 8707755023276515573828) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 12214599734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067180221) (lf 882810541465698342) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270351) (lf 116561320181844) (lf 7748380189865518874644) (lf 270351)) (node (lf 58829979639883) (lf 7822257242551085383708) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425576) (lf 138553095848026) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227913) (lf 1044957721713770556) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1044957722250641476) (lf 1204357)) (node (lf 8191210140627507527822) (lf 963877534318641198) (lf 7748515297854340235284) (lf 8191210140627507527822)) (node (lf 13960298692) (lf 8043735265026314502172) (lf 13960298692) (lf 13960298692)) (node (lf 15772246187) (lf 1135024762163822678) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3260747) (lf 1044950569250971730) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 774704907478597648) (lf 108857825738788) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 1135026964140097626) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 97862910623756) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161191059) (lf 3277173) (lf 9002812823478508863496) (lf 14161191059)) (node (lf 12953510057) (lf 8855364976076177129488) (lf 8707746006181656166450) (lf 12953510057)) (node (lf 120410684874907) (lf 136350985551968) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 1062972117538930708) (lf 17249018101) (lf 17249018101))) (node (node (lf 119307817394313) (lf 878301993364799516) (lf 891820483057057804) (lf 119307817394313)) (node (lf 1564859) (lf 138548666662936) (lf 1098986069003305028) (lf 1564859)) (node (lf 7047258149) (lf 8855419042361449857082) (lf 7047258149) (lf 7047258149)) (node (lf 2105567) (lf 1004410480452206634) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 108858027245638) (lf 1409392645)) (node (lf 12953329809) (lf 12885426211) (lf 972892978165727252) (lf 12953329809)) (node (lf 131405666967751) (lf 105564660367424) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 122609640030271) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1206973497100812292) (lf 3293523) (lf 127556167467100) (lf 1206973497100812292)) (node (lf 855780147877691534) (lf 1116985076229275664) (lf 1098993765584617508) (lf 855780147877691534)) (node (lf 134704738771141) (lf 864791195556511798) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 14497079308) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 972891877848776712) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 6862891440528599253016) (lf 8560172059089269456956) (lf 67623924949035)) (node (lf 68725718556701) (lf 7896071250339426730030) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 111057050353700) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 107214598897718) (lf 1062963868517138444) (lf 12550627467)) (node (lf 1613893) (lf 92369446502428) (lf 8707908148962381332554) (lf 1613893)) (node (lf 7986815079) (lf 9150539929242110165056) (lf 7986815079) (lf 7986815079)) (node (lf 8658067553) (lf 891817741525762098) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 122610043666506) (lf 4764852231)) (node (lf 10846928735012479320070) (lf 16644595832) (lf 91265639432228) (lf 10846928735012479320070)) (node (lf 1513262256791076880) (lf 12215189558) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194287) (lf 882810539452432392) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3318163) (lf 747672307484426248) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 6862972500923845558288) (lf 7748515307749944885286) (lf 11289920815357025861650)) (node (lf 119311441748167) (lf 1116994973712973882) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 122605478903828) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822122132367603810436) (lf 819744752043212816) (lf 882786895388639244) (lf 7822122132367603810436)) (node (lf 35738222026781) (lf 864785696656195608) (lf 972892980850081852) (lf 35738222026781)) (node (lf 12986944728738600452128) (lf 1116988373153349678) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 70926889361469) (lf 127558314950692) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 85837127537679366701088780) (lf 138551552704636) (lf 846758097832935444) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 6862972507520915324956) (lf 1062964968028864594) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 138552290541646) (lf 66528037642341) (lf 66528037642341)) (node (lf 3187075) (lf 1099000916571226162) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188963496369373188) (lf 3547567) (lf 122610043715664) (lf 1188963496369373188)) (node (lf 128104447402121) (lf 1135026965952036954) (lf 1098976173398310948) (lf 128104447402121)) (node (lf 120410953392339) (lf 1135012670488936512) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584161873) (lf 1044957718224109576) (lf 7584161873) (lf 7584161873))) (node (node (lf 87970662170760) (lf 3309929) (lf 666607517815701512) (lf 87970662170760)) (node (lf 2007189) (lf 105562780467216) (lf 7674755355251759988778) (lf 2007189)) (node (lf 1117012018962530456) (lf 16644407416) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16577650871) (lf 909808494965243924) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 107213927677976) (lf 127550328438796) (lf 1253401)) (node (lf 12953559197) (lf 9297942723055982067736) (lf 8707773037675025088580) (lf 12953559197)) (node (lf 1876163) (lf 9298122883533751631926) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 909832139229970470) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778267) (lf 11544060000) (lf 7674611227969055965204) (lf 778267)) (node (lf 12175256455500754599946) (lf 7822284264148849655836) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976939) (lf 136355548954736) (lf 7449976939) (lf 7449976939)) (node (lf 3178765) (lf 1004411581708681284) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 936856481008582724) (lf 90117)) (node (lf 1319055) (lf 136350985904248) (lf 7231970434992514236436) (lf 1319055)) (node (lf 15772278987) (lf 113260167282716) (lf 15772278987) (lf 15772278987)) (node (lf 8255266891) (lf 963883576398102606) (lf 8255266891) (lf 8255266891))) (node (node (lf 92919001325703) (lf 3293509) (lf 1044949469739343952) (lf 92919001325703)) (node (lf 10994736881380117200906) (lf 1117024662070427760) (lf 1044938474622779428) (lf 10994736881380117200906)) (node (lf 133604958691475) (lf 1376352) (lf 133604958691475) (lf 133604958691475)) (node (lf 141303419347177) (lf 105013292728332) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114359947894920) (lf 3244397) (lf 882780298319003656) (lf 114359947894920)) (node (lf 65424633258023) (lf 9150449830861283524624) (lf 972891880130478122) (lf 65424633258023)) (node (lf 51133398278219) (lf 1117005968829251662) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 945837291984273428) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1261025489527685128) (lf 878304192119652376) (lf 909820588183601164) (lf 1261025489527685128)) (node (lf 12684992669) (lf 9150422813661565763608) (lf 972892981386952772) (lf 12684992669)) (node (lf 1892515) (lf 7822284280641524072506) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703804) (lf 945860936248999974) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335431) (lf 3408159) (lf 1098986069003329604) (lf 1335431)) (node (lf 6509830173) (lf 864791188510081078) (lf 9002893894868871446548) (lf 6509830173)) (node (lf 1695823) (lf 9150566931048665137180) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868458) (lf 1117024657037197408) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033287691) (lf 3490127) (lf 1099000918718709842) (lf 5033287691)) (node (lf 129754989961386) (lf 8043483056850111528976) (lf 111056849027108) (lf 129754989961386)) (node (lf 64327672045637) (lf 1135039058768003184) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 108864469516300) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 3424633) (lf 7748515291257270468616) (lf 14161436819)) (node (lf 2040001) (lf 963849491537641488) (lf 9002947954557074407474) (lf 2040001)) (node (lf 1126021967331803290) (lf 7084369475098456277038) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249018089) (lf 122606955348004) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946378259) (lf 963877533110681628) (lf 107758314094604) (lf 1946378259)) (node (lf 17248559293) (lf 9298140881439586730008) (lf 972892981521170502) (lf 17248559293)) (node (lf 7852564517) (lf 117660629778496) (lf 7852564517) (lf 7852564517)) (node (lf 2056383) (lf 118760074985514) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 1062958376529264710) (lf 4630814725)) (node (lf 1368227) (lf 1116998268757737507) (lf 1062968269248233492) (lf 1368227)) (node (lf 8781650092566125297862) (lf 131952939434096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 105012487356424) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973575) (lf 3424599) (lf 129757338239068) (lf 1140973575)) (node (lf 4362461201) (lf 864785696119324688) (lf 127550328897572) (lf 4362461201)) (node (lf 972894631594852500) (lf 100067101638710) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724918087124272316500) (lf 14966030348) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108525670547) (lf 3539327) (lf 945830694713180168) (lf 117108525670547)) (node (lf 103916399583387) (lf 9150287705672744402968) (lf 7674755365147364638780) (lf 103916399583387)) (node (lf 1826911) (lf 11677728814) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 115455096930340) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 1376291) (lf 127557845188620) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 837764099160358940) (lf 1044953874765250640) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 1080969471202164800) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 936846585403932722) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 1044946171204460618) (lf 11208302727)) (node (lf 96218610196615) (lf 1080977171206242382) (lf 909820588183601188) (lf 96218610196615)) (node (lf 132505178595473) (lf 864793394311331898) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 909832137216704520) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3490145) (lf 118756382703624) (lf 1187857)) (node (lf 16308920467) (lf 783705506442493968) (lf 936839988132839462) (lf 16308920467)) (node (lf 118211661586583) (lf 963875884916981824) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1004400583371014164) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 13087408144) (lf 81370034634764) (lf 5838675991)) (node (lf 1423205656265465884) (lf 981879286968041496) (lf 1098997068951617596) (lf 1423205656265465884)) (node (lf 876645) (lf 7084387493895012302902) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419804) (lf 134153237332004) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 846764701413228692) (lf 102266125443130) (lf 118757188206612) (lf 846764701413228692)) (node (lf 127007486173319) (lf 8855220867485170778140) (lf 134154915053660) (lf 127007486173319)) (node (lf 136905372803303) (lf 119861129461846) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 936852082962071612) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 118760409915460) (lf 90119)) (node (lf 1269903) (lf 878301994572759086) (lf 7748479269057321205780) (lf 1269903)) (node (lf 129207314800843) (lf 10469769244) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 981901273442500692) (lf 16846266603) (lf 16846266603))) (node (node (lf 6198790635083801870468) (lf 3227975) (lf 1062972121565462608) (lf 6198790635083801870468)) (node (lf 102815948431499) (lf 774702708455309328) (lf 945863679390810148) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 981897979739455566) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014928) (lf 6375637004) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5570224147) (lf 3285391) (lf 118756382900232) (lf 5570224147)) (node (lf 12282290327) (lf 117657408552976) (lf 118758665060394) (lf 12282290327)) (node (lf 51133398212635) (lf 1135023665873649748) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693423836756607080) (lf 122610043224084) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 119307280507017) (lf 981891931351760920) (lf 1098976173398310924) (lf 119307280507017)) (node (lf 9298023808194401632412) (lf 8855301930079440338968) (lf 9002956971651933814852) (lf 9298023808194401632412)) (node (lf 1990851) (lf 12483035194) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 105014501277734) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1004413780866187334) (lf 1597587)) (node (lf 4362346513) (lf 963877534855512118) (lf 8707773011286746021908) (lf 4362346513)) (node (lf 43435743043599) (lf 1134992876326617116) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177963) (lf 122605479125012) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3244369) (lf 127557845188703) (lf 13624270987)) (node (lf 1433647) (lf 783718703803252752) (lf 114355383959588) (lf 1433647)) (node (lf 12544308438262509764628) (lf 11678351406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662515) (lf 111057050353676) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074131) (lf 3187075) (lf 9002893888271801679880) (lf 46730922074131)) (node (lf 12953395353) (lf 1080943082923098128) (lf 1098976173398655026) (lf 12953395353)) (node (lf 53332555816989) (lf 9297978763947629002798) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 107764957872164) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 1135014318951071772) (lf 118760812396556) (lf 85232590957988797898440714)) (node (lf 581699) (lf 94569275555868) (lf 972891882277961802) (lf 581699)) (node (lf 15638241477) (lf 136352327729216) (lf 15638241477) (lf 15638241477)) (node (lf 1958111) (lf 1044957720505810986) (lf 1958111) (lf 1958111)))) (node (node (node (lf 107762072748165) (lf 3211569) (lf 936859785985917002) (lf 107762072748165)) (node (lf 160535408844834) (lf 14362894422) (lf 1098959680724238356) (lf 160535408844834)) (node (lf 8781650092016033906830) (lf 837765199477293102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 105012487553032) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3391835) (lf 1062977062656868447) (lf 5301723143)) (node (lf 167130062766096) (lf 963864887921655824) (lf 1099005860212703268) (lf 167130062766096)) (node (lf 1098997070629994644) (lf 864793394579767354) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104664576213) (lf 129755190755340) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268876933) (lf 734172510832263184) (lf 1062968268442927112) (lf 10268876933)) (node (lf 138001260044443) (lf 11275534360) (lf 8707773033276978577468) (lf 138001260044443)) (node (lf 778319) (lf 927837187193028654) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 14967046180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569883) (lf 117660831776854) (lf 129749620588556) (lf 51131384569883)) (node (lf 125908377182341) (lf 954857689472204828) (lf 1062963868517236816) (lf 125908377182341)) (node (lf 16040911015) (lf 9298239982621621616704) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 122610043469874) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3277117) (lf 1062972121162809418) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 1135023667417153620) (lf 1098971775351734308) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 102265856458810) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913489) (lf 936823495659749384) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143082815497) (lf 3195235) (lf 666607514057605128) (lf 18143082815497)) (node (lf 1466517) (lf 100065222246416) (lf 7674692304856976687146) (lf 1466517)) (node (lf 9076798002144061472918) (lf 1116998272247857216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 882810540257738772) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429659287) (lf 1080953530431176720) (lf 107756703219724) (lf 14429659287)) (node (lf 139101174472891) (lf 1135001674298916888) (lf 8707908141265799938108) (lf 139101174472891)) (node (lf 942183) (lf 8855301946572114755638) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 860285396503117862) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103364630364308) (lf 1409187) (lf 1098959680723779604) (lf 103364630364308)) (node (lf 1035945575395639430) (lf 8855256896282189807644) (lf 1099008059235991644) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 14630518874) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 103360469106748) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 122608700588100) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 13087653934) (lf 8707709960891962720276) (lf 1826967)) (node (lf 15906463941) (lf 7896134290838605381660) (lf 15906463941) (lf 15906463941)) (node (lf 16040943787) (lf 9298239993616737894484) (lf 16040943787) (lf 16040943787))) (node (node (lf 756688309946753158) (lf 3162443) (lf 122610043732050) (lf 756688309946753158)) (node (lf 129205167055019) (lf 684626314640162832) (lf 1062957271447273508) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 116559507619924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 105014769303564) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 3539313) (lf 1098953083654012936) (lf 10134659219)) (node (lf 1499305) (lf 136349106503696) (lf 972880885550907442) (lf 1499305)) (node (lf 104576584825608357357961242) (lf 1080983768879988826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 1044957719029415956) (lf 16712130793) (lf 16712130793))) (node (node (lf 119307280490633) (lf 94568940011548) (lf 103360267517964) (lf 119307280490633)) (node (lf 516151) (lf 119856968712216) (lf 1098997069488488516) (lf 516151)) (node (lf 7315726437) (lf 927843784262795322) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 1098983323579875366) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1004418178912763974) (lf 1409359877)) (node (lf 10805813393) (lf 963877535123947578) (lf 8560226080294565445652) (lf 10805813393)) (node (lf 100949364644899552838074382) (lf 95669055717422) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 107764958093380) (lf 16175177957) (lf 16175177957))) (node (node (lf 909820593553129611) (lf 3195219) (lf 129757339123820) (lf 909820593553129611)) (node (lf 96218744414351) (lf 954855489643642896) (lf 118761349333028) (lf 96218744414351)) (node (lf 134704470319301) (lf 1080959579624177710) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315699) (lf 115461539381260) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 8707773004689676255240) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 9298239956233342550032) (lf 7748515319844572790844) (lf 33539064487979)) (node (lf 68725987057749) (lf 9297996778346138517550) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 108858027065380) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 13087637672) (lf 118761215098892) (lf 14698127515)) (node (lf 1630403) (lf 11275567132) (lf 1098997069891141706) (lf 1630403)) (node (lf 1099008067021611204) (lf 9298086860234290741312) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105473) (lf 1099000916034355242) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 1004418179181199434) (lf 2617319431)) (node (lf 1368103) (lf 1597536) (lf 882796790993436708) (lf 1368103)) (node (lf 62127843434513) (lf 95668786692142) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 860280996443275272) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3244381) (lf 1099008066416705644) (lf 11745239183)) (node (lf 1466419) (lf 1116987275252531216) (lf 9002812839971183280166) (lf 1466419)) (node (lf 12618104422856248672326) (lf 963872586382098490) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114405) (lf 134155384815628) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670533) (lf 94567664214032) (lf 9003074032256896827400) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 783720903363379224) (lf 8560226102284798001212) (lf 9224227824150619963546)) (node (lf 53332555735073) (lf 9150539919346505515054) (lf 53332555735073) (lf 53332555735073)) (node (lf 68727732084797) (lf 127550328660004) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569877) (lf 131952670957680) (lf 747678904554389524) (lf 51131384569877)) (node (lf 47834057990151) (lf 1080958479038808092) (lf 9003074071839315427408) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 13825212494) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952513) (lf 1062954527366152242) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13745036271623) (lf 3440961) (lf 945870277333106768) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 1135024766928781398) (lf 97862709297188) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 954868685393788992) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8657969261) (lf 122604674056200) (lf 8657969261) (lf 8657969261))) (node (node (lf 5435957257) (lf 3342691) (lf 7674512142180183867400) (lf 5435957257)) (node (lf 16443138197) (lf 7084387473004291375120) (lf 972885283060613162) (lf 16443138197)) (node (lf 136903762026649) (lf 14631141466) (lf 136903762026649) (lf 136903762026649)) (node (lf 16577880247) (lf 891794096455729172) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 107213659242520) (lf 115454224138252) (lf 14429642887)) (node (lf 103916399599773) (lf 7600842268271616311320) (lf 9002902928456405270596) (lf 103916399599773)) (node (lf 1892581) (lf 131953610063926) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 882796792805621798) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778273) (lf 117660831809622) (lf 9002758786880050085908) (lf 778273)) (node (lf 50033081278475) (lf 837755299040804892) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465768) (lf 16107044960) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260681) (lf 1062972120223285308) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1062957277017636932) (lf 1335429)) (node (lf 1318945) (lf 1116988373152940067) (lf 972885281584218132) (lf 1318945)) (node (lf 129756332376260) (lf 954848889352650780) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941613) (lf 1080983764853325914) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3293515) (lf 1044957723190165586) (lf 1812045835)) (node (lf 8633913990596238000266) (lf 6862891436130552741904) (lf 1044943972181000228) (lf 8633913990596238000266)) (node (lf 51132995624981) (lf 131952670539872) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 103360468844556) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 3309941) (lf 7674692286165279014920) (lf 12013723795)) (node (lf 12282306713) (lf 8043735258429244735504) (lf 9002893911361545863218) (lf 12282306713)) (node (lf 138003407855771) (lf 138550008840288) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641238745) (lf 1099000914557960212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563942553) (lf 878304192388087836) (lf 909834881834975244) (lf 14563942553)) (node (lf 1564855) (lf 927825092565123096) (lf 9003056050843736145988) (lf 1564855)) (node (lf 7852630117) (lf 1080966172667281466) (lf 7852630117) (lf 7852630117)) (node (lf 2105535) (lf 891817740988891178) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 122608834805830) (lf 2483134469)) (node (lf 303139) (lf 12886237248) (lf 945837291782946836) (lf 303139)) (node (lf 114912858267791) (lf 1409192) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 14967046207) (lf 16175177901) (lf 16175177901))) (node (node (lf 1206980094371930122) (lf 3342675) (lf 127550328922204) (lf 1206980094371930122)) (node (lf 1071961176664260774) (lf 1134999474738790416) (lf 14496268324) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 12215222326) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867109) (lf 14496292876) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046451145187332) (lf 3383707) (lf 936823495458422792) (lf 10182981046451145187332)) (node (lf 67623924949019) (lf 7084252369413516525592) (lf 8707746011679214305340) (lf 67623924949019)) (node (lf 12839492374438441861204) (lf 864786792409727022) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 122609103093796) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 107214867333178) (lf 1098992666072973324) (lf 14698111115)) (node (lf 1459221260487139394) (lf 1080956280015552540) (lf 972892982192259152) (lf 1459221260487139394)) (node (lf 7047274567) (lf 9298113881832055013440) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 1004411580500721714) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 111063492952138) (lf 4764917767)) (node (lf 10847144912193109418018) (lf 16913031292) (lf 1044926379994693668) (lf 10847144912193109418018)) (node (lf 1513271052884099088) (lf 963870387090407478) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943823) (lf 882780300131205128) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3375457) (lf 765686706262343688) (lf 11745222791)) (node (lf 12550856883) (lf 7084333429808762830864) (lf 972885282792177702) (lf 12550856883)) (node (lf 135804250415315) (lf 1135009372222488634) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549845) (lf 860278798225293332) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 878301992559493136) (lf 909808493555515404) (lf 1237015)) (node (lf 68723839311931) (lf 11543969816) (lf 945859282015502396) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 1135002771931267118) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 129749620351012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 95669055676462) (lf 882786895388770324) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 7084333436405832597532) (lf 1098993765584699474) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 119860995244116) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3219847) (lf 882810542942093372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188963496839159814) (lf 3178821) (lf 114362027835472) (lf 1188963496839159814)) (node (lf 15637749897) (lf 131952334995552) (lf 882808885621522468) (lf 15637749897)) (node (lf 133605092925651) (lf 13825802318) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 1062954524547579912) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936836693155233928) (lf 3342697) (lf 8707529810309797806088) (lf 936836693155233928)) (node (lf 16443220117) (lf 7600923328666862616592) (lf 909820589391822890) (lf 16443220117)) (node (lf 1117012018962530456) (lf 16912842876) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 9150697582724241866934) (lf 1004413777510744084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13745439023113) (lf 783709901133471768) (lf 129749620129804) (lf 13745439023113)) (node (lf 16980123837) (lf 7084369463003828371480) (lf 7748569367438147846212) (lf 16980123837)) (node (lf 1876131) (lf 1080963973644025910) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975724) (lf 909818390569893926) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 188431) (lf 11543511107) (lf 972870987932844052) (lf 188431)) (node (lf 12175328513094792527882) (lf 7896071240443822080028) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255283307) (lf 138554572243056) (lf 8255283307) (lf 8255283307)) (node (lf 3195149) (lf 909834889686761540) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 1004417079266902084) (lf 155653)) (node (lf 1564833) (lf 136352529481848) (lf 7305757411287486660628) (lf 1564833)) (node (lf 13893197963) (lf 116558702215196) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 981897974907617358) (lf 7181262891) (lf 7181262891))) (node (node (lf 84122371432581) (lf 3342661) (lf 1044957723055947856) (lf 84122371432581)) (node (lf 102816082665643) (lf 1135043458626453624) (lf 1062952873400696868) (lf 102816082665643)) (node (lf 133605361377491) (lf 16107503728) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856721) (lf 81370235961356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 3260781) (lf 909801896485879816) (lf 1204243)) (node (lf 11437512784544503578646) (lf 9298023783451228373008) (lf 936842187156095018) (lf 11437512784544503578646)) (node (lf 67626206978131) (lf 981901278542774356) (lf 67626206978131) (lf 67626206978131)) (node (lf 1693423836756623476) (lf 1004418175557320724) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1261025489527668744) (lf 864774695634100248) (lf 945849385739436044) (lf 1261025489527668744)) (node (lf 16980091053) (lf 105563317338136) (lf 945863680062013508) (lf 16980091053)) (node (lf 1990891) (lf 864793389479493690) (lf 1990891) (lf 1990891)) (node (lf 1153060609204256956) (lf 1004418176765280294) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1597575) (lf 3440927) (lf 1099000917779185732) (lf 1597575)) (node (lf 2214797329) (lf 12215148598) (lf 9002902902068126203924) (lf 2214797329)) (node (lf 44535523139655) (lf 9298140883638609985564) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441399517284) (lf 1135039055815114848) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033385995) (lf 3539279) (lf 14497079388) (lf 5033385995)) (node (lf 15839109290) (lf 702640713149677584) (lf 1062960569982205988) (lf 15839109290)) (node (lf 51132995510293) (lf 819750801236213806) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 108858027065356) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 972885280778911752) (lf 7748434236364146507923)) (node (lf 1384601) (lf 8855401004873196158992) (lf 9002956961756329164850) (lf 1384601)) (node (lf 9224371956382669815962) (lf 100067235512366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018073) (lf 105015306240036) (lf 17249018073) (lf 17249018073))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 1062957271447273484) (lf 3959660571)) (node (lf 1153027620231151776) (lf 1134990677303361560) (lf 118760544108614) (lf 1153027620231151776)) (node (lf 6778560549) (lf 119859653066816) (lf 6778560549) (lf 6778560549)) (node (lf 2023663) (lf 122610043404330) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 1062958370959122502) (lf 10000343173)) (node (lf 1400995) (lf 1116998268757762112) (lf 1098997066267262996) (lf 1400995)) (node (lf 8191291231262545068174) (lf 136350985945208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 74773166129160) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154255887) (lf 3490135) (lf 134148203995228) (lf 3154255887)) (node (lf 7583834159) (lf 11543904272) (lf 129749620588580) (lf 7583834159)) (node (lf 1098997070630109332) (lf 1080963977670688822) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936101522781798484) (lf 127556167467020) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 107214061027363) (lf 8707809033486695284744) (lf 14295408787)) (node (lf 138001394393259) (lf 9297861658262689251352) (lf 972888582803505212) (lf 138001394393259)) (node (lf 794719) (lf 131953073193006) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 122609640030244) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 1376419) (lf 129756868476940) (lf 33537051025429)) (node (lf 15369674949) (lf 864785696924631068) (lf 1062968273274765392) (lf 15369674949)) (node (lf 15638257863) (lf 1116998268757999680) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 1004417078058942514) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 1044957722653294666) (lf 13355786375)) (node (lf 127005338443943) (lf 1117005970372755534) (lf 118758664650788) (lf 127005338443943)) (node (lf 16174948497) (lf 12483625018) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 909801897895477256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 3514795) (lf 74772964802568) (lf 9346855575561)) (node (lf 133603213598867) (lf 9150368766067990708240) (lf 9002956955159259398182) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 981890283426496576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 846758098034458644) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 927831143100301328) (lf 1062930883167813644) (lf 3691175955)) (node (lf 12953559227) (lf 94568201322520) (lf 1044938474623041596) (lf 12953559227)) (node (lf 942181) (lf 105565330604086) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419772) (lf 134148203995172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87971467575444) (lf 107214867365946) (lf 81370034765844) (lf 87971467575444)) (node (lf 1035945575865442498) (lf 9150368772665060474908) (lf 1062977069904658536) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 14362083414) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293443) (lf 1004418178241675324) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 122610043617348) (lf 155655)) (node (lf 1564827) (lf 864786790262095907) (lf 972880883537641492) (lf 1564827)) (node (lf 8634058124478159274122) (lf 131951865233436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 8855419056655101018196) (lf 15906726091) (lf 15906726091))) (node (node (lf 684626317392527492) (lf 3260743) (lf 1098992666073096272) (lf 684626317392527492)) (node (lf 129205167038635) (lf 6420151563962208682000) (lf 118760409694244) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 113260972736590) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 14965571596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422773267) (lf 3441009) (lf 74772964999176) (lf 3422773267)) (node (lf 16577388711) (lf 119856431841296) (lf 1098971775352143914) (lf 16577388711)) (node (lf 67626072694859) (lf 117659287683158) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554777) (lf 81370236551188) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563877015) (lf 1080971123154092056) (lf 882808885621522444) (lf 14563877015)) (node (lf 1564735) (lf 9298023787849274884120) (lf 118760409890884) (lf 1564735)) (node (lf 1990819) (lf 131953878499386) (lf 1990819) (lf 1990819)) (node (lf 1007711) (lf 122606687322150) (lf 1007711) (lf 1007711)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 936857586962661446) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 1116999922186387510) (lf 9002920916466635718676) (lf 6509830161)) (node (lf 100949364644900102929465414) (lf 9150666010240467468316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 14965792804) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 3293521) (lf 127558315868264) (lf 11476885643)) (node (lf 3154468903) (lf 819747500822282256) (lf 1044949469739221028) (lf 3154468903)) (node (lf 119311307530437) (lf 927837192293302318) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 114362027737100) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 3219847) (lf 7748542312855034740744) (lf 15944596496389)) (node (lf 16711688361) (lf 1116971880478933008) (lf 9003056040948131495986) (lf 16711688361)) (node (lf 68725718605909) (lf 7084387489496965791790) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 107758515421220) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361555) (lf 11544100899) (lf 111056849027084) (lf 10537361555)) (node (lf 614467) (lf 783718704608559132) (lf 118760812544074) (lf 614467)) (node (lf 16443613413) (lf 138551351017536) (lf 16443613413) (lf 16443613413)) (node (lf 1958079) (lf 1062954526829281322) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3244337) (lf 936859779543466058) (lf 1105927)) (node (lf 1315106069256880132) (lf 14631067738) (lf 9003056024455457079316) (lf 1315106069256880132)) (node (lf 1712209) (lf 864786797241565230) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 74773166325768) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3440987) (lf 1062977070374420584) (lf 5301985295)) (node (lf 167133284139054) (lf 981879286431170576) (lf 1099008059235991588) (lf 167133284139054)) (node (lf 1761367) (lf 12483657786) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 129749620613132) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108257235077) (lf 92369916657680) (lf 1098997065461956616) (lf 117108257235077)) (node (lf 7010609527555859234970) (lf 92369178066968) (lf 7748569363040101335100) (lf 7010609527555859234970)) (node (lf 1827035) (lf 8855364992568851546158) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 6174531620) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 119859855032410) (lf 134148203970572) (lf 51129505521677)) (node (lf 1026937276495052932) (lf 963864888726962204) (lf 1098992666073071696) (lf 1026937276495052932)) (node (lf 16577781959) (lf 9298276011418640646208) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 105015306584114) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 1098989372571549770) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 117658683703382) (lf 846774590507466788) (lf 8486322024707362447522)) (node (lf 47834460741651) (lf 1080966176425508922) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584211049) (lf 1004418174752014344) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140957193) (lf 3228003) (lf 6936642379230459625480) (lf 1140957193)) (node (lf 2007219) (lf 819734303461523472) (lf 972880885014036522) (lf 2007219)) (node (lf 9076798001593970114710) (lf 1135012670757371968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 882786897200971796) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 1116999919636250640) (lf 108856349065228) (lf 12282159251)) (node (lf 12685107373) (lf 6862972505321892069400) (lf 972886384317087812) (lf 12685107373)) (node (lf 942187) (lf 9298023804341949300790) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 1004400584578973734) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103364831715476) (lf 1597612) (lf 6936723450620822208532) (lf 103364831715476)) (node (lf 8486466157489704943750) (lf 7084387479601361141788) (lf 9003074085033454960744) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 131956025983066) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178761) (lf 122608163717180) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 1044942878508122180) (lf 1106053)) (node (lf 1564815) (lf 927848737299611694) (lf 7453367392674450538516) (lf 1564815)) (node (lf 15906513093) (lf 8043708243428550230044) (lf 15906513093) (lf 15906513093)) (node (lf 16846250187) (lf 981902372954128470) (lf 16846250187) (lf 16846250187))) (node (node (lf 756688309946753156) (lf 3195211) (lf 115455097012306) (lf 756688309946753156)) (node (lf 6862972516324592599178) (lf 8855121781696298680336) (lf 1098986069003108388) (lf 6862972516324592599178)) (node (lf 1744981) (lf 1135023665605214292) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 93464864047116) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10403094675) (lf 3178869) (lf 7453250292487068925960) (lf 10403094675)) (node (lf 1499289) (lf 138548129792016) (lf 9002857882564526833714) (lf 1499289)) (node (lf 104576584825608357357895706) (lf 1135026964408533082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130777) (lf 1062954525352886292) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563877013) (lf 107213927710748) (lf 1044938474622779404) (lf 14563877013)) (node (lf 516143) (lf 10201333784) (lf 1044942872669552708) (lf 516143)) (node (lf 7852597349) (lf 9298113878533520130106) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 1099000915765919782) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 122610043633734) (lf 2483101701)) (node (lf 12953329821) (lf 981891933633462330) (lf 8707800032884510294036) (lf 12953329821)) (node (lf 114912858300615) (lf 100067102228534) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823917) (lf 122608834625599) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 134154915668084) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 92368641196048) (lf 115454895603748) (lf 131403384971431)) (node (lf 117112149942421) (lf 1116988376643207214) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 115455096930316) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187346) (lf 3506557) (lf 9002920909869565952008) (lf 10182981046451145187346)) (node (lf 67624059232307) (lf 774704908015468568) (lf 972885284268572732) (lf 67624059232307)) (node (lf 53332555767837) (lf 105564793733166) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255266907) (lf 122608834625572) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627475) (lf 95668787241006) (lf 114355383959564) (lf 12550627475)) (node (lf 1663171) (lf 954855490448949276) (lf 1044946171204436042) (lf 1663171)) (node (lf 1892455) (lf 8043735284817523802176) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 882810542271004722) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 118760813355082) (lf 4764803079)) (node (lf 56628540203047) (lf 16107462768) (lf 909818389160312868) (lf 56628540203047)) (node (lf 62128917192721) (lf 1080959579355742254) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 860285394489851912) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3277149) (lf 666607512983797768) (lf 13892722831)) (node (lf 32439284424723) (lf 1135001673762045968) (lf 7674692302657953431590) (lf 32439284424723)) (node (lf 12618104422856248672278) (lf 102266124894266) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 105013292859412) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295474325) (lf 107213927612432) (lf 81366276538380) (lf 14295474325)) (node (lf 9224227823600260169882) (lf 819749700382408728) (lf 8707800054874742849596) (lf 9224227823600260169882)) (node (lf 70925010313249) (lf 8855401021365870575662) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889558125) (lf 127556167467044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569869) (lf 131954482937968) (lf 765693303332306964) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 1116987276057837596) (lf 118761349414994) (lf 12027736550504854511682)) (node (lf 1908841) (lf 131955220676686) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281792) (lf 1062972119552196658) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9739988966106397196292) (lf 3506497) (lf 1004418179583852624) (lf 9739988966106397196292)) (node (lf 11342766217) (lf 119859854442586) (lf 1044932977064558628) (lf 11342766217)) (node (lf 102158438002440724053245970) (lf 105564391342144) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194641) (lf 1044940126038065160) (lf 7584194641) (lf 7584194641))) (node (node (lf 114908697059465) (lf 3178857) (lf 7748299118475156291592) (lf 114908697059465)) (node (lf 1548437) (lf 102264245534736) (lf 8707746001783609655338) (lf 1548437)) (node (lf 136354006221012) (lf 1409120) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577781975) (lf 1004411578487455764) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 94568939978776) (lf 14495809548) (lf 14429905047)) (node (lf 139100906021037) (lf 783709904489005080) (lf 972888583340376132) (lf 139100906021037)) (node (lf 1925349) (lf 138550679928886) (lf 1925349) (lf 1925349)) (node (lf 141304224719037) (lf 1004410480183771174) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221207) (lf 119859855065178) (lf 6936741465019331723284) (lf 221207)) (node (lf 58829174300683) (lf 105563585773596) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621449384) (lf 16643981408) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293449) (lf 891820491177246788) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1062957271447494724) (lf 1597573)) (node (lf 2214830105) (lf 1116988373153112110) (lf 882786896999645204) (lf 2214830105)) (node (lf 15839396042) (lf 8855392004271011168284) (lf 15839396042) (lf 15839396042)) (node (lf 13429788193594314408036) (lf 1117012562409160794) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3342667) (lf 1062964973599031378) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 7084252365015470014480) (lf 1062958370958917668) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 136350717116512) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 107764957872140) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 3342709) (lf 972880882732335112) (lf 14161207443)) (node (lf 16711606441) (lf 954842292282884112) (lf 9002902918560800620594) (lf 16711606441)) (node (lf 1126021967331868874) (lf 1117024660526923888) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712114409) (lf 105014500835364) (lf 16712114409) (lf 16712114409))) (node (node (lf 14563877001) (lf 13087506460) (lf 936856480001851404) (lf 14563877001)) (node (lf 1564847) (lf 9298113859841822457880) (lf 9003074065242245660740) (lf 1564847)) (node (lf 7315693637) (lf 1135009369001033786) (lf 7315693637) (lf 7315693637)) (node (lf 2056439) (lf 909832139498405930) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 1044943978019749958) (lf 4630618117)) (node (lf 319523) (lf 12885450816) (lf 8707809040083765051412) (lf 319523)) (node (lf 131405532717255) (lf 113261241761870) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 14966030399) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094170578948) (lf 3391829) (lf 127558314950748) (lf 1206980094170578948)) (node (lf 1071961176664260750) (lf 783720902826508304) (lf 127557845188644) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 927841590339813430) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867093) (lf 14967046156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876947) (lf 3408255) (lf 8707800026287440527368) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 85772107743256) (lf 9002893916859104002108) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 9150449847353957941294) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 114362027737124) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 105564391079971) (lf 1062964968028782604) (lf 14698373275)) (node (lf 1459212463387459588) (lf 1134999475544096796) (lf 945870277131780176) (lf 1459212463387459588)) (node (lf 7047274535) (lf 963875879816708160) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 909832140035276850) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 111057050501194) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 954876383787122766) (lf 1062940778772611108) (lf 10847144907794593103878)) (node (lf 12396716473473078771728) (lf 100066833203254) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943791) (lf 1004410478170505224) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3408225) (lf 846751500762972168) (lf 13892706439)) (node (lf 16308953267) (lf 95667175669776) (lf 8707745999584586399782) (lf 16308953267)) (node (lf 135804250415303) (lf 12886310976) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 1004393986301149204) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910035) (lf 837759150552727568) (lf 936830091722391564) (lf 1677910035)) (node (lf 68723570860061) (lf 927836091439497240) (lf 118759873019964) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 9150666020136072118318) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329366077) (lf 129755190755364) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 107214062059566) (lf 909808493555646484) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 95667980976156) (lf 9003056058540317540434) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 14227865684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227907) (lf 882808887433527356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188963496839159812) (lf 3195205) (lf 114355585384528) (lf 1188963496839159812)) (node (lf 127554691580040) (lf 131954482479200) (lf 936852081955274788) (lf 127554691580040)) (node (lf 118211795902611) (lf 14228455508) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 1062924286098661384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114358941237384) (lf 3506539) (lf 9002677715489687502856) (lf 114358941237384)) (node (lf 134153036513428) (lf 7822284257551779889168) (lf 8560199070791429079082) (lf 134153036513428)) (node (lf 136354006220952) (lf 963883581498376270) (lf 136354006220952) (lf 136354006220952)) (node (lf 2039929) (lf 936853735786283028) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 783709902542848024) (lf 134148203511820) (lf 18143619751945)) (node (lf 106115557073053) (lf 100065759117336) (lf 972891881875308612) (lf 106115557073053)) (node (lf 1925351) (lf 9298239977124063477814) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131196) (lf 1004413778718703654) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614215221262) (lf 13087637600) (lf 8707628896098669903892) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 864776896805077020) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 138555109113976) (lf 7315742795) (lf 7315742795)) (node (lf 3244301) (lf 909834883244310596) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 945863680263340100) (lf 286725)) (node (lf 1826977) (lf 138550009159804) (lf 7453331363877431509012) (lf 1826977)) (node (lf 15772377291) (lf 117658213859356) (lf 15772377291) (lf 15772377291)) (node (lf 109412288176133265261412394) (lf 1117005965339394126) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 92918464454789) (lf 3162439) (lf 1062963874087403600) (lf 92918464454789)) (node (lf 96218878664843) (lf 5756068777307456864272) (lf 1098981670956531748) (lf 96218878664843)) (node (lf 120410953375891) (lf 16644374648) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419347153) (lf 122605478772748) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422724115) (lf 3309933) (lf 936823494652755976) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 113259361976336) (lf 8707800044979138199594) (lf 11437512784544503480342)) (node (lf 51133398278171) (lf 116559776055380) (lf 51133398278171) (lf 51133398278171)) (node (lf 1693419988264583272) (lf 118760074805268) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84122774184073) (lf 864774695835664408) (lf 118758664650764) (lf 84122774184073)) (node (lf 16980091037) (lf 7600923333064909127704) (lf 8560235113882099269700) (lf 16980091037)) (node (lf 1925315) (lf 9150449853951027707962) (lf 1925315) (lf 1925315)) (node (lf 1056887) (lf 118760074952742) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3490079) (lf 909835989198389318) (lf 1204363)) (node (lf 4362346521) (lf 13087719478) (lf 972888580119150612) (lf 4362346521)) (node (lf 61028331806791) (lf 1080949679992864796) (lf 61028331806791) (lf 61028331806791)) (node (lf 1639378441600868452) (lf 1135043453861691488) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033517067) (lf 3178833) (lf 14496292956) (lf 5033517067)) (node (lf 129754989961386) (lf 9297861653864642740240) (lf 1098989367538040868) (lf 129754989961386)) (node (lf 64327672045589) (lf 837765199745728558) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 122608834625548) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 3506553) (lf 882780299929878536) (lf 1220629)) (node (lf 2039977) (lf 981863890047156240) (lf 118759201931314) (lf 2039977)) (node (lf 53332555817045) (lf 819750796135940142) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712016089) (lf 122607492284452) (lf 16712016089) (lf 16712016089))) (node (node (lf 6107144219) (lf 107212853477404) (lf 1098986069003108364) (lf 6107144219)) (node (lf 1597507) (lf 9298239960631389061144) (lf 1062968272603676742) (lf 1597507)) (node (lf 15906709733) (lf 12885688384) (lf 15906709733) (lf 15906709733)) (node (lf 2023647) (lf 122606955757610) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 1062972120894373958) (lf 13221568645)) (node (lf 1466531) (lf 13826023502) (lf 1044916484390486036) (lf 1466531)) (node (lf 8781650092566125297806) (lf 138550009200764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 666607518017028104) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3539287) (lf 134155384815708) (lf 5301739535)) (node (lf 7583686673) (lf 927836090902626320) (lf 134148203970596) (lf 7583686673)) (node (lf 9002984002601856041108) (lf 1116992774689718326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936103172250566740) (lf 127550328922124) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537345173) (lf 1597475) (lf 9002956938666584981512) (lf 10537345173)) (node (lf 102816351084699) (lf 94569275523096) (lf 909830484996472892) (lf 102816351084699)) (node (lf 778331) (lf 136351119769646) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 14497079332) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069845) (lf 1376323) (lf 134154915053580) (lf 51129237069845)) (node (lf 14295801989) (lf 11544002588) (lf 1098997070293794896) (lf 14295801989)) (node (lf 15638257831) (lf 1135012667535917120) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 1004418177570586674) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 1062960575552520266) (lf 11208351879)) (node (lf 127004935774343) (lf 981901280086278228) (lf 93464662720548) (lf 127004935774343)) (node (lf 131955422773392) (lf 954865386858905658) (lf 131955422773392) (lf 131955422773392)) (node (lf 1974385) (lf 1004413776705437704) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 3539297) (lf 1062924286097981448) (lf 1140973581)) (node (lf 8929061901273685835922) (lf 9297942718657935556624) (lf 9002812842170206535722) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 105564659777600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 846758100181942292) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 963877532305375248) (lf 1098959680723648524) (lf 5838659603)) (node (lf 106115557187757) (lf 1080958478770372632) (lf 1062952873400959036) (lf 106115557187757)) (node (lf 827427) (lf 7896071254737473241142) (lf 827427) (lf 827427)) (node (lf 114852675792889672658288700) (lf 134155384815652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701413228692) (lf 105564660326464) (lf 1044916484390027284) (lf 846764701413228692)) (node (lf 963883583311200390) (lf 9297942725255005323292) (lf 1099008065946943596) (lf 963883583311200390)) (node (lf 136905372803301) (lf 131955757547606) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 118760075132988) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 107764958068804) (lf 155659)) (node (lf 1826971) (lf 864786790463569966) (lf 846758099980615700) (lf 1826971)) (node (lf 14027415749) (lf 136349911810076) (lf 14027415749) (lf 14027415749)) (node (lf 15906726059) (lf 9298140914424935563348) (lf 15906726059) (lf 15906726059))) (node (node (lf 756683911430455428) (lf 3293511) (lf 1099000918584492112) (lf 756683911430455428)) (node (lf 129204227498123) (lf 7084234350616960499728) (lf 107758314094628) (lf 129204227498123)) (node (lf 8929188018558074372242) (lf 1135020367070330958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587536) (lf 105014500835340) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570256915) (lf 3457393) (lf 1044909887320260616) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 9664462864) (lf 7231970451485188653106) (lf 9076653868811560468630)) (node (lf 67626072694811) (lf 1117010366875762774) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130805) (lf 122605479362580) (lf 16712130805) (lf 16712130805))) (node (node (lf 88520954912905) (lf 1116999920173121560) (lf 936852081955274764) (lf 88520954912905)) (node (lf 532543) (lf 113259898847256) (lf 1044953873959944260) (lf 532543)) (node (lf 8929278100447367282850) (lf 136351925076026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 974943) (lf 1062954526560845862) (lf 974943) (lf 974943)))) (node (node (node (lf 1089541) (lf 3227941) (lf 936857580520210502) (lf 1089541)) (node (lf 6510092321) (lf 1135014320695902262) (lf 972891878654083092) (lf 6510092321)) (node (lf 100949364644900102929465358) (lf 9298239962830412316700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484331) (lf 122606687084582) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3342673) (lf 129756869156972) (lf 13624369291)) (node (lf 3154436111) (lf 864783497096069136) (lf 1062963868517138468) (lf 3154436111)) (node (lf 134704738771155) (lf 954858790057574446) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 114355585286156) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 3375485) (lf 972888579313844232) (lf 46731190542357)) (node (lf 1116998272919339160) (lf 1134986279256850448) (lf 9003074055346641010738) (lf 1116998272919339160)) (node (lf 51133398294557) (lf 837765194645454894) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 122608700391460) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361547) (lf 11544101027) (lf 1062960569982205964) (lf 10537361547)) (node (lf 680003) (lf 837761900137103388) (lf 1044953874362597450) (lf 680003)) (node (lf 15906676933) (lf 927847082797678656) (lf 15906676933) (lf 15906676933)) (node (lf 1827007) (lf 1062942977796333610) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1006706695) (lf 3326257) (lf 1004417079669555274) (lf 1006706695)) (node (lf 1315106069256880132) (lf 14631329882) (lf 9003074038853966594068) (lf 1315106069256880132)) (node (lf 62128917192783) (lf 11678318638) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 122604673597448) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 3539291) (lf 1099005867393450088) (lf 9731956875)) (node (lf 167133283991568) (lf 94567664451600) (lf 7231889380094826070054) (lf 167133283991568)) (node (lf 65426781003847) (lf 927843789363068986) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662549) (lf 129757338238988) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295441557) (lf 107213659176976) (lf 1062924286098636808) (lf 14295441557)) (node (lf 9224227824150620029098) (lf 1080956279747117080) (lf 972891881338437692) (lf 9224227824150620029098)) (node (lf 1827031) (lf 9298086850338686091310) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 6376095780) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 11275624544) (lf 1062977062656868364) (lf 33537050976269)) (node (lf 1630279) (lf 981879287236476956) (lf 8707908152260916215888) (lf 1630279)) (node (lf 16577781927) (lf 117661569302606) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 122607492628530) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 1098989367538212938) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 117660831187030) (lf 891810587452260388) (lf 8486285992611741450374)) (node (lf 50033618214931) (lf 1135009371954053178) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695761) (lf 122610043125768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 3260771) (lf 7231790284410349322248) (lf 44531361882121)) (node (lf 12685041813) (lf 8855256889685120040976) (lf 7305793452179133595690) (lf 12685041813)) (node (lf 136903762043093) (lf 13825835086) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130775) (lf 1004410478975811604) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 1134996725959720976) (lf 111055640756236) (lf 14429642899)) (node (lf 12685107357) (lf 7084333434206809341976) (lf 891820484533469252) (lf 12685107357)) (node (lf 876579) (lf 117659958689846) (lf 876579) (lf 876579)) (node (lf 139105067245757) (lf 860290894061338662) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270359) (lf 116559776604244) (lf 7231871355800711905300) (lf 270359)) (node (lf 1663051) (lf 102265050841116) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 136354072559706) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211529) (lf 1044938474623066172) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 1044942872669577284) (lf 1138821)) (node (lf 1826959) (lf 954870335063883822) (lf 7674728321559367811092) (lf 1826959)) (node (lf 129756332376260) (lf 927827291588378652) (lf 129756332376260) (lf 129756332376260)) (node (lf 16846250155) (lf 1117010363385905238) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3244363) (lf 122609640112210) (lf 1138699)) (node (lf 8633913991695816810658) (lf 9297843639466133225488) (lf 118760543928356) (lf 8633913991695816810658)) (node (lf 51132995625029) (lf 119858042503258) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 105015306240012) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3195253) (lf 7748398197666958622728) (lf 12013707411)) (node (lf 2039991) (lf 927820694518611984) (lf 882803389674061874) (lf 2039991)) (node (lf 138003407855819) (lf 131952938975328) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283609) (lf 1062930883168428052) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805780617) (lf 878297595318222876) (lf 1062952873400696844) (lf 10805780617)) (node (lf 1581247) (lf 131951596797976) (lf 1062957271447470148) (lf 1581247)) (node (lf 7047258181) (lf 963872581281824826) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 882810541734133802) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 108864469696582) (lf 4630585349)) (node (lf 10805780625) (lf 1116999922454822970) (lf 9002947938064399990804) (lf 10805780625)) (node (lf 131405666967755) (lf 102266125484090) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980517101) (lf 122609103093823) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 3277139) (lf 134155385634932) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 1080956279210246160) (lf 1062964968028782628) (lf 131403384938639)) (node (lf 134704470319253) (lf 837769597792239670) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 122609640030220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 3539325) (lf 7748569334452799012872) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 6420169582758764707864) (lf 882808887232200764) (lf 32439015923739)) (node (lf 68725987057693) (lf 7822284274044454305838) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 111063492804644) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 107214062026798) (lf 1044949469739221004) (lf 14698111123)) (node (lf 1728707) (lf 981877088213221404) (lf 1098989367538188362) (lf 1728707)) (node (lf 7449944167) (lf 8855392024062220468288) (lf 7449944167) (lf 7449944167)) (node (lf 8658067569) (lf 1004410480989077554) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 118760812568650) (lf 2617368583)) (node (lf 56628540137479) (lf 16107724912) (lf 118758396182564) (lf 56628540137479)) (node (lf 1513271053890756686) (lf 1116988376374771758) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194319) (lf 1004400582565707784) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3342685) (lf 74769206706184) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 6715398548333900709904) (lf 972880884745601062) (lf 11289920813158002606098)) (node (lf 12618104422856248573974) (lf 1080966176693944378) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461525) (lf 81370236092436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 878297594512916496) (lf 846758097832804364) (lf 14295408773)) (node (lf 1548349) (lf 837764098891923480) (lf 9002947960054632546364) (lf 1548349)) (node (lf 12987084341976450695248) (lf 1080959575597514798) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70926889558109) (lf 127550328922148) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85835946946058649289785356) (lf 136352529449080) (lf 801722100888141844) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 1135001674567352348) (lf 1098997070428012626) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 136353267253326) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 1098983324385181746) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188959098322862084) (lf 3522881) (lf 118761215221840) (lf 1188959098322862084)) (node (lf 15637749927) (lf 1117012567442522202) (lf 1062947375842476068) (lf 15637749927)) (node (lf 102158438020455122562727954) (lf 1080969474960392256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8657969257) (lf 1044909887320743944) (lf 8657969257) (lf 8657969257))) (node (node (lf 114909770817673) (lf 3211625) (lf 972858892499451912) (lf 114909770817673)) (node (lf 2007229) (lf 837748701971038224) (lf 7453376411968333201450) (lf 2007229)) (node (lf 119311374647448) (lf 16107536496) (lf 119311374647448) (lf 119311374647448)) (node (lf 16577781943) (lf 909832138022010900) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 94568201084952) (lf 6174310412) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 8855220865286147522584) (lf 909834883042984004) (lf 12953559213)) (node (lf 1990885) (lf 963870382258569270) (lf 1990885) (lf 1990885)) (node (lf 141304224653501) (lf 1004411579695415334) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 221199) (lf 11543511075) (lf 7453250299084138692628) (lf 221199)) (node (lf 12175328519692063694914) (lf 7600923335263932383260) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 16912449632) (lf 1925227) (lf 1925227)) (node (lf 3326217) (lf 891820484734795844) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1062972120760156228) (lf 1138823)) (node (lf 2214830097) (lf 1116999921649516590) (lf 8560172037099036901396) (lf 2214830097)) (node (lf 15839346884) (lf 9298113862040845713436) (lf 15839346884) (lf 15839346884)) (node (lf 13429788193594314408036) (lf 1135026961187078234) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3359055) (lf 1062964968028889170) (lf 5033271307)) (node (lf 130304812884139) (lf 85771570872336) (lf 1098987168514752548) (lf 130304812884139)) (node (lf 46734814781461) (lf 138549740404832) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 107758515421196) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 3252619) (lf 846751502910849032) (lf 12013756563)) (node (lf 1581225) (lf 8855391997673941401616) (lf 9002920932959310135346) (lf 1581225)) (node (lf 999919527894007962) (lf 1135039059036438640) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16712114393) (lf 122606686879780) (lf 16712114393) (lf 16712114393))) (node (node (lf 7969714099905612644488) (lf 927848736091652124) (lf 945863679390810124) (lf 7969714099905612644488)) (node (lf 1581121) (lf 981868288093667352) (lf 909835982554611782) (lf 1581121)) (node (lf 7315693605) (lf 113262583201856) (lf 7315693605) (lf 7315693605)) (node (lf 2056431) (lf 936853737262678058) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 1044943972181205062) (lf 2483200005)) (node (lf 352291) (lf 13087801408) (lf 9002956945263654748180) (lf 352291)) (node (lf 131405532717199) (lf 116559776645204) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 127558314950719) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1206980094371930116) (lf 3359063) (lf 129755190755420) (lf 1206980094371930116)) (node (lf 1071961176664227982) (lf 819749699845537808) (lf 129756868476964) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 954863188104085558) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 12818546700) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108257235091) (lf 3441023) (lf 9002947931467330224136) (lf 117108257235091)) (node (lf 94905178124558541550600218) (lf 8043483061248158040088) (lf 972886383780216892) (lf 94905178124558541550600218)) (node (lf 12839492374438441861148) (lf 9298023799943902789678) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 114355585286180) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 105564391891008) (lf 1098993765584617484) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 783720903631814684) (lf 8560235120479169036368) (lf 1459221259480481796)) (node (lf 6912794663) (lf 8855401031261475225664) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 1004413779524010034) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 122609103241290) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 963883583041880142) (lf 1098969576328445988) (lf 10847144912192639614982)) (node (lf 16174948559) (lf 1080963977402253366) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 891817738707189768) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3440993) (lf 909801896485683208) (lf 13892968591)) (node (lf 12550824083) (lf 7822203192758487072784) (lf 9002893904764476096550) (lf 12550824083)) (node (lf 119311441649815) (lf 927847087897952320) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513108) (lf 1004396185324437524) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677910023) (lf 864780748316999696) (lf 945837291111350284) (lf 1677910023)) (node (lf 68723839311901) (lf 954857689203769368) (lf 1044953873423073340) (lf 68723839311901)) (node (lf 12987084341976450596896) (lf 9298239972726016966702) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727329235005) (lf 129749620613156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186389) (lf 100067102187574) (lf 936830091722522644) (lf 103914386186389)) (node (lf 127008023109831) (lf 7600842270470639566876) (lf 127557845188700) (lf 127008023109831)) (node (lf 1621357445551800420) (lf 131955623329876) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3252619) (lf 1004410481660166204) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 122609505894480) (lf 84122371432583)) (node (lf 1400875) (lf 136352529055840) (lf 118759872757796) (lf 1400875)) (node (lf 133605361361107) (lf 14362673238) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107217) (lf 1062972116733624328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114359947894926) (lf 3178861) (lf 747672307484622856) (lf 114359947894926)) (node (lf 1499191) (lf 7896071233846752313360) (lf 8707773023381373927466) (lf 1499191)) (node (lf 136354006204568) (lf 113261241172046) (lf 136354006204568) (lf 136354006204568)) (node (lf 66528440393833) (lf 936830092729516052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261025489527685140) (lf 878297595049787416) (lf 945847186716147724) (lf 1261025489527685140)) (node (lf 139101174472877) (lf 7084387477402337886232) (lf 8707800059272789360708) (lf 139101174472877)) (node (lf 1990887) (lf 105565599039546) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975676) (lf 936853736994242598) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319067) (lf 131952939393136) (lf 9002776801278559600660) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 9150449837458353291292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 8043735292514105196622) (lf 7315742763) (lf 7315742763)) (node (lf 3260685) (lf 1004413780731969604) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p36215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1534290451f8a9a147a291c54d0a450fb61d983eca9df0edca7754d9848a53621c0c235070151162a7944480d7090c035553582fe54ce46f8813924a204a15ec26b04e2172c15e55318572036c069808a9047208c0fe552f80820f02a96c139297a0f02a95c85d118b2394462485b924a216aa94c6590d19549e142834caa4b08dc08055238d860f04a81c883123553fe0839502a3df47bca7f5521846a0e92a8fc80d12350fb603685d107d9547606d80d700590f061d483c0a93315143e3855aa5b31f1c29a812f2a0a5264a8c51f1a3e2128424e921aa3e348e42549382a3df47bc8f884a925b147be250849d23dd546e1ce80d30e2154661108359034a076aa8bc4a127094e1e25484a1270d54560dd88c1819e0862235c7bf0a92544423588c9119624ec49988db1182156c0f784d4aa27169c2f8481f90f2207aa88c1a90e6e11ac289550f8e7e0d3aa74d4e92516476c24d928e8abf15142af43cd808e0f32a86c54f09e9542e2e385f0aa131954329858eaa0f237c491c925124554162a282230a6a156a88fd11f2a0a074c0ea90d4aa0b43e40e790e4a23f43b486e81d1223d4f6e9259399093e4f6aa81c3a9008204dca5e83c099b333645ea5501835e078aa7fd1f325ca127c96f54fd876a18642c74cd999d60d6466c435187320d42423c86d108d53ee08c8490a9f30074012808aa9ef173ca7854f5a566125c94654f38a9e13e2a78c06304e153be2a6854f0915173e2e785cb0f6153b6142834e85af090416b4d3d858e34f2247c3b70232123aa75c73f06a153a6a7491e1092e4792a74c4a5093e4ad2a45c7cb2915539e1db848ea9cb23e43fac8d90fe9538e0228193012153861d985c507d1537e12185c704d90d4e1cc8352a9bb0e6439f8352a9b706c40f454d98c3202c414d54d7846603fa15fc39d057d53562cb85e0a9a70aeca68c6610cba163a1dec3a90779533e2cb83c0a99b351c6d582c31625532e42087f8a99305ac27454c7807a0f0aa62c1ff0412067a141c23f014e0a0a1e1c59d0785220e46c8882a987042401f84a1288e5306a1e8136901b236440654bf87520744a269485297b2214407c86d101d450e8a184a70936451a8a1d14309424542a5dc57d0afe1d2aa02c5d1280952e606980fe87030e04a5bc7cd074952d63dd83a0a96715143e184550ab952c611c83a4a95f0ea42ce83bea95b0274481541b8b36506aa55c59f0bfe08fc04e8251050252a6420882aa94f1ce43e487b0a94b1c4c39187b090a3029c14041039256214207ec103040603f2a51d4a30b46167c9ce54a3a526166c94a54a18246124a182c3930609527e3f7887ca93b00dc1df549b86125012a4cc8dd103724cc40d47398e761ce42c7426f848609baa02c2432809525e11c8102a92b069c28a44478aa2037c22354938e8211fc290549181a603f2a47c87511c72394471548d87321d1ca45c6530f6152262a683990e921ec2a43c0d303db08e407c41eb83d607fc0f654658ae2519431254858952041c09c424f8b32093aa41c5bf00ba0f6aa40c0ad0b0616042be829d036a00b2a3fd3fb28fb01dca3dc82d0fdf24b43f754798cb21a42a3bc05528eb05e403c54738e7e1ec2a38c7cb0ef551bea2c882ea8db22fc49d8810a8d71d6c3124903806203bc05c47df8fbe240c31054698fb221eaa33c5790ae60fa2a32c8ff125623a2a28d451105d518e3ad84a70d895186071808c84a308ec01d8250a8bf17f4310545d838204e2405c75d0c451f8e44087e3101604e2a2dc87f28b3247c48154578ce2177aa2ac8ff0c41514e3f189190d89224e449892b10f551463ef8903289f19c4310424d912624ac415418f807a08fc2d2824c830f063c0c38218a89b168402084a90785512e341867d0f61512625081090271511e2d18250a88b1be40ba84e8a887088c0fe855b104224ec46d5441875e1a6c0848476a87f04e4a1ec8312877242c4055439912624ac3fc543783a202faa1ac1630dc6060ca19c709286320544728926a85f117ca16c6570d211c4632c82be8d2b0e4c0b086e5060e1c2442c893b1241025639e85208127025400a80928c4f1c4439087b080d7171c13b830b00d609c2311c6270ac6188a347c68f0f2e1a52a15c5fd0c4950a63a3834ea84f15a42ef5425822a044c10c44478cc6111aa11c39d05791e162a8866308951e0e3c187930f0950660048003283120fe2a884468fd71fac41f488f91b2223a443c92b11251f663ec8886a843001c00085bd04b921064958840a83f222444a541d800e000c2ff8280a8371d7431248f782d6086245bc7e3116d1f6e3ed88f690ab1f8c42a48898fb62222a0cc5fd07f5214e44b891f116920e641c892d10a5505e3f38844a82b1894a09c893125623faa08c92d1071226e2d485ab25290ae61ce82b88fcf1f9c44d540f907224b4421540d8976502a41bc92b106d502e1d883cca81308cc0f2417182de05cc016416d82e205b401643a5872e0e92a03c6910b4e1a4aa02c06d04e10da61b482350749500e430893b125d5006040808700594ffe100820903d14ff6101820b03d14fee11d824ca7f31e6c3c981b106a14fde33a867926d54fd6033806b04312b9616282c915c94fce3cc8793037a14829f8d3f127e600c401a9154a7e74fc4875803b21a94fc60198039007e435a9f7c22f0741) (ReplayFast.packedGroup 6 0x57be06780feabdb06f41a855eb9186237a465c8cb11b957a640e8874abcf561c1e055af8f9618e4a3c55abab5e0a141d281ff040656aaaf2c8bf11b6157aaf1c4ed09ca05ac27f55e18fa652c2aefc1ad035e5002aeec15f02ba0b5c42a87e0ab4b0694ad255db835a06bc01655a586ba5692aecc161030552de11c94b6abaf06cc0f455d58abe574ea998184aba31e543ce8780ab9f200c48455cd8de21ec2ae5c74306a2572635787b0ab8f08d4ae2c7d30749570e2f095c18fb620b2adfc87511c6157aad6c1b12b5956f601e80bcab77019404655b98c2e0a72adbc74706a556d610f95b12b670d7432755b18a6e1ee42ae55af850a1e4c3cb8353041655e2ad6c2852b5755e4ad4c79f06a5569e0d295a58e660cfaad1c60f052d56862d8940a91ef153c47b559f8fa61a4aacec90b10e1566e47788c309ad554606081f72aa1566630d841eab2f157ca998182a9ef054c0f254b38f8653dca5955958fb62402ac9c07104a609f2ac8c2b9057e197414d558f8b4a5636021958b877656269fd9587906a2212aa1c3a12a86060aac2c0cd0861560e3a48524ab0304bc0bf544782d2135a373c63b0d1d193e39981a5072214dc3dc82230a8a236c46e88611036242c19f833d03b607743b48767288e02742ff869d020e188447f8841020620a414082d70dce193c476557f811255f611b80f8aaf7034cabcc2852845207e40f8936aaef0a74152557584fe0a92ab9c2030422067aab8c06304dd55bea7b855caadb058c0c1556b8b8a110aab4c1b30a45559e250937a8a2b069c29887310a2955960588418aac7100429155618b3e54e4aafd46f0c495576118814903c9556e06a80feaab31004aabc1bd0e92148aaaac12f03b5554e3d284eaaaa30cfc13f9422aa9f088c2ae554d81a6508a36bc63d0dae1deaaa5d48f0ab955262d485f0aa8f190c21055458e7a148a489c8771225550e40a8874aa83530c047553f8cb2508aa93c6632845548e2e394f0aa2b16ac2e285f0aa2322dc44054f78ed253b648588dca9a70064a734847908e209aa67c8ed11b5530e02f8061043152fe0fe88f0a96b195c224549d8b42548aa4ac73111c9522e3dc94858a6e54f2a35c6590575518e43488e6a88f1d9c2cd8768a8871514a2142bd84860af2235c6e308d550de1ce94d2a7df090ca7b4943a3e24e4a2adc7bf0ab5250601c9436927f166ca31493d8b3651aa49dc3992a4d24e62a695149267151ca884931806e533a39dc73b291524b61ce94ec92570e3ca5a49258476530a1e1c3a90785247e1d4949c92330104a5f48518c0a2142488c7d30d2123962a3949491b300fca23424f8476093a451c0412909092611d8248850308fc14043ff875a0ffa2aec5450ab90f561d583d487b70eac1ed430787260c1a12fc23d04bd096e11e825a84bb08f412e4259847a09621fdc3ad07f5092e11d824a85b3090416c4879871e4fba1d0c38f07410efe1d483be87770ea41dd4475875e11d21ebc3ab07ad0f661d583d887bb0eac1ee4471875e11c2239c3af08e514562a38514885f152c217482190f2208243bc87910ed21a643c886890bf21e442f481790f2205a0fec8e503f92076472881c90db2394451481591ca2052009c86d0025213e436884e906b21b441a480390da200a3fbc86d0fed215e43688568fcb23643f248ad91b222b2400c8d9100122e646c88b8921f244448748a192222282461c9251185242e4998930919724cc46548bd926622f2431c93310c523b649d88ec8fd324ec3f448c99276232245fc93b117d227e49d889e90c324ec43048599276216247ec90b1231235648588d490d7242c43548d3923e234a455c91f1155225e48f8896909b247c42647fd923e1ff2454c92d1151212e496884a905324ac41447d792561f5a458c92b11611e464a1879091e724f43c848f192821e42477c93f0f2123b649c87908c0f23f4303457191de15c2475c8ed0ae123a64758570905323a42b8482791e615c2412c8f10ae107f641381fc904320a40fe4819904a07f23f4c82103f906ae40c81aa80271fa400947e58fca004a3f0c7e100251f763ee80128faf1f5c009433d87220cf219fc391067d144e2a3851289a7152426944d58a92135226bc54909ad10ce2a58432885b152c21644318a9610c21fcc3ad07f10ff61d683fc87ef0eb41fb4477875e11daa9ec5450ab5155e2a285568ab315142ac5499845e5262a87c3992a1d0f361d883cc812b153404a54f1848653c2a64c54f299153f612294fca9d70e64a7554fb876e53eaa4dc5d1293552ce11694b285071814141553b847252e2a50c6b5294151361d4944caa73167c128546780ca519aa41c3ab2905524e2a694928e230e7438855378b565032a14c39928510aee1ce82ba85830e74160444b8aa2112a14ac24505290a661228298852f091414b451d8a9a1472206c3b5081911162a884448887154422144498aa21122187c39b061d122e1db848a86ab0e641aa434f87320d3a1a6c399069909c6121827084db090c1364273848609ca14dc2450535124e1db8492891b0edc246426b848609aa1f5c3b307d513b62a784ec89d7153c27544e98a9e13a21b4c39906d10b9e12382e6853b091414e43e987660fa21f2c3b307c90f9e1d983e689230edc24844e58a9e1392273c54f09cd14962a685248a43)) (q (ReplayFast.packedGroup 6 0x22e44194f718f5a1e6c2268693042a11247628ea31d52109433c8b189edf0e6c1ce8f1d8ba201b41394edb8afa007c1394e8f9e3a3b6c01d8e8e9db75b847bf96c51ee23dbc7c784131d1e3de404f8edb106620047b4c0f101713b6e7b496c71db53dbe74796b91e3a167c7c58f691db654e441794590c4a24f43b08f6eadc35b147b88f8b1e3a3a3c01d96e1105620cc41788871002516420a840f1f1e3de42cf96b92856027cb1e80bcadc33c7474796c51ee254e420a8f8ead8b3e2c7b48edb2dc2128cb6256e1ab1e3c727c9c83527f53dbe7b782fb1f255b462d296cf80865b72b66c09f2dad0f562dd83d49ed35b3c7b48f93094e3e2a7b4d6cd1e3a00fc7b48f8b2dc220cc40696d102615b8e26c8f8780ca0faa7c1c0a70c0a0ff27b4cf691f0d3dae04f80bc9ed30bdc7b782ed1ed65b3c09784951e3a1e8c3cd871f2cfa20c44358f8b094a126c7b88f830b621aa436f874d0f020d841998f690c865afab67cf8b1e3a08ecb718f9311b23c74b66803f10662034b6756e3ad9a3c7401f96e110662034b688138adc359f478e56df90664feab68c1d32da15b769fd883311060efab6dc09701795b6642e881502fd5b5e419880101795b56102820d03c95b4e35486deada30bdc7b756cf8272074474756cd8212041c7c18f6b2d970e641cd96c982461ad41735537809254dab5cc5ff2d723da230fd4590c3d5b1e78e93fb0b465b1617c8f92ad870924b60d6b701715afe1cc839d2b455af62c9944ead77027405e56b987320e742fb85fd053a02c47bc56b78ffa20baaf8c0492be15ad62d5940a8bbb20b43ed882f28b2166433885dcad6700fcb58c137287a093a2eec6210ad21772b57c5bb2d5b01541ed56ab807e5aa609b96a7a87a4feab52c5bb29a95a8e26c848ead431a8c0888474ad3f16c425c83ccabe316c4af8569da7f61b0cb4dc8fd10615a6625f96978092502ab4ac5b107995a4e34e86c2aa5754ac26b56918b560f32b47c39b073a5a36031826aa96b118ca5a568b87221ccc47656898406082c0f1568790b221bab42d6852d0e374c2298b0ead0f11542278b06ad0b2c446ea84511be55a0e2bf83e92b915a0612282430575572624484ec8d671accae4567f8e661da2b01c02d2a3a580ab3ec03f049159eea1182bf051209942c75679840620fab3bc7950f4a1a32b0fc22d018e587c2af5675846607a2b39d47b27f559c6029803700f2527c1de566f837a1d2429056198f725862b36c0cf01a200b2b35c1af035a59a6042807f0059599e0d28733067953761ba94dcaccb1bdc187566386fa0e92b30c6e902d20c1a1b4c2bf2b221e5c1b4565f86ba335ab2ec1630dc61352b29c2d30d720bf2b27c537192959362d283c0ac8f157c5c0885f90be239ab20c2df06a158ce298852f1c21363e6fa96331bf1301e2278c0c96870c7c5a14b8388c20fa25c0c1610dca0c1a5a1cc832a76521cb2387d101a61e5c15f80630f321e5411c964100e21134b1f8397168604741d1832106220244a789405002e0114b2785730afa15fc5c095792ca52e06226829b05ce0aa417e861b0dbe12bc5c184eb08f2056c5c096431b1e303c6fe835d180d2e065c98b3d17022e6439882230a5659725c1cc07170649048e081cf17652e0e5c193f383a607548b04de98dc6595c49388e3118a157c0f784d497072cf45c1964d181d301e8c8920d26ba07445d94b43aa761184a43964701a608e4b1f832116852ea65d08d150a562f5a5d0c5290a6e2f3a5c1cc070a6e37a25bec17509d92d0eb208797057e018c048964f0032005cb2587d10fa6094c3cc87930f6601c4226839707460c44a7885730afa4fcc30d84110c8a56ac28e81bf0432056cacb8b4311be157c2ab8223167e2d162948b449687216c5be83070f161b945d08b8316862ea4111965d86ba55ba9f9c2a90536107c9f9840cacb71cc4ab756598452060ab2bc6e30e0959560b081631981594e67c8b5b197659460b09642ac9f01141bc81ea824306b40f1411d8242047410c564d82c6590ab25c047012159260f494db035e0a6ab23c23901a6521cb2083a506ca0ddc19083112c8e0afc03194f10afa0a6c00b8090ac8f034c15a95912c8b005c00f8090ac871efcacbc2292b2d366639987311b315906a1182b90cc20c7c18894f0ac7f0deca5b563d8a620ff2b1dc1b106de078ab1cc39903620862b1bc1b106a558d65898df908a6375a5d0cba90a522e82a7bd4f72c3a00b2b19c44f1bad58c633180df0891583e0b4960eac5f0784a1245f590c621c22f9c60f053105362f985730be904fe09f814d005958b623c84e8ac57014c12f56118cc65842b14c2b904220c3ab13c617053558960c19623902a2172b10c0450119587e21788a191422382b0ec1ad02860792b0dc53304525866a9e94ed0ecd585e42f8790aadf1ee4ab75615aa3a0afab09c3b7076a147aaa8c6472aa1584606f82beac1f1ba4182560d881206ec291560b8802582a452c8211149582e3c987972c13148cb03c20b107d58162cb83be903f207c3b35603850e508ab00c20b0a4557fe2e8806d07d556ae1b395aaaa4f037ca9355fd8172200c44248458fca2112afdc7db10f9572e1cc95caabf34d8c90684a9266957dea76953cabeb17341f555638e7a558aaf9c6390d21574e111812f2ba65412af8c4bf2815) (q (ReplayFast.packedGroup 6 0x39a403182730afe045c7568efd2d753a8e47d8d4d210e002472585991d1e092c41587d91cea20b43ed883311061fd44208f6f205a16ec72f823b00aa3c842ef80772002104c16388512095353672f88fb0012392c2cc8ea31a9a00d49fd882b106620b43ec87f50fb63e6a6a6c8fb0012392c2cc8d4d007e39ec73a8f63112139ee1c68e8f07360e747e98e7b1e2a018c08b857f04e5353672588fb1cbe3a8c00485991a9a4fea751c0091c9616647478f6f2086092c4158833105a1f6440087db1cea3a8cb758f249d473a3c7b78ea301de5bba72fc0091c9616647478f6f1cbe01c401a93fb105620cc41687d90fea20043ed8ec51f3656547514f9b8b7601542ef807708a60f62762c009006a3a3c7b7902d00aa01dc0768eac9cbf0e34747839907360e7472a8e5f1f523f047348ec51f3d397e72a838d1d1e3dbc1cc839b073a3ee472f8ec51f3539561c68e8f07320e6c1ce857d0b0a09cc010806305ce39527d4c0091c9616641258d4d905a1f6c6a64f5d871a3a3c1cc839b073a3f4c7d68e7b1d8b0a7403180272d7123ee0048e4b0b323a3c7b78f5d2dd23b147d485ff11f63e6a7d4ce4b0cde00242cc8fa89d8b3d74b748f9f0bfe3b127aec0091c9616647478f6f1eba40b4813866f0bfa3ea61258f71a8de18827aec0091c9616647ae88fb9ca623ec7b1c83504953d7682585fd1d8b392c004859928a2092a1c6cec50012392c2cc8e8f1ede0e349fd8f5d105e5164b5e85ff0bfa3e6cb7490269ebb392c2dd838d1d8a00242cc93fb105a1f6ca2b4e538b7619bc2ef4b1987fa02f4298942a871b2c647658e8f1ede410c1c68ec50012392c2cc94df0f5a08543cd868d27f620cc41688010fb63534843840f0896419c04f8db18172038c2334d4d8b763c9258cc38d1c96537c7478f6f0f5a08543cd8205073a0e5c20a8413089203fc3498b191d463ab47548f710cf210946d882c31a992c6674796f10f5a537c3cd838d082a1a4c10a820501fe104c76280091c9616647478f6f07320e7458c80ed27f620cc40096ef0172394c04b97049ca73b140048e4b0b323a3c7b78e931f36394c7cf805501de51fa719c07729ca177a1c6cec50012392c2cc823b1d1e3dbc1c68f5d00e24fec4158833105a1f643fa88830fb63c847198ff51d3a398c1d585bb2dee5c341ed80770bc208940b187d701ca04340888821118e59727aecec51e630024725859927f63b140048e4b0b3220cc44183bf1d1e5bc472c4f258cf2177a762c009006a00ec7628e8e9ceb002401d80431d3a3a3c7258009006a5bac01d80011ede10542098ea31d5a39d47544e43801200d401d8e429d8b5bc47214e75884a0f62725ce8f2de2537c73a8ec51c96432479285631e613c96a6f8ec51c9643240048e75006a3c942fb8f5d1f5218148308413202a4fecac38f209ebb002401a8399073a0a7404b8f5581da5b049fd4f31a9be3a3c7b7903d00aa1584b7f8415082642048308425013e507c1ec4f25a9be392c8648ec5001239d401a93fb29be3a3c7b7903d105620cc44388831e42405420a841321024184212809f07f53c860048035077d392ea6f8ec5001239d401a859f1c963c84830809f1e4a20ac419882f110e2004a2c83fd017a189429890b89e4b54e40044f21a9be0024762859f1cea00d4b748fa927f6027441988011dab03b405c4e4b8bfe17f47d496e920c10026a6f8f551e6200242ff85fd2e2100267478e4b07360e7403182730afe3c8474480391daa045c792803d1e5615cc79880712dd6164c00480072d7a23fc414869d079a12fc7b14e4b9e42392c0188e889e633c847ae8e8f1ede3cc4a6f8f550f5a08543cd82051d1200f4b8e8f2aab2b3a3c7b78e5f1f3603b4b7480b9013e409a79bc5bb0bbd3c86b8594df0f5a1e6c1ce83971eaa3a247ae85931e6e3c842ff82a50d1a19c46598ce90c420b0cb8f89069e6f537c7aa867129be3d547478f6f1e625ba479b85fd0b2616ec2ef95950c415c863fc888707f55c7e40096ee9cc7396402a8ff4963308543d684491cbe39a4731867901e2109458c570bae16537c7478f6f0f5a08543cd82051eaa3cc47958e892e3b105420984491e7a3cdc212869301fe19e40788b18a83f507c1fd571b90025aeab85ce8f2de25c2a69ac2c7059234d25b7c2c705922dbab8ccc710586313ab85c3b929be3a3c7b796ff1e62392c02a891f110a1fdcb858076a9bf3a3c1cd839d04ee537ab8bc6a929cd5c562d484b928155c4e1cc839d2e0d5c4679096e91e6d5c3e38d85ecae1b027404f8f972dd23feab85c0ed1d115c2601b83c1293e01dab83c2a905425c16307829cae071a142f64edb87320e6c1ce82971db60a52b80c7f52ded5bfeb7f85990b2e3caab7fd0150b4a3d52b7ecc33058630e208bc3990736045c17356fb808a064c04656f9a86205fa69bc2c9058e34daa7fc4a929fd5bce02196f327f55bde02a8078adeb03b403b56f3905a1f6cb5256f184ea5a3ab77c09d01715bb63ed85deadd73dbc1cd839d0b6a16ec13980631cbd5ba61cc839d2dcf1864058829cadcb23144784f799ef211d2b70c035049d5b1e48a893ead8b57042ef507b901a04e277ed07b03a23bf2778cea31de2074481b56b984e615fc17356b18d3611d2ae1c5992b86093a7c7c5a327f53e2e2a580cd03f93dfe08396b09ef3) (ReplayFast.packedGroup 6 0x124a0584bb21595c7625a9472ae2312b41e6454180720744253813a8267150484d81332dbf3c4ca3984b121595ae631d968482673b242a7854d076a150484d94a11fa2154409990cd0c1a104c2069019217a009c48c84930d52433a099cec9007242147d5809d0a9e15341da8541213652847e881070bfe42f40e880bd0ffe200ca1d8909026624f424a9587219d15062a08ec89c23153460f8e0f0a5638422a0cf5900765ae4866859f210a3eac2a0958990025b7a842c54d0aa239e605886190819150601d85411e265ae486696ef2b124064b888e7901de103c8425711973a064c8565589875e562424b90bcab1300ec2cf9589298d5ae62a68551082218342099085081a406485e8097007a125c1de888510063da22a0c109007215048668413203242f424f880983a204cca1d88810779150601c8109024e5c4485696b920325c7486784a10266202446990cf0c361eac3cc8207041e154485e81e50eb6150420790852e3f1a2c5a2571d824e085c103820f09725a5473c840f217a079484280fb093603bc55056b9807204241d7849f2d72531ab88c1d121795c2e0208f2128995c1626884cf085610a4a5f57038a9e13dab7ad4732135567606480cb0fad2e8e4918708973b2e7485e854d17462cfc103820f2b3a0be40f3559d85ee2e727f8d59d0ec92e76b7a8f13219e42f42a68ba3167e055417a94731fe2426c3af849917395bd686790bd0a9a2e8c59f81c1040e083c09381e705d23f447ac8107007e168cb53d6a702615bc62a7854d29bd547e2a7854d0aa20f941f3857d003e10325d1d0bd0f421e645d1951f2de21dfaa8fc74d05d21de417a8fd1219e3c4c7ac81070d3a129c2d1803f026e2e96a8f86c497471e843cc8b9f8f020bdc3bd4b3f967e2e945cf853717452e96295853117495bc62a786db0da213e48564f219e422212b75d4df09915b8e31b8466adbb03e423356b9a97a04ca5c8c4650d251ff65c8854f064a31fa3eec7fd0fb959362a78de49723153c5c8562b8c761a32acac0630121557e08c8492a8e7153c2a6955ea8a35144a398ec8ab0f1aa4a77555f82321232a6fc3b7294151ce2cb83bf110a20d49fd8e8c9d233a9c1f68e90a8a3010c746543f80ca0f9aa0fc5972b191dae3dc876aa82b307c864c529183142fe3a481bd06a542e61af835d16fd42762fe87df8b3a1f7a350c6a10e660b622adc5450a661af42ad95070e09301e1b894ea968b301c6014b3f967e2d145a0508789660f32840c7cb28e541b6afd85dea0cf017412e50618ada11da82dc69f0d460cf2825c13928761ffa821d43f2a7140f649e890511fa1a6c49f5037906a54e2816c475001a0f6a7c9c605013a0ff47c9889ca04f1cf428e4fd3839e3f36a1f93fa9ca7164c7298fc1ab824fea1c4c38905513ef615282a906da0a727dcc09f01713eb627f8fa90f9e1ec27d4c4ff0dde13da7cfc5bd00a609727b7c09f1edd3e6e2dd805507b13dbe2fe83fa9ec716f4b154f5d8b761782765cecb27f53cc645d8f21901e04da78ac6d90ef93bf637c8b7c9def027c2fe941507f53bc614581b906993b2ea08882c9d8b010cb264ebf8f820e8474187049c87168c34e93fb05ae040c415425b9c8620ac9fd85650ac20b5c41c825a9c8720dc0818e4299b7336c7cb4eb3aabe4fea754c1111d513ab602193fa9d531a8c23b4ea39f1623c2744ce892da23a72731c1d31cc53a5e19284fe9d27169402183be9d1f17fc3124e8390ee24a273dc8fd1209209e16c8857104d398e1568bd899b70ab400440a186be336a02bc23d0142015c0094e5f8aea39562c286de8fd71fac4424e4b8b8a5b8a721c25b0ad60b5a6a6c83704b92c66361951f027123ee2ff86208fbf0f04a2d8620871b169cb814117864a0232004c0091c9616643ef8035022e0e34127883311063c8474e438d822e00243ef803500e2392c2cc8e8f1ede093c41987f511063c8473196f4822f00243ef803511f60e347258599082a103c08b8fd31d2e3ef47e685fd013e4fec4158833105e221c40094591631045e47d840f082a00243ef80351c9608ec7478f6f07320e6c1ce96cb049e20ac41988871002395408b82e7020a009c01082730afa0a747218d4d075a027c3f280bd00aa3bc26a6c00911f6105420796cb0fbe00d47258e8f049e20ac4438399073639541738027073a0084139857d053a390c08b883310023e7482d8d4d1ded395600487df006a392c747824f105e516441588872d9623ec207841507320e6c1ce857f0d2e16143558273003e0a747218e5f1caa3e7482d906d1ceb17fc49e4e5fa13a419c85f8fad013e181472f4e55801220bca2c8833100220ac44387df006a392c2cc823b1d1e3dbc1d685fd013e0ff43128829017a14c42dd90369c873b2c7598ea91d7e3a4c2fe80a71cbd1f7e747839b073a1f7c72a8e75022e15fc13980631c8539d6004803b007e3a0a734c09f1cbf140c1fe4e559caa3a3c0048e4b049e20b43ed96eb0b32515a72ac8fb1e6210540048e4b049e20cc4008e551eba39ec76590bf1a9b0744b5d47df871a002472585991a9a1f7cb6e8fb48fbf35341c688fb0012392c2cc8415081e4fec7e98fbd105e19c42fe87de9a9b0e34004803b1d2d23ee47d838d0012392c2cc8e8f07360e7472f8d4d210e3f04125882b10661f644008e751d46)))) (q (q (ReplayFast.packedGroup 6 0x125c01e81330b2e0f0444088fd0d8606541e847e78d86064c1e8c54f07a11d5e2a78fff0eae1bf483540118a060eb473488990fce22dc412801108ed38c62a785510b7a16ec48bcf7507da3fe23abd0252e4e402424c869b0266165471885431e5e08ec3ab85690d86245c3ed85e08eaf1264281869b0b2a0eb473488990fce23f445b88250d7e11c423b85b70b7216ec3a8875702ce566a3f0c3ad174a04443f04fe59fca4032285c50b0a1252fa7f2c4b70bb604cc2cb803d1fca0f044428835049e3d2a84dc54f0aa23e241f69034a07b01140c8901984ea56527f2c4a3216d36c62a785511f2a0fb48244c198a9e1534aaf45db8bb6425cb9390a88bb712dc7f28133218e40f480c90130b2a12541e0887d0fb62214401909b0dfa417c04f85510832176c3338db08bb730642ed509b896e3f9480c84690982153c835c19509f940f601e9013203312ec8544fe5a1523f460ca97029f270124774c5af281530662a785510b7a16ec3f1cf8d07da40ea25bc133096e3ba47e887e32026165c01e83bf110a20d49fd8f508fc71f8c04f841f183240647f28497201a41947c98e5d006240f2832c54f032613da81ec09f017a125c3fc8801110e20cc734856327f63cba7f2d5872012165c01e8f931fc9406604f95870a0614bc8048597007a3f9605e8803110a0efa60cc41f0fc6027cac38c190a0640242cb803d0782221440180bd038207542988fe50ef238427dfc60f0c8930662a68207041e3efc81e8c189f7f3efc20f47e3ab0e414c82f8fff0b2e00f424b83c110f622c4acc90191d521f8a80cd05f2b0e414c24b906b20323772303c42f10da181a80cd05f040e083c294852b2032307c81ec2fb03d14066103820f0c861de40f48bca9fa316c4b4b4dff8a06085c103854d0aa237fc7059079084a114481a941916353efe2a68f931c16341429b86431c1d3e4e2a685350a7234443218e1e9dd3561c103820f1e1e3bec0f28f050a0615347748d05179e14d46884ee98a063ba478c85930bfa39a444388ff289d3ba67df81d51dd23b642cc8f929f7f153460c8c210a66190c61244b7826612dc7878fbf1df53e4e01d829f1f263b7a7dfc09f092a3efc4588ed90b3200ec75688331002220c05e83c103aa3bbc77484b305e23c145d28ee29f7f20ac76c8ead8b3209425d2c5031d511f8e1798fbe896f12dc25f849502661f8c7978f511e8a3cec2cb803d0782140c43d88b11d520bcc79347e38266125425f84bd201a00ec2cc83c10b32221441a8eac838f1f8c1de4133838e2e9485681330a9e05e436a84fc9f571c0c49188ee9e2737942278de69d9301742df83d8974b04cc0bc854f09ee42b2467c69b174a51220e3c1c72032433c8568ec9026605e42a78207041e153427b84ad097642f484d8f1303ca074446790651eb3140c60448cf826605e42a784f709763c4c256909b119e42f271fc54d0aa210942818c14919f42142098fab219a17fc81e48cd8eb62c823f0c8b70fc1071e86781c7092a5bd20e3c1c700863d62434c2290f7e54f42a0d5070e11071e86785410d36071c2d083c1110223f444288030d8a42f42a685510a0614c43ad9065219a183420696db1d9115060e390cf0b420f0444088fd10f6040c44281331c7e153c2a1854d21360edca508fd12dbe1a7440785a10752228c08386c50d8608740d386a105b20b5c298851306ba058446688cf10b621a44108b8100ae569a0e3d0cf0b420f0444088fd110a203c43d8103075204cc71f854f0a9a150484d83b729423f44120869d217a42b4b938f131146041c361821d038e0b5cb9785370d895cbe2a785430a9a154470a8e0502d25974ace88c310315c9e25894729e431a743624b9d82c608a43dc95352a79150686785a1078221ec458869b08ee04247898ea905d63f421e8c6fd09f904ce09990650a8217f41e89019217a2e7484d8503092e5c9479090cf0d3611dc007800507fa224c1e14f21973a426c85e813320ca140c1e89019092e1504b928ea91fa23c841798f12ae4b17f445a88b7112e22041fe800307853c861e89019217a2e7484d84970a8201040848f20973b42f42a083d12032153c2a683b729423f445ce8f13008212940838f219e420f0a5ced72717395bd6254849d2dea3c4aa0cc80901f541063ad8e0e87a30f4484d9725219e04cc83285410c361e843cc854d217a1dec3fec5030eb637c21e8c5412e4a433c2cd83b1026641942fe83ad173a1ff4109854f040e1534a50971d1fa23c4c120869d020e5cbc24a84ad217a067c49f8809122a246c8208887105220341e89419026d5cbe2a7854d2e5b1234a77972b803215dca0557298966561ab92d0ad2e4712e4a86c71f2a1920262a78551287d15062a08ec88fff514c4404541a19a04cc8328541217a1ffc80c88092b0e426c28184972e4920263ff9019007a42f42a7854d092a5c8c84d83b7294212dc7e88f13020e2022b91cb9d029e42f409990650a062e74107955d0a9a3c4c0e88c088fff1ffc25c90ac8fff42f42d6813320ca561c84d87ff2d2e3c4a3ffc207041e153409381d103ca140c24d8c188a8342f4867813320ca027c86697292e463c4c0e880bd0ffe50ec2a05723ae52433cb9190190b42128c1e08885106a4fec7ac5729807200f4789972320315c9e0a79472ae4b15346ed57238b5e) (ReplayFast.packedGroup 6 0x19342dc85b70ac215ac2a785430a9a00cc0b293fb105620cc41888b1101a23f435f810f0aa51afe08484a108ea04dc23b86c30d8a058c38087312b35181e3008e310b7616f4b91909a8c0316ec2de86010c0e1254254849f1b62561c2a946078c02010430381648c9b153c2a88e3507da38ba303c5612b1518062dd85bd213615842ea83d902ca5c9c21580430aa636c424e958a8bb75a6c9fd456f807e04da2aacfbb07da3db22a9c54f0aa23e141f690328a17153c2a88e6107da3942284c54f0aa20f92283c54f0aa23a42269c27529e105962a7855102c910ae38f842a89a31fdc44844b785f20f62215c195097a53ca214d4511d410f6612f8e8687a31664792425f8022421412f83d1082610a41ec8f22885300f479743d988223d0420981331e5e0f64b0243fb83aa02f21ecc885100603c4b7743d184be3b641e8825f00223d2c09990851e463d441ec80e51e5d0f662ff809d0b260ea401e83d91ece3d2cb938f45092e531c43d888510fe22c4401945905e602f43128f270a623aa21f8d5fb29a90f661d484a31cea516ca6343d19ec2097e01d81330b3200442a685511d5a20cc400888304be18342088413081a0efc04b8f692009097e0998ead105e51642cc8011210a0f4476f825f1e310f4684282a50f561e6434681331d5a20bca2c8833100200ec2cc83d107b23ec4b7780ed1cfe419485943d1a10a0a94756882f28b220cc441803b0b3212548428217040e15441e083d1081e03fc1ec968521150f662a68671289e188c68b8d130bfe14a47d343d1a03e3e6412fc5ff289d07c641a8eac839b109476441678c1e0a6a0b2c5bd0b76043678f83ed1e6903ae2a78051833a13f2008c1330a9e081c10785430aa212dc0288f0f1df638ac0f28f1b075a027c2ca80111dde00f425183c110f6221443e8837110e1fdc40187db03e20f441fe856f0c02180c0868ef507da202476e8e4900a603ac3eb94d500f2097c0b286ff0e021e440bf410d9e363c3c77784a30b2a00f41e0887b110e027c103820f03ca0f441fe86030c0215bc2b683f9075a153c2a6842b02ce378c2518595007a0f0443d83d3021a1f5a0b3cf1b1e1e3bbc251854d08d213246ed410d82ce128c2ca803d0782220446a88fd1c56153c2a1854d1e0a0edca508ee3021a073437186c2839b135446388c3104223bc0e685550a790f460f884a30b2a00f41e0888111fa21ec3ec83ad1c56153c2a1854d0a06142478283b729423b8c120869d2d261bfc38088290c020fc447888c507a2134c26a805b07b10f462a785511c0614ac60941f18a9e15442de85bb1dba0fb477a40119e3604cc785859503923c14281869b093207c41e88ef50b7600421e8c54f0aa20f942da8011802210542fe8f1883e3085c103854d1e0207c477a880907a239220f8c54d0aa210946e841c98a9e1534087c4ad2e59042e00c940a80a312dc2ed80510216043c072971d0f321e9c394854d2126140c6f7410f8bb612dc028810b2e3a04cc08781c9216e1654849869b0a0612540998217040e15342a88dd103e2426c81a85bd1012004473785fd2166105483c83d181f603bc58641f18b76109400890790bfa105485941c9a16e1e843cc854d212612642818dff082a1dec82090b2821f1bf40ca84bb29e5042e82c80e589763f42028c5db096e04cc7f297270eae0ea42cb803d00a203948299071092e1a6c1e0887b021620a411d8f3a8217153c2a885bd0b763df41f6902a81cb00f4099859707525c9c2a785430aa2027c0e48e392146043c251893101ca21ec442887d0fb220dc44387f710061f6c1fe83fb01d61424085903307da3e142de80531ec60974b3885e10bbe1b9432581610e02142a085c5bb00aa10a408583da839300f424b8e6911260f02087c1330b2e5c9c2a790a31cda128c0c98809078240cc43e87db019313f437e96a480a3176c25b8fe50eae00f409985972e4e15a406490532146027c300860309460f0444088fd00a239b4b9390a30ada1f9a028d72701da0142085c5e100f21bfc38096e52cb9014625180e5007a165c1e08885100603ac43e87db1c72150c05b81c929aa5c2437f870100a252fa072c597009e0392064c56d0bb612dc7f28757007a04cc2cb8543092e0f0443d88851162200c1e88e3720e2205c73380c908ee003c006810b021e07c4326843301d611bc072c0e52e1111be452842e81d700f40e680eb016d10ce226841883e315342a88dd0819338dc01e8597092e0f0443e87db10f620dc3ec85690a9e150c2a887350a0e03247cd902b07da3df40298f6304ba59c42f097090bbe1b9432581610e02039407594be81931cd471b803d0b2e125c1e0887b110a15bc1d485430192593423781f12b3a027430341f18a9e154423790cd002640ac02983ed1ef9032632685070e6a00f42cb84970782220447e8885100621ec45887d90ada14a435f86ff0e0223b447888db10da0324219855309a240b2064c1f1019242b42af455390da07f42a9842e902f12dc1e890710bb63f943ab81330ada42f2303c64d083e106430d844d0c0d1e4640b8790a05b15b42b4902ca19b11bc1e987d6a15b00f429590aca17b00f42cb84970782220447e87e6a15b114405b43d18bb612dc7f28757007a04cc2cb8497078221ec4588ba507a20bac7ec43d18ada12dc2ed8fe50eae)) (q (ReplayFast.packedGroup 6 0x4b1c92c85b10b7a4a3c01e906d077d1fae2ba879f0f2e1e048668d1f248e1d848bb82eb03d647940e78bd2886f52848bd85d50f3e1e5c3c092c524d2497413e84370b624b343af8cfa886f45ec2ba85910ae64a4c20f803d086e1994a3382ab253a01743f58e02a4d307542ba857304ea44440768031017e1fe44018841110a3da494985b1081e4b34952875f24d22b54a54c4610cc910e621c8e30a4d30aac15a885124d1528694294778ce233da3f5c7eb077d515e21c9466a8a319c4642544f85f207aaa1ec139017b003c05e5419846603e2a0ac1070d3d4fbe93e8f1527dd433668f8cd7219a0d6ca908ce8a7df4abc3388d1f0ec24aaa923c79f069e0d4415a90cf815a0a6278ac79f0f2e3c52866cbd32cbe347a3f0c2410fc1410e01d9042a17b5a04b0150ada9a259ea84dc2292ba91d5e29387569ca700ec7294fd380763f4a2adc7b50ab5422e2c99456a10f14a4b2d4f7f807e3dfa840c4512c3d41963dc961aa0c35a3c9f74a8784462a1a0eec52b03b9414e01f93faa083165ca97503187324202816c03d07813e2e1ca8f8aa05714acb19501986e656b27f2c7bf0d292df637c8b7c9fa316c48434fcd8de257227e3c35d2ccd3ece25896a29f63088cad84f858752531a428c23f10a1236611d88d890f31f1c43c4f7d81aa52d27bbc31f07153db60ff820b01fd3da62cb891e8d8712843614f63813a17fc1404f598b420f02792d59105293b2620280d908893ade2e085c30f613a463eb8e7f90560922736c5372965399e11a96629cc31b9418248a18aba22842184e5188f239260d985209c7f1e943cf86b72a1138e6104820103c938de010816f2d0538d613d80929c6317241f44e2f9c5e03cc07890e29c5f44e407691b29c5b08cc06882189c570b2466e4e17894612a49234e038b7a09726ffc2eb05d2079a6d8c55101aa0862609c22702fd2df65be8175095e13aa543c52b2a7924ce110822b044e2a1a498c8d31169245e2a285491c2d233e29a924086ff0dfca5b48cb8cb6163a462c79f107d229606384530c9210c240bc7970f3e1dea3fbc7c90e511f9e23080d50f2308e407f41dd834e07723abc9331196156239ac22303b5077611181dc8e031efcb2b46c3807e233a35fd071210a3eca34fc69d05ad16e62a68deb181214dc6f845558f7e08a4af2965c8a1f0044103820f0baa143c2dc97291d7a424c12f812703ca175412f90a903a215342aa840f1eb241622aac5d520f238fc2aa90588b7317542dc84b68c0f04240838fc68b7316e4087850f0b2e01041e08885106a4fec7a545b9a01a143e2ea84b72e46143c79785990b72402408781091d42181c326c03f1f99181e0e890128c035a5c1ec45e1a82a306a287c50f0086165c2ea842b07b2043cac5450f9d1a004407285970baa097c01c810f078221f43ed85e10bbe1ef437e88850fee21ec45887d90c02042435c85431c5a03ac72780551f365bdc1ed97090c9205ec0be84cf2cae031c4908929104223b4287869f08ed18062cb85b90baa3adc12f8039021e0f0444288351d5a3d122dbc8bf124115ae28190611cd115563d587990aa2104cb8f8c0a89a708ec46c94a910a10fd614294dc821f12541fa8555007e166408780110a9e134c2db8e5d27f615ac80645b7892a561c01f85990a9e127c8498e6d27f615ae38f883309f21fd4a3b44d3892a0fd4ac3856b093e134c849456b892a0fd4087900d09a7153c38f819d09f10fd62aa803f021e125400880e50a9e15342a8856b1eea40942509009076e528424694ef1f6e0414013857f0d2e16142068fff07ea397426982ff1c8515ae2aa8599092a00442a784a9216e5bcc37e84f487eb166411d83ab00aa4fec41587d90fae20a41fa8f9a8aab043c2aa8f2f09523d9a2aac555092a561c7a24555821e127c797410f821e12542bb94ef0b6215aa087c555092a043ca86856b8ad6431c25090968ad7129c24d90a28aab12542a7854d021612322a9cf9b0a17223c419410f892a043cac390a9094e42da087d0a9021b126c84940118022153c2a8810c8023004428585d50b3218042a9810f1b6216dc2aa869b006a15ac25093fb2d5220c40bc88fd21361b0c37e94f28b6f004428580350b324fec24a86010aa6043c6d8869b075e004428580350b32193407285430baa20ac4198831105a22c4406888311fa1f6c49885df0bc2181c33686ff213612ec35f83d8821f175425b810f092a543484d410f8ad618042a980110a1600d42cc82ed021e3dfc9fd817b1056040c45885b68c0318046d89587095e426a300c54f0a9a0edca50810f0c021c0424a84a9091a53bcb9586068e03004428596e1106223f484d80350d3a16642a786c31efe1bf40bc84fc8c0f153c2a889168c0317542aa45b9895e561a2dbc6a305ae11d4b3086e92a5515ae08481070ad6154c35a810e8a0f50f42b7401190123cd42ea801101c6141c75688331002097c4a0903a802320242db90310aa2119c4048f350b3216dc81887ab0f32175434684150822141c81d8ff9002200e475684a52bcd16de4048f350cf203942cc96c5049515ae2a7854d020a042424985528aab097c283450989520f02087c54f0aa21552072c5bb0b7a16d42ea909b0c0238c42848f7702ca142c08780e507b105960ce80472031043e2dd85bd0c0e36c484d86011c62) (q (ReplayFast.packedGroup 6 0x598e5ac8b53058a2d9a8ccd67300e93d6e02183c09b6350940bb48e18f8623842af4b5f96be3d6c5b5431d8abe237c46d885b113e10c4b438d02813733dc04d9663187636c416287c51956198c6778cf5089e02245ad8071233233e418e8cbb291f0584acb519981122d6c0389651062632ea6d8d6e51875228622796508137026c67b46d78e9e23b204dd66301c6026c3cf87972e3e11346d8821b047208dc1198cdd16b62f1c67a82c50f8a32ac33188a12ba633c436b8cfb06be3ec4a4783a091431644b678cef0f3e1e5c323803527f620cc3fa880100ee002c026804f00aa02e471888a1233214dc2d8877b19f55cae27f847909f95c9e1628cb0ae3f03f4b3156df99ea113c677866301aa32ac08082c52dbd5c2626684fcae0716fc1ee56f5837a06d424856f38eb633ea765cecb20cd5b9618f8cdcadbf08e466e56db806a5b8402a947cad531fd403b56a58f7e5a8e0c194310e095a1e5c08cbc9a9b3534415568380420232b3dc0350076439ab33ccdf05922b1ab31cc3b2cc30c7cb2f461f8c3e20baa0ec5ff0c4223fc4848841106a50749fd50678b7e419ab2fc67719ed596e65c82c9157d5936110963386be24aa489c9131885587e01d95892ddd23be01d958901750936393814c83df09341fe41858e6223ba0c0c18503de0602b0dc1f503b554861bc9520ac2f06943998920ab3b12a4ac74807900e310aac8d59d1885550e1f480db05711fae8e9806d0fd5223e2df805d111e0972a6ac1b52801515e41b8e02a8231f04a07c2272a854a6e02e8e02a4ef011c046527580c213b292dc4ff16fa13f290fc3210125479e6fd8da91be6303429b95bea3af06f41aa51d380da09ba237c7c1044e11ba887c3a11d061c22880c31f029943fe029959a9eb71b942ad4f53a78619c49e24e17a43e385c9264c13846636c24bbc0f122e924863728161297d243604888e980c60184187483d8f7e08a42af409b813633da41cd40f04b9201e55482c7186519ce40386750ce5201e9648679255d19ee11795b08cef38ac56246738ce24ab22fdc01729a911be5c0968707410bfe7158b5b01122b120afc2c51969026e04d80bf863e30ea04dc0bf01360bfc13d827706260c945ad86470b220d5c17b82f505d219dc04d85ab2c0a11bc33985fb23d6475c8e9869d19ba0b1411383a110e6204c609815d02bd17ee323859106ae0bdc17a82e90cee026c2d5960508de19cc2fd9113220243fc083869d19ba0b1411383a110e6204c0c1815f82c2057c16b883904b117ee339867506ae0bdcb02867702fa33741d095b110e6248c68c87090dca330a237d293259a47a493b911124ba0104254810700a617ec23795e5026e038c40387ef00e911be0be846e8bf703ccb84446f88de1f1433d446f99d632e43de890c85ff02fc04d96050299026e1ab82f705ea19dc17486471ea64b247ab91e724ea19d43398241020e4ab4b0282ff06260c942fd8b692bca2d644bb8b5501c60b145a9866316ba23a413a945724b64a6c8bc805d060216fc01c825d107a203440087e502623ee404d8099044211ba474c6e504fa094c38489211252216443b830703de0e822fdd2c90cea4ab4965869d0ce63d5c7a985910c8e3d6c038827528ae496c94d805d075616fc2fd8cdd058a089c12e9435111f20f444794828bf709043398ceb198e0b1411383a10606097443788ed282217ec4744f5ba592041c965869d0ce6443c13e817d04a6564434a8f5aab2319d467595b11a310bfeb0282e924ea0bd48f382f725961eb43cf87ab0f2e567448980d305fe2d1c18a82371b62062483082192a560d0c056959085ff041c34e8179065e0bfc7adc2d70206245449f92c2902f0d0c14d46778c8e19c433b8f5b1ebe4b34b028cf90dfe30ec66e832516b6089c1d0886f11da4b1440b875119f558161938c3aac07089cad855e7aa6a157aaf2cb5905922a2a489cc39058a30ca33dc67b12260e826d8cdb12b93084407c55bfa932523c43c55b18f8e56fc43c55a799ba0b14655552f80aa566a943cceb157b0b245694437886e0b1c1628ac2886f32a41648abc817f10dc05f952e8a8315042af489b90023ee205fc0bf11361e7c3cb878119f536c62ba85730f5a531c07c8db101a6199244dc5a925061d8496140bf99ee1e7c3cb877d250e56c433a8673017e0cb41d283190436569c6908d1b199257242af40bf8f3e1e5c3be928711361d7405f55d58dca1c22ae4c8df17471b945d140bf8f3e1e5c3be8cfa817702fc00180ba913756c4965827b222609dc92f80531136164466e82c92b3556c662395a78ec21d7496352878f3e1e5c3be95a7250d566e01b959aab5b0194a7055a799f61d6c9404d0188a23402acecaa9059230e2acdc077293f527c48f558baa0e157aaafc0d3283154be21b952f0b524b22a97c79f0f2e1df4966952f19f52436372867b0e12248c486552fa50a1d7c962552b81a60ae2a79c1b106a2243e17581e291c32384487867aa9df0b0c65954dd856a1992a6ac01f0119531e0ff820b01f152d611981e2886f10dca59c67919ed52862b496bca8cf01941f454218b7a177c47a88f9106e220ca1083bea7df040c16c52698e66585a923c69d020e0b62836c8371f3d10de21b93ee8fd7198c71844379876528421b86710fd616443cf87970f02347c3ae876122ee) (ReplayFast.packedGroup 6 0x223a5aec85b13ce27a465c950902c210bc7308ce305a610b25a9cce1198232e24d8c04f06265bf20b4c169135b0c7c622416982d20c7c620464f88f613a20b4c7972a4232fc0b4831f1756026c027880712ea1d4c3cf8797135e26cc3279509188e1b3c1bd89798c6e1df24bac79706ca07dc0ff83a48c9f1efc11485372a7a30dc1ae89ad186e26c432741f78ca61e7c1a88353048e0b8414c80292a1105a63df85450ea6013c04d879f0f2e2d9c5458b5312ea25e459a8b470cae08b4062950906322d74228816908f607dc46d8fb1250e2daa0fbc3950c8e1e9444f958503ee0f3c3f4815b09d94a1e3658d0f8c6e1dea65fc7972a420c7c65f4d039a1233046624cfd9992342c660c1612a6932fe6228bab18821efc1118b47187e14d4a82812f2ba654d446e81f502c2206c0ec80ed06222afa5b1c6e32d152d866618cbf20ca33223a9c0bf0ea527c665282c51971254eb458c369253182432248cb83620dbc16d83508e0f541c38348a58f3e1e5c3bf48a1843a54f446f88dd1026206c42ad61b02fd20ee2e085ec8ea7013cad3470b858a2efa384c03528fa5b82350c65f11951a6627f94448cef08bc3e3855f085e237a32ec4f10e15180e17083508bb31ed435e8704809f013c32c8cf68baf1eb43d5942502b1135e23f8e48885f248c3c386b92cad07de3cf864703ee06840d3842f16c60fbc2428524885b1e7c3d2847b0d9e1ada19ac3b7076627cc77e89e0809f33d405f804f0cee034c61d957f16b505ce27484e502e60fa2027cc3b064e013a080c3b707661392027c2290f8602fc3318a050c065954027844d0cf2113c67e8cdf2cce340c65e807101a657540808927125208cc471881510ee2f24a4c817f03a621e2027c603140a595405f82290f86151432e86610cc6026c3238e2b2bce237c46d885b085a33ac6878cc713e20e3c164867b0dd2583c34b804f11da041c19a93ef0fd910b630182291c56237c4918a052caa1f0c05f95970cba198433182ab0136191c21680e32ee6013c2eb87ed071e19ec41b84d72c8e3e7caea44d78452278465e8cc10ea6163a216c2291c56237c491885b1186236c3e195e70a8a596c21683932c8e1b94aea8e610aaa595cbba84d711da176494d81070d3620ec47e88550d421b12301c4cd140a08a43e180bf0cc60aac323842d01c632ecb9b8cf902c2591cb2886e52e9a579c02988df0066248c03b870928ae1fb22ebc1790f860b2c65c952510925cf483695d4885b08a43e18545250e599cb2d86e51142113c1c981611c56591caf388df11b608f444780530066248c44f88ed114a10b403b95d50e0a1a6430189530fda17642eb8828940b0c4c61d47538d2e5dd43a9431d848e0edc35a858e809f08a4b2a95972bce00cc03b804f00aa014c18e41698a8a1e7c3238b5d16aa2a2c5b0839302d21b9411680c70abe420446f88db07de230c47687e909aa14440d084690a4a2d8a501ccf5089e33ba4f8ca03140a163a4f7c9ef13e2163a3c3c6e902d21e7c3d288c310b61e1a3a9d74d11be248c46d85450dc65dc4b2b870911da1fcc2ca875328a554d6114812f2a6a5412bbac1630aaa595c25095e6aee70914121952a99fb08a43e18679089e340ca1a8cfcaee308a4ba688df1186204c371816309ae590c0bf83d3006601dabb5c17109d51e1e26a960f08d20b4c35b470b88f65322383c70b0f0e1c1a65acad3058632d2ba8d751159d32aebb58caaaedf14dc2948bc519ca5db60d981e4aed70b0c5625769889a155a15bc4eb056e1392bb3c0a905315d96232868eaec70824276576184520584ba45617872a323464e854b0f6a571c188836517723174b0b8c6aabef57dcb3f575989fa5d6427f575f853202a407c575d8f72565abadc35f28215d5625684ecae970d7c5e8409b9876026c2f4974b2eaa119404d575988f23bf2b0bc0cd043a585ababcc4120ca30fabaad75515894196114855b0d7a1e2c83257558136196405f8cab05863372656ccdf058632b2ba9cb5305862d62ba8cce72e9f0b0c65856f9adf21c12ba6c7bf0abd5d2e319868eae9354d42ac56fdadfa2aa2ba3c175061d571e1bc95c68ed708743da85372bee1daaba2d5932ca12b1e22a8ac698b7058c62d4ac7889e2b1a268c0552d5e134403b574392161daa04dc09b18755d063e19596ae7f0194222573d82c21ef4b2896590cf2205449395d481370c7c04d57398f7214cca9e409b813633daad8cd1f17a6426e29b835f2b7d026e04d8c3a85ff113c11488e0856f05bc248409b856e026c66e97390c7a33d43e2807105fe426cb0195b1024e0d5cb9dc1eb178d5ce667a9737889e569c3318ceeab63088467d835f2b615cd616d8c06ae670b6c6038209061d5cc60b08e60ae5f0b4c730572d8a4614740db94e6856f0adc61d554b8f8e552c43c571f8f7e591ab6fc6e309ad5a1e4378878ac8f08a4b234e2b8f86157a609c16102fd0ade67b82b718260b245624c13856e38ac56142b799ee0adc609809aaa4b339c5ac82292dbd304e226861b0f3e337467a8c13178e08bc31e841119f6531c291835f210e33ca15bc3272ce6026c2d3827d056e040410d952504c2094cb4356e586be3322b6fcb5919ce32e466f8ceb0f86113cb23568799ba33d45ad8cbb2dbe33e43e29646886f10dc56894efa9de33a2b39d5a719ed))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c4a94e238b3a54ba6edc47d09d136e67a986790cea4f92659ccb301f935de4fc8a07213638a26b7c22f044608a459d4cb3809e05a46594d5393f219ec6d54d418c260a72692c52b0a6a376a68fc5a91075343e2d5883a9a0717241f24cd3840257224ffc57313fd27de33d89f6998335941628d24997b36e41628d52940f281c5ff4cb5970a0b145b84cb3854a184c502c461140932c60b181611add32b6080976a86e70a941548373053932ae5c4821d17f9278e35589e296bb09141524a058cca28145ae4c2d9b4e27de4fb8df2979f1f043e28df8971f30341628bdc96c7377c1628d4096c30a9c1a8829c96bb172c13e4b538dc635da504c5a71075281e5f282c5185928163d6879f0f561e5c75b883b13ff15d433249fd8f76389a4fdc59d2b35120e3cf87a50b161adc241802c93f3388c6e282c51ab127de1628d4293e701a41f449ef86425bf24f5c613053127a607c89e581a6244a4f1c31d098d27860138158914304bc29c87b911412226100888893bf500cb3f49db8a6a5d224d8c1bd292526b629581a72885265603881829327184c14b49798f6a087409781858d7a06124bac44f171d254e10081ff0f3e1e9435b82f90249232e29a88a090ab091412182472c51013eb02804e904f27b44f5858e8f0f17042f7475380460fa2027c04f0e5f0c9461d46bb9956337233bc5d52ba90cee24286b684ab08b4228855e83ef08841af892b1d0617620d6c57f0b0a19920d5c12f044e0d7c29c892b10e621d4409881d10a906160b086e52df1013e5ad8cf90ea6026c0c2804f1a2e27e44fe8254834751b4b2e404f830a1e7c3cb81a3070e013c052c6db0efd013e0528953030a068c0d583870ea6013c4ff8a01122659d40d781ad2802531a0d5c4650c6e1a3c210969101f9068e0c289530ea6026c0d5833b0cee1aec3df879f0f2e1cbc2c686cd034607da170c2e12bd91cbe32a865313de32b40b09535132a264ca844677871e1efc11485450ea6013c6598bd3198a340c0b086db114a0d5c1b8887908de335c43782af034a1fa219dc7bf19d2279c4f48bc52a12276c5a941ab8ea6013c04d9081067619dc0d586bb8db626b20d5c79f0f2e07dc1ab8cc10356195432989ef2a12265496c89e483ef1efc43c887511c607dc32a865313de5424a8289948cef013c1898912867733a44f48255aa1207de36689ac83470d5c4bc418592a61d4c027809b0c8e061468b8ce713f227f46208d1b0cae1f04113950919fe152c0d181f719aa0d6c1d0886f2d161b941898cc28347152c34b8ce7044e1f041c78d1b196227dc4fd864717a20d7c1d0887310ea21bc42d89230626330c0b086e508de39847c5968b11da09540d1872f104e1aec3824185940a254c05287531196061411981552c76281c4ba823302aa58ec04d87530f0e1efc2a2864713620cec4f0867713c926c63df854513be278c33bc6e506b6343a19dc75304660554b1d8a0701361e1ca848b6306b632dc65e8161045219dcba68cd30676237a3c3c7bf045233a46768b5d2ede26c20c2c8cb140a254c3a9809b16c233ec3df85450c8e27cc1c7909b178226544c981610dca54240c282d305c239849348bc2830b264c4ca95090d9e191c2168e3f179a11fc3c38185179d27ce3df8229178a2d7429b89b0919728144a980a50ea61e7c65a88cb140e33ec840879f1196055411987bf0452151404d86471412347c1db83b313ca3bf41ad89f310f21b8cb45886ea1030c4c4d74d1f8f3e232c5b1835b062630da5b1c233210128263df85450c8e279c4f4976f19965424a9e82dd11b610b45b14a07846627fc5008ce91a3e335c1ad908092eb281c5048974a103580c65ec44d113d32d650289530ea62d8465a8313188d32d604d8cb521362f1a65ac7bf04521e7c3d289e713d22f14a84853705ba1b3ca9e842d0d6e237c6718469118659721a7c34f219e0d425b0d5b119d128164a98753009e026c3238cbd140a32d40fb8cfb04522d84840855b0dca32e41ad8cb696c31efc2a28b6120ca1b946708cd11a1f5a2cb4341f783620dbc0fb4cb58f7e08a465a8d0f0ab61b9465c909b17812d8e5b18ce2a10333841ad8cd09a1f338467ed09b17953306329879f05b607dc1a78cbf83720a6265ec2290f3e1e5c6748d1f1a12426c832855b17a60d5c86686e5119633124edc6cb135b1e7c3cb8d0e92a7254c18f8b4692a7254c4d6497588ca227a4a9c0a50ea6013c4a98d172c7e195c658879704720e943238d1b063e585a4a9c797014a08e41d283570ea6013c04d831113b6571cb1f831f12ea0ba465f8c470f7e08a42a2804f0136191c65e89532a7a14dc5e349538dca254c46d4cbd8cae2f046528cbd196e32b429b8395019a06942169655288532fe3df9757196b33f45eb4cad93c2277ca8449db863e310a4d8c8df2a79227e07e80ff1eda58740f280452cd9222610880fe82d3119407e40a5809e05a421780a50a235d4c545442f996a33aa052c0a515890cee42d972f085906ae3668978814b013c0b497510f7e08a42a287530136191ca778657195a031c22890812e9a237c46d881310b6248c44f84311362276c1ca82c313ce27a465c8b5d2a1205843729651085e3984aea8b5302fe1fa447696af020e029419d8511111206aa4edc2292e9a237c3df89dd13b63294a849647085e) (ReplayFast.packedGroup 6 0x2dba5efc0531c7d2e7e19384fe970f0c9c74b46b58d6a2faa5bbc09d2d852dd6b5b824896e7168cb0f4b6d8b3a528a596cb6d19b928865108b2c96df1e7c3cb8b9e96db2f1c1ac8ccc96830dc41a94b3789fe5d5427e4b33a67e4d3c9af93612322394c93f4b2d9ade32aa54eca9d17a52bee91d849d24392bde0d3852b0e692b966d38ae51b512bce2cc961e949b14ac5264aed8c86013a572c44f1b3d233e09788ce95372a6c5e84adb8802111254ec35919ad2a6e1ac8cd4948b32cc35b4a43aa1e32fca754a23850e0a92510cd6f044e08845a04a1d943a0d6c1af8bf2943b36741ac8c2a943713fc23e84fc941f0b9c17e42a3850a0db41514a0d8cc228343668cc0941b0e143cf87970efa2bbc36694d0930f3ec4a3195a4930b21dc43c497d8f7e562c380497b9a460b24599415d864a057242cc6bd0a6658620aec04f15ca18ec027929b15ca013c0ae8639102b0e1415442558c762d720e5c2450541057618f815d03962dd40ae81cb102a2b9432b8b6f143620640278d3d0c8e089412a8d8517fa36bc1c881a50e66152c4908313165909561128b6f071e0b0c5f08d2f1a960d7c0d2854b125621d40fe81610626349a0e5c04f15ca286c0ae8d3d0cae199c3df8d6f03962bdc12a82c3170e2cec5bf8987130a1144ada4255966e25ec4be8b6d16e614dcad984510ab9072e6b78a1b0f7e013c572815d1a7a195c50e81cb15ca199c6b78a0d0cae191c18983950f7e151442c8bed17d22fdc39986e5299e095242cc7bf162e237c46d8923141e2164aea8d810baa114465e4a0f94462884ad98d62941b2f6c5068a0f1a6a34b20e5c5450cae36cc6c48c01018e09541c881a511b61fa40b08313039528761618a4321362f645ef835b1439290e5f38d331a9e0d6450ec4512c0520566e382c31ab5072e6b682c31a55057650d8ae50cae072c3238a1d02ba2a4c1898aec82bb287450d804f15ca195c0e58d6f15221efc3338b15102a290c54e8adb05a22bec5798b170a6e0e5442480cd034a1ccc46d944302065864430885902ba1a7c7e34a43ac06113431d841d2dce0a9250ec04f1a7a2b9250dcae50cce072c54d8d6f16ee2f9465a87b90a6e34fca9e8a430586287450d95b31a61290e5218a452b66361a69fc04f1a7b0db431d82a89a7303ccb124d3782aa07aa69ad5b3162d2de629c9554962f1ed4a424815902a2a741ae8af290b321644308b81055a56924efc9df2b492c0e3728e610baa0584a08959308dd2b5e5818ad695ef2de41618b8c95db20645808b17165e2bb457b82270a961b941ad968b10de433240cc7c110312dbe06380c51a952cb66b482c31a4d2a6e5b78b2c902b0d6c1af8a9a8d2b058434a95d504a6249c40a827c963f34dc58f8db69a53089c10e8a9c9a472ccc1618d5e963f0b0c6a84adf95fa2c7c1628ade960b08bc2af4ae795ce2c12660c6090c7e163a592c90b0ec52c0e59282c9160532f63df97452c8d2f965ff82c317c932d66b082c31b9915063df86e30a812fae0918490964b2c946b54b8b93e613b25bbc1cb16252cce6e582c71a7d2cae3728e60902b20544ca4aef870a3c52574c05d2e052b5e5748ad715dd2c961638d2296070b0c6944ad7858a2b5a572c31f15c92b9e57382c516652bfe1618b8489a70ab42694ae593f2072c5724a098cfa2822570cb2515fe2b82571cb0315c52c9659282c7058636fa581cb0305922dda592cd3905923552571cae316552bfe57f82c516492dd65c482c316e92dbe6ac82c31b892cc657289f99a6a27e2581cdc30586355a572cb1115f20b1456e4a95952a2b946e482c31ab92b965728d3c952b2c0c5984a8d952a2dbc54782c515192dde1638d3a952b2e2c54a82c316ed2b8e57182c516012c0e5728b02940f350c1618b0e940b19e47f249f99a8a0b0c6d44975870605040f148c18bd218d434741cb8396013c31d8a05039609ecbb248198f6a371a3a8c4650835072e0e58a0501122e5c502808903960c7c65a42af92ea2e520e5c04f03960e0c15082330f3e53cc9ff88c083970c7c5038a0513f2443c038804f0c8e0c4c3218e8317d605840e58dc3184e5d6c71241cb82c21b941c9854504525964b5288111026216447688df170254f43a88dcb185e357ca0882af03962062503c31f13f2443c503804e981f14dcafb4a078c8635da4fcc04f140e0e0c1508233063e2814038879f29e623040ad8889089a27e4b218c2c93f35d044fc4a07940a0c7c5038071062630b4b9e8cc0940f0c7c502807113f2281c607804f070a1f0c3cf87972ba6029465e4c0f863e303a887c31f009e443c94dc3830551479e14580b291831eb43d58d4123ce2302943c1b929a949a63e283a0a3cf02b46a0510fa21e013c154838506ae479a887d10f009e0a94154836d1a8202b406796e7070a0d5c20e8a0501121ef403887ad0f56191c22680f708c208640ad8313196a590ca088bfd1a76371c6c28d691b5e08741ca81a50e661b942a58ea2a21f013c1548385181f303c4fc50cf848e047ca0050cd8f820e82840cbfd1b0a0d746e34cb382320562502ccb301fa19fc3048a04981f37f4607909b1b552fbe1ad8bee9f174d5433893529af70b146ad4beb9ad635f45f5909b1af53d4e06a84449aef35dc6e44e838f7e1f046e14e618f82443a068c0d100dd38fe01a947e92a7)) (q (ReplayFast.packedGroup 6 0x16442a5854900020134032818f077621ec44087d911aa0f5c22c9038831f0004032804d0232152c2a484a3031e21ec3ec83d72eae3cca0c7ce931e9d000608c80010b22063c022808d03263d241dd8e4111013d2625190a69c83235422c90a6831f04642a58545031e3b5ca26887d11525d5222cc5470a8a5d6a0c7c1190cea574a08cc59108b2010c7a18e9310f6221444388350fb239042d3909f1e92046446c8f16823315ec2bc854b0a8e011408c802d012e0fe483480b11d9a063c7d74f498a961524026806507ae4112720c4591d2621ec3ec8885106a152c2a488d91e223904026806507ae40fa720c59100863d0c84c8119008a3904749888111aa21ec443857b0af2152c2a385430a8a00b485d809707f2418c05780ab094614f40c390ab038232ca7a1c49d2a211166bb88f568003038c2bb854b0a921514bbb84a9093a5a74b528459114e22a43ec887d295e00041eb8f331dae3d0c7d98f48ad3b038c2c8854b0a8a5dacb4e83beaeef038c2c8976eaa230f04a8897758a8e152434d8470aed7010cbb597718b4e3d7abb7c54b0a8a116445583baaed700f476349318a8e152434d84992ed624c4238576b8a8e15143ad84990a755d5e02185470a8a5d5c1e1888111aa40e4badc75b0a755d5e2519038aeab19d422b57538a96151c2fe83f687ab152c2a483d4ae93011c13d808eae8b21f4b6fc8a92dbd5d0604f83f8ae6f0744b8289310a795cbe0e8853cae0b151c2a4810908e55b0e1fc88d1910e2342457c8af20de5b0c453854b0a8a11640788ed0ae0719bc22b56df8cf2115ab61c54b0a8e221c1fc809f1da15ade08c802cad0f15142a58dd2915f5a1c868854b0a8a3b44457867501e21172457c8af106a54e47b256a780aa0f5ab43d6870826408ab52c54b0a8a3a4cb4ec8ab08b15a1eb688f64aba7152c2a295d285af1a8c16b566b8bfa0ff2b33c5a527f5596e0188076acaf0274b0f82ad0ac60a02423c23f108d552e117954aac8f118c06987112c5301b4b145641870e1e0a9fac5e70bc6163a139d3f504e558a62e883e8ac4f1bd42755625868a589aaeec6590e22577415d561d8afa15d42f8561b8b465a72b0bc01f01ae09c438846ad8d621ab43d8560f8de21ec435884ecabef126494555ed893a4ad2aeec0d70535574e74988ab08ad57260ce8e34ab8f53842e289f300da1c42adac5c704e1500e3da87332b4a500c3b348ab915621faad8c6a70d4a1ec2ad3c19d04ea024aac9c2772a1556160a081512a3951e63e794789b2f38641ad8d9695ef0d7c57b555b8b4e17b2aaac6ed0dd6163aa9ac329064a0532a97cfb928723dbaa92c1632dbd31de3e18c76aa1f1f243bd4c77845a11542af4c5588c6556a03ec6ef09d501ee03e800100f52c7e0a881ea956f15cc2bb8173056e124401083e8955f2abc62a8ab7058631da56fcb1f15bd5416306840ca9df17343d854dd9d6e17b2a62d4c503c9313620e8ee908312abe55782c9058a2aaa557cc4d058e2aba681d5ff057e198c681538785ee132a70bd681005a547403182be9a9f353c9c38e16a9ab090c16054cf876a0ec420f54cb8ae6502aa56c03f2d4d39562d68e550c8952162bf85eca8ff2b2467082c91a11353e6a7939a8ea7160c3a9547d8afe27ca6efcb091bbe0b246d0547b8ae615f4322546d862a09c2a31c08f00be0194224545787d601a441f49758406082ca5a897502a259b29ffc60b0c894fbe3cf87930d194f761c28782a6a71e7c3c98690a607179c2f18738a4eb17942f48738a4d7143c0994cc18bd61f3c349413b81da330403a41358276001409a523b8b8a17ba748c23b00a63a428f0c27704992eb65d68bbb058a2ec25d7c35b175d474e6328bb306b231c28cfc0b12dce59040165081976231e41ae8c62943b2874840426f856a09ba6e5c7c30f72372a887cc9f0a622ee27f2c237028e59ac0f146c38b461b0a235c52708d534fe3098d3e96db186c5b648198f7e20625a0c73f168134a61128d288c9f1bc432742e18e920b8271bc6f11c6d135e3a084d69f9b1cf4ab4465d8de2197278ac5d123a53a0e0b78fcc9ca7152cb824dcd82c257726e4c06524e91fae2e587ea9b87053c2654bf78cfa2fda6dfc7bf2a7936de00c8021012136ce2e085ab0bdd367600d80230121362699a96d124fd361eac7938e9b0301947184d77831208626b5d2a923664c0c57993c29ac32bcc9854d5f8b8219926aec2870541356ea6c84188baf01142eb4d598b9210f4a33426f80c609ba6abc3c11aab14ec469887e9aa312848cf4d4fa7ba127c9264cbd9a9e32f48f54d4f893a12a48f04901915224043114d4b81a603e2136c5cb04d935160b18d66908f1814423885097db2fb463a4d3f8b965372501ca0319ed34f6176830e9a6b05844edc223025e276a698d4ad29963d8a54dca9b19cd34be11b8d2d99a6067a695c22f04462ec2693c6db0da213fa691c4a307810abe1578b9697870ccc5e14a9d953a33a2668cce117960d646684cd7a54e21449354cc1a8f6092265fc5a125950c2618482fc84df172c1374cb3896232ca577c63f15dd32f624f92b8996b23f4655c69b0d89300694591db09424a525fbc5c117e7169c2f74bed99360b146294beb989e31c41628c8497cb13fc27a816b09d92f863cf87970efa3c54366950896df1c7c27f4aed95da) (q (ReplayFast.packedGroup 6 0x8ec9fd8833050639043f2805d021e196c02d90c6821f1254087969102650a0e787825f2a6e42a202dce4900764fec41888fd1066203441588b11082027c1d5823b1c7a150c2a88e410fca3f4cb5581390d8a586c02e805b00b23fb410e81c30fd2208c0fe88db10c6217458b8b811c863f3c7e396f10506425c7d3847506820f4c6c9465bad3e42a21f6cec3007608ec2a7854d0fc60fb486385a30cb6417c8428fa7013a4fec415883311063a4c80983a907821f5c24a849d020a123484b4e93a10a3e9c207961f01de41fa48fd5fd123d196e1f690c70b463b0c04f803b1ea90fb6761803b047603b41f6903b07565b6c09985a90cb6417c04f96d1202602e43f187f90fae3904b4c8f0e8cb742147d3961f0b4a167c809841321850fb63f1803b0a9e15441f68f8d0cb6417c8428fa7055a365a32dc65b2da2404a32dc09f075a15442a783ed1f1a0ecc07687e3007608ecb94909701721fe440088410fae20ccb2b8e41022254e47d38f0f04be3f3c861860f097e1714355865a8fc7153c2a8805300aa1f8a2edc5a30bb632aa720c109020e3902724c69d0d3639067e796f1212d38663d587990d1a10543494e15821212846fac69b08ed365e04e8560907306dc09245619b2e158c2b0828190720a026cbd3fb16f220ac2b48841050135362cc96e12b823d725bccd4d27f52b6e29b82232c3129be1ce86610f6129b64ba94d6926f17141f249178d5212cc36f48af837622ba453cfeb1fba129477346ddae82115c2914001ad0e42ac000844d2c151b4e36e858e80031514a8897450002151422684012c0e11e46ee443f88025822205d7410b1e102c2914101acfa00fc08394c0800310fc37e81010002113436988a6918b100420b48a98d4e1aa472448a7892a15242a285471c2a1004b0386a90dbe16c420c4895842a1122369c101000211342a385450a92385439e849508025cb435496068d1706f43a48350887f040448b8001089a15242a28a6d14de151c70a86b90f1a07cc3c486d30da21b241918e190d4236f421f868b126e21dc495468b8eca186c220c401083910fe2a4854514da29bc2a38e1506ae365c68690bf051a5554a44443d8b8a3e1a080d0ab020208542a18001087a56c410584950a8a1134200956308860ecc1ef843f092a000422686df0b5a16a434580010b5a16c42a28df308824074b688f5e888300042d485b10cde225480b443f8dde1ec43a2865b082e16b4528858e887b0404220844d087e5802080d0ab089a5ddc8558101114e136421e9754914f113456d481f8a72207c5bc465b8b62502c00d858e8a4b214c08c4101820242aa22bc3b50b5a3902080c44d2eee040420084568203000422685250d521e94080865b0cbe23142c74457800216c42d488a7112a3ff422b9016912b2254ba990631e7219bcae94895910e21ec44a88a91e663a4c7ab48a7800216a42d69069114e432a292c7a52ee213a421e8524918b151452848af836e00b2000c54b0a8a00046e9473b890a1bc40b944e1880e1472000d0ab2eb6000445785430a8a113446283b72e8a11e42428a511bba1a84bbc84e107be5d042c7840b088e20fc6a1821501aa1ec4587873b058e37ca39dc5430a8a1cec3e78df70d7a37d2bbcc6a10886112420582112c4e163ababc65704f61e1a462d757215514961048211118a1492bbbc401107d5dc627384e504221e9422455e9abd20e82badc5470a8a5d6c6f5576f888611143d2976b842213b2badd6872d4a1134b00975b0a92151426c8de4aeb75a1cbabd6a52eab1134b0357458a9215146f25601888611143cf9600ac0f147428f879f2c0d560e0de9582ae831d043a2858eae07195c41f56df8b4612643af8caaad4b42ac2009686ad3b035422455118a8e37aaa09c83b0bda171422450ab8a8e15146f549e1802e278284cc5c30de2163a22bc66f08ad40fe02484b528153fbe25190c09f5f074444c8e4d91aa14f2453c8a71ebd3906306858e87ff00f408c8893077d029e2a58547014e18141ff41f183e2227230ec5fd2ea6504c30e48d1aea6234422c48b3906a5b8222bc54b0a8a5d4c22b88a91129000600088b30b5e16ac226868f0cf215146f9490180420562459c001115e16ac7ab8ec70b5e432c2a385451166070485d875b11f314fc81b88d691671134763854b0a8e42ec20e88b31806100460448b383aa07447f782f51e21000600088af1166405c2d3901d20221d6c2a585450cea240422b48b3800222bc80590110a96151c2a4854511f2401c34d849908e25b7c45948f9a022393472088f89e87142c1ea4e419e860f547208ff69e873a7c2a38545111a235429e81d11e863bb247ccf2d1ffa229e2a585470a8a19e422b88a7115a221c47c83f70ad20f42726c57720223cb42538eed1f663fdc2dd8e4c9e8715dc7d98ff70b763cb4726c3d50fb223d41e84001915e39340004f338a961514b814e4d8b22152c2a297451c9939de2a385491bc5393674983bb09463d3a720c5470a9213640c784011bc5063e2a585491b9d04662a585472e8100064578001031e169c08c8591123e39f47268043295d046644088d5023239f473884a308b1046643d87d90aee16442a58549006e3d0c08c84a30952429c84a8f0d1f665a9c81c41198b2204620c7c5911cee42ec251811981e65dba000c8af0232) (ReplayFast.packedGroup 6 0x23dc3219481070a0a9a810c39f18aa3d443ea8f151fda1e4c3ca8085046e01941d980ff01aa033c3a9943f07d200b42b9857d204213c41e69546a0430e7c11b80ff019e22247b68fed09d2048c1c2864316c1315611b902118aa1d4a810cffb2eca1e54042823700ca0ecc34380ff01aa033cb36943f07d215f4810848708fa10346264ffb9ea201940a685c52b5a5874a8990010be2118ca0387cb0fa63fea810c19d29913fee06a80ff046608dc0488ffb1f693d461918f50a03714dc111956e9ea33d445f550158c2e0d1414e4f5188ca3d4480987cf20021c9c3494f519ea2404e1918beaa01f58b45ed4f5187661f3c80086930d221714ad68f8701aa13543068f51046e03fa800c6571b013d463e78d9d111203fc9fa8f51040a1ac471e4ffb8d3e274e1b682a8936b274c4da82c5137d21c629b963306be5d0c4384c53956a0b1c629460b8c12182c3d84fed9fda244a7fac1612cb12d265a482c715113fb6ac88fe7809e1432799c6591e653f7632086310b1d25de4bb92a899530a146544fdba9a2163c30794229f9f0e0c0f54fc9a45e03c48b04fc785ea0a8245ec8bd23c53ed66208c391756426c6234d0195a2340468b45dd8bba3ab27d3c38305f93e8e94692b3093e478a7cbd6e706da467a7c6c6a90921376e3778dda9f1720b42b496ec957b33ac55e8d1c9ed34fdc7c54c5798ae0b1c55c4f57a48612a49f34f5587a257047564f518dde13a204dc2bf0e22026c49446e98c1e1ba27a3c59728413cce3e586929e5719640ae4f0fa942177a783c7950f4a1a4a374c167052e02a415f450d81a60afa26ac0d50cae118c41f43cf87de1ba4a2384d5079e1434225864711d93bae31b86909dcf08b4ba64ec38f9654a2425c6f92e8d0fc61f88f689087210c42582ce9d73086407b819701253a7621a96289d27179caaa4e918afe15dc2f64e7f886a0fa2739c8b108ed398eb8088329cb3098415f4d338cae0f84224469f802e55da302c59f055a19d4a0e4295852a3f2430282eb1e0d18167a382951f925b2c84890a5093618147f381d3021200fc09c880d12365b7c17690b48c0b0a541748fc8852b3d1c34f90a5040a0a547f386051f460ccc0048399041a0e7478381e71cc51a7e17c90a50f360a547f386051f460ccc00487a307320e7485a877f0ebe0ab469946058c0a00ec75c4605873a0e64b739055052a3f9c75c82491066200485283fb813e0fea14ac2f51cb202d414a90af0c0a0eb473f46059d723d1c14a90af15263e8c04e8e59016a3c1c01f800905ee42d446c85a31056095c3028e7e852b39cc75c8f471e0e00fc0048399073a54e42cf882b1d223e8cb738297052a41542fb8097075a095c34f4e919e8e3ae400482ad295539ce7a38f07007e396405a80091ce62a4c7d182ad049220ac42088511cff104c82a4e739d723d1c783803f215e54e42cf882b054a00241cc839d2dce0bdc82a90b5075a17f404f82569cb35b447a34e49894640b2721c2ad1ec51a7e17b90b484af040c11e869d020e20a43eb82570d3d39062c284909c7b153cae64e03862209c26d8c57f0aee17c26cbc63b2535336e4c3844d01fd32fe35982e699530db41504ca7808a5ada625c39302c2208245ed2bb094e4b02255d53d095622f446e4be78f160cf2301c7430c050b5e1bb95e08223044416b4be39b6208625edc4192a0a10825ecc5830af617b25dfc597197d2b762be85750bd92b6612294d484b3576c0f140b5816a0962487c4352b5902d67958e9d121e03b472c8ad9073a0e64b738ffb016a406c2fe80092a722aac4158671106e221c80a90671ede3fd421195ac95b30e741cc96e71ff602d480d8e9d0bfa243c1638f2b1557167c7b89538921f3a741ce83992dce3fec05a901b1e561586a9c803b05ab226c419425ba9b2107a12cc0b51f2e336c80d8f2b29563a2205ac399040a08341ce83970ac20d5c05a96bf1f2e336c6548ca706660d647da890f177d02d62b080b51d3a3cac01d82491066200412c81d5201d0966795803b073a0e6466d96e71ed63fea05acf2b0ac20e641ce8aab1f2e5b9c3078ffb053a3a741d6809f04b200ec1ab8399040a0e741cb8eeb2a02073c1248bdb17b20d6c05a8be7059218e45f142599d3a00ec00482eb1f6a0b54124825b1056003441b825885ab3a7401d8249105620dc08182d515b20be434e902085ab002401d824905aa3a4472c8191016a038c2fd40b5905e2134419880105960d6405a4ad99d3a00241cc8215040a0e7462582d9001a380c80a827b1cb203e40768ad895570d5c13f82a08ac300242b08e5900a63f6c5498cdb1f2e3cac01a8d971d1115867ed8aab1526336c7cb8e9d1e56158401d8ffb10a2210473f4aab9fb6405474e8a9319b63e5c7958ead105621044288ffb15560e7456e80f108224002555c215040a104407f4a93853e5afa2b0d6e91e5600ecb868009042a08141ce8cdb0ac201747fa95ad086a400407f827b01e22aaa2b0cf970012336c2b0485d8f9e1a423f2c71b2a911f8e113822b1525196e07f968487db08fc04e87d685071c6c27a405b80b63d42087c54f0aa224da02dcec32da2404c02d905f0826430ca9c882f28b242147d385ff0b3e103c310867520fd016e1f68e732da2404c02d85a30cb6431a02dcec3013e0fb473996d12026202481d83ab0076)))) (q (q (ReplayFast.packedGroup 6 0x55451b8ba5241e0e0c4c14ba5937a14a47e789f4964b2c9446e4a3786ae07aa4c1c3b113ea14a451b45df892a177c25e82f713052b6e56d9619045225c24c1c7b907660ed41db8983240e4814772920b241e14dc4d389712c26147411481a10412082c3ce872b0f3e13b422589a31ca6267a4c1c6b90762260c4d58a37a43a563c8f249838f720ecc1da83b72b06584c28e82090f3a13b44c1835d12e226a45d289a293071ee451b898314662e96371816304525be2540c2c9058e2a02541c321147d2a061b48a18942f421c50b4a6b8e621eec3b34a6787660edc8cf4a47841e1ec22efc5df07620edc17c84c31491177e17c83b1076e177c7a8849b094a4e0a2efc3b1076a0edc90d84c3244e48e49208503092e177a4fdc33105b1241665a890493430424a5645df94ce409c4de89a114d50fee4fd917513f60edc95983b52542177c1e980250762007401e809f07f6478c7d18109077a22144078803026e02e40bc946087f70ed44fd92a10bbe00f41db92b3148e0ef443d88851162200c95d83fb174a49fc1779270948f27ec1db83b129ea4aea4fdd6d10bbd251e1bb83a48bbf27241d8928d07664db41e9827504f60c7c96d938f147e16fc2cc824b105620b441b87db20ce0b142ef48e1806a16062cf8f7127f50f4e2bc88e10b020f4c2f685d5139229644a38325063e0c4c52d8989147e289c1138b2b06be27b46cb899c87a70ec41e9912507664db49c7928d234203b4b6d494787620f4c1db9383076a4dd48138a4f0a064e32470c32713910f4eb68910b07a611b6076917487a70ecc4e496d1252e0ecc1db896319a6139c52580fd128e0e9c1da8461148e0f4c470914121c611b404f912e88db00f405c87f910061f5c442846d077923864b180fd08ca295c2308a470c92294c22689fb2b36165c47082ff045e26241958a3e94ff57ec79b4079a93e01e2539d245093e4f5a538cefd14e128be5178efd14e529f61c98395141529e6813802907622f6a53ad76b089527462308f529357269c4e889aa94d313dc7d484ec93672bb4abd436986d22d0c51f4981862228fa4b3c3111301256e4ad8efd12cd0da64b18a3f06d226ca4ecc9d914fe1f0c54149d98f7a1efc53e4369863e00942c08e0313b200a41b4820b046a161ca9083791bfe1e5c9fc829b0575276618f8e670f2e0df4012858127fa27624d9c9b3147d276670182be93a329d454049bb93323bf44d149b3933a29a4a67861b063e27644d995ab0c7626ec4ea835d0e6639b44e84a758a5629e2534d4cf0c6e0ed41d88419210e119a4d3c9a70a6214dc53a49a7934e14a44d249a1934214e429b8a689343268429989a6a2a347340769150a33f05ac27350b582aa1322852c6db098142461ae967ea04f0ed41db9026a10f198c1d983b501be112a82ad3d5271a12749f14f5187620edc9ea938d093e4902695c657088526f60d9961290bf08bc1ad90868f0b037c3c24699a40e483c281920a8b6f1b8cb2e85b70e0914261148b1710be5cc20bac17518750a9e2ca850882eb05d431d8175137a58a422f82a70d3205d263cc2312ed91a6634786992a2a1082635c35b10b126f615381751d720194b0890af2a360fa410880930b9a26f40ce84e8937b05d41538eb92c22546cad68065215e080ca3582851ea21f2c3e987b3011e011c022827f0416199c26c863b0d1e0aa422681e51379318e5fa8dad130e35fa4dec35705ee26f46358c75193e2ee4ad285f58bea59324dec9bd099627065d985370a6a32524decd2b0aba552c4e089bd18c631e4ad98bb09ea318eca944eb9abfe5844a1f46998d320ca40494699ac8e18eca3c4175854e05d4ad696112a460c5c0a64175854e0e74404806507663d4404980911b3a034c5a18045008e340c85796290ba21faca02952720aa0c5c0ba82890d320aa440a82f70faa16cc3d8858f0d625114369c4c909fd1a6614f8309212e4294367869882eb01941538f510126034c8579405062e526c82a96292a4e1fac2e88d0301220114b228809076642440b390b502ea024c5a180d31b3a36dcb22839d1d725cd4369883f0faa13fc85484e8a12301941538f510126034c84890ae9ea30a9c8cf8f512c21467e15380652c5242bc06990c78642430e6428c7105922ac285ac4611ed942beb088e31057d4246048804721221082854c7b10a2e12426c3cd872579429635490978b5a3f6a848c4612c5140861ae89de8da70a4c1ce8c070faa1ec4b1287430da60bf2455c8ab08b53d4618a94048d3f50bcad642a7854e024c34f89ee89231ab4248469f854e3d4434f902113a51a7e1538f5100ca023c557804720420a9434f96e70afa106c22f9466a04318ec5574f51854e487a629cc5319350b5e1638c4e854f3d443f38c3b1ea2320c153964500e20b5c810909106ee5c1a848c23906ce0e943d9831118b2523c5a54f519ea230ec83fc63b17d53fee84d8bb29ea30a9c7a88c3b1ff641fc5f584630d1d41fe0328091054a5914154901510120fa4718857d0b9a1a7c1cc83750f625d943ea505f89b2132282ac5cd0df23e1a81dc1b923cd4086642844f18f52e469be93c7095248ba153c2a706422faa153c46520023fecacf8c71073e0a9c5f58ffb20022e4262ac35b2cfd0a9e1cf8c551ea21f5478a8fed0f36021411b902101ea1184032943f07d2) (q (ReplayFast.packedGroup 6 0x296405183b3076e2f9437085d88867113406143698f7e155a19ac6e50e090cce3ce877e818b3154a7694988057294c0518a4914b20cd43da87330b1615e405180c50dbe0cc401580290b0e0ec41da86bd0a6611ac219836905ce0a74995930d06661d9c49a841911c65da2235c733045e31aa219c3b3076e3bf405183d389ea0fea19ac0c514b507fe2a58650818b409c06240cd87620ed43a840c5819a03120d4c0a31491033631b94ce818b295c06280cc8343190c40a40cd834227d2062ca5313b2296405180c512c603340d486490c96297450a846b0a4e0da445f949911be19b45d141a9814629244ec80c512c606a422787370a8e0e4452c83b3076e11ac293855711b623b43728a271dfa292a0d4c0cd0e6e151c1c88a59014629742358527117e1b9447688db0aae113453c40c583521cdc2a3839114b2028c116845518ee236c06286e30eae07fa062c0c514b107fe47686490c96285c52e40c58a8e2a0463b88e711b608b41d983b703fe0f4c47686e109da056c41080c5018e0cd21e9c6490c960cd645f90870e5907fe63b88db0dca23b43258a1305920da20fdcaed0a1906861d883b50669028e52c843314a614240518989089a20f446f892307660edc77e87bf0762289c0b085df024e1b940fd8704814707fc0d080a283ff0ecc1db850901460ed40ff976f14f107fe1d983b70a123bf452987bf014611340ff8a3f0f9a0f4c233873111be248c38086b90ec60dec3bf476387660ed41db879d0f3e29d2398c83d1dce25221e9c3d303ff11342848a5307660edc77e87bf07622c1446f89230e021ae42648127131208bc1d983b71dfa1efc0ff95e68e031c143728a268bbf08a4af3450981460ec41db84fd214910ce05183b1076e1b6c0a784c8884f1efc54343d3814658fc51f43cfaa6636fa1d3c08d07a50cd6321841e83430ec41da8637082d05ee0698e588147296c52981a114b2028c0bd822f150505ee051817b149626f405187b9029e0ec41db8a4f0a5254f446f89230e0207ee35c84c8834326740518a5321362a0a0bdc4f114cd028e0518a52819b0ecc1da89d081870ec41da84188147262452d842702f6028c84d8a3f01860c7c4e640c38a6e1ee4111953d11ba206c1d883b3076a0edcac184c92c26147409381a104121e740ed84ed06ba2e7451940a38146426c51f40a3834e14dc3dc839f06d2028c1ab8377066a14dc3dc82232a7a237448587310ed2186c0d3839f06d2238c2a283b1076a03344aa85df0ea22802051c39f06d210cc09681290a6e1cc43dc82232a7a236c46481a70a26525446f88c30a8a12541d380cd0ec60c4453e876b018207ec05180c5018e030c4a28a0b142a004c28483cf11765a823b5c2230a6e1ee4a9e88e70a8a312c5134763873e0da429b87b9044654f446f881311ce15143b589570ec6312c1888a0a8ed714dc3dc82232a7a237c40988e70a8a0ecc1db83950ed6510c625815b02c62044a58879509da0c4451548bf87660edc5148efd14bd20461d983b712b51dae4b1876383f603044ca81ec819b0e7c1b48a1f072a1d8c06680c514ca1f9c4b64763844654f4473854507660edca218c4b02c629c451644338a6e1ee4111953d11be204c21987b90a6e088ca9e88dd10362bdc4c04335844654f4473854513ba0e5406294431896058c19a45df93ba0e5432588f10dc61b9419a442782f60ec41db8427216a25c2213c17b07620edc21390b51351109e1148a5b0f7205ec2a283b107660ed41db85df1022204c45f88df107a54f422684c902aa1dac4d395832c261474b00899b04121e744cf968b09da109ca9289a28bbf05ec1d883b3076e177c77e90b51346058cb2c807109fa0f4a2efc22907620edc264812702aa05fc0b08998886705fc0ffc161144d05ee1d883b50d7205ec4c88a8503fe10cc41e41ff91be248c3df83b3076e1c1438086e5145d05ee35c83b1076a1ee44c1817b06d207fc84d876b0e0a249c4718433160907fe1da83b713520d7c29b8adb0e561cc428e8a7682f7177c4c187b90d720ed41db81ff0a3a26ac0bd8a3f1ade526446f88dd11ce248c48588770ec626a453b835f14d51d8eb19899682f70edc1da851d092a1ee435c854502f61f4c3b1898f131625c44bf898d0e622a1c1ca864b11b623b437289668ec70edc1da851d07621ee4114953d11ba242c4dc8a770e6256643b1472d87660edc5058efd143105ee35c87b912e608a4a9e88df1246269435c872d12e60d5c3dc81c529620c7ca7c817b129e26dc0628395288505ee1d8817b1377449cac7910c83ff1ae439581ff2c2626ac56d89bb12e20d7c51f8973863e25ca4ddc6b90e562b6c3dc82292a7a237c49189a506be28fc4dd831f13ad26ee3dc86b9137308a4a9e88df12461c1437186e5063e0ecc1db89cb1dfa26e24d2c9a9132f1c143b5c3b3076e1b8c37289ba83ff1e7c395879d0f7215141d983b5076e0684104820b09da112c0ff853712e226a44cb89a3133e08a41ca81630dc619420ffc3b30f3a0edc10484ed03fe1e4c39586b915b61dac51f949906be237c4d489a312461c023b5c357063e52c4ae2894f136e0b1c4ea46518ca23a8a396c3b1076a0edc56d872b0e661cc4396851d146a29dc4d2898b06ca1dac0949337268e4d6cb9284769307177c4f681271f9d177e24a85df137a) (ReplayFast.packedGroup 6 0x724ac3972302190bce0e495870a5e085c10385510b5a18dc179842b2012105483a83cd01f65a12215c1c92b0e0bcc2528f050856424a179c49b092e0bcc5278a5d0392296420a84b704be043c17c8f011df6109477a44b79d7a3a1ca9b84b694b3126c24b81c91dde10ac80642f38a5e190c0e48779149e1e84107908508260d4c7cc8fdf1dde3a8417981d517863eda0e4c7990f4214bc0e4877a8a5f293c2978a5b1c2114be2a6837f0a5e149c2968c2a8a5f15341bf8c250a6630820e4ca4f0a9a29640e4852f14be0dfc29a86371c35297e2a68c088a5f149c296852f185618dc6134a5d94ba14bc2a68551182a14d470241c994b215340e4852f0a6a37aa0e4ca590392293c52e844f181529762a68551182e149c60a41c994c62974a398a5f094e072252fcf1b211e129452f4a638932125c8478a5f882a409252ed0a320ea128c20a900894b3293c52d8e110c8629646834a5b949e153452d90c91835296e2a685370a62382a52cc54d1a4a293c60241c983923c2a52bc03f2b85072678d849909463c140e48eee949f083c1038a4f03c9294e85b8f4b1f96129c2d1803f020e1a7458c4a4f85ea081c10781e8949b14cc2938d1494972c6c2998b28814b1e843cc80a494933cec2818f44948f416428190928d971b2c2c74a41803e023a51fc4cb1832130251bc5950b323d9a51ac227160528ce3e595f294632fbc5fa4a2fa1722ce41ad8b3a945b18ac319858e8117005c00f80ad0116065c6bb45d987061762515c3970fa61ab21dec0410779258606c80dd027d0f0e2d084a30eb61ffc1e14355938a0c044b082c306aa0c044b082c303960ddc51d4a298f963baa513c1b32811287e2d3864494331f0caa74a17846628564de81e4942702c430c82989423094c2e785c724d5283606e802c90b308b442c4a0badea53aa500c06507650b56076803505aa54e24fad69b0495210e4218f6293db034401649e78d5212cca7349e38b9253ba00ec01d1f2d277600e8fda93b3007484b49d7803a3f724eac01d2c29274600e8a0c939f007474949cd803a329a36ec01d0db9102e00e840a93970074ba049c9803a4262457c01d115d096600e8258937f007470b49bd803a576a4bac01d12e926e600e9274936f007498149b5803a55524d9c01d2b0926ae00e93f4935300747f249a7803a2f824d2c01d250d268e00e95de933f007486746a1803a1a8244fc01d113d267600e96689337007485e4999803a59b24cbc01d215904fe00e813e932b0074a7b4991803a53424c7c01d2a11263600e943693170074a534739803a1ce20b6c01d02d905c600e817093130074a00402d803a00b22c7c01d0b1d0c16439886f10b6218418249839eda02ca4c0c75b0c4525fe15a82a5009d25ce34e961a92e314845ed496f8f3e1a4a4b6c20d148d03163dd80c4904f088c41348218aee2082066c08101991cee2bf873a92d71cf43bd49698086599a4b3c4ef1bb525963e38b0492c70374699495f80763e3a4aec5a11c91256e2d28bbe8fc708bc3f149598f8e372a000c0011dfd255e000900292ab000473549518002420a4a7c00120f925360008fc2929700047d0494980023cfa4a2c0011d5d250e0009088927700048264935800241ca490c001211923c6000902e9187000483b48bf803a0aac180951c90ab0e4c49048278f72303a241c58d090520862bf89e2902309046e6476b80762dda3abc36f29e50bfe32482fe8e8f1efc6f44731843a2c5a396c0d5107d1c5e41e858b11bd0d5618f89e68397072c38b433980023f8a19bc301055626d2181c2352bad0c065088243048a54ac508872d06021d1c233430194220c0c18097730e620cdc228874712d50c061818a110672091c12182452ee65a04a3582b9129a1e94323879f12d60304105885506aa0c7c3e1895112be08bc4ae89590a8a1d5c180838512de1d8c1c1894a8ec714dcaa543018726091c121824526224bac18092d48eaf0d5c0e543398672284412182452d020ae43cb82030eae26fc1d28377135d1d5e19c831f14750ce650882c90e8e295219bc72d04860914a358a62860728444e7874714f65dcc4b482c9063e2902180c33706720c0418194be8e8f090c122946a8e63284439687470e6225a23a3ca110e5a11542298a608e63113c4b2472d81be198c56c47178b1a15ec2c48583104d1c3613e89c48e0306cc5ed430597ce0c12376c01d046e03f4af796688c971efcaea45d9803a29b22c5c6e502c2204c42d892302fe5cc438281272ca5161e2e3827929e115e6277807c8a131c3438b87b0886719fc34395b087f737dc60585311bd50f4e3d287970e510ede37685d2876b47c453989428767011c04743b1803a1d0c3a393f4874f2934528437f8a5e14e429a8e1e86d3463c9a881d1241106a66498bb518e6426c64a40cd84c60342061c0d3203100764e483270039028e3e7952880f355e4105893a80570a1415040298f7254f2012c03700f1007600e81a90052009452b8637019900960d489ed06fe26cc51f82c51425007605183d303520ec41da80c3003a18dc20f401d87660edc00e816b09da1e943ca83b508ce1d8c225820b004a00a60158a30804b119c84381a90052161c1b88b410f02190c14c401d8146009400e84ff074d06a65298a5b14b210cc0d4853306d2237c49183fb0352))) (q (ReplayFast.packedGroup 6 0x4cc08780bd0e3a0434109854f040e15347c4900d206a39bc25f97291e16067c16086bf148e2e4c6f7817d1bc615046f542c1a10a104c2078fa521663af483c82ad1a610ac62dc81c90266043c05e871d0d721eac10b854f0a86153413d87e11f12403471d90352e52424c15f8c7f190e320462784cf0a0a0ac47d587bf1905072605e82c103920bb408684b9092a0e9c7bf8fca874f5ca408684b9078a0f1c28786b9074e2024a8f859901ca153c2a685511cde291c52b817d17be37ac6e88de308a225f21d3c607007e166428780e50baa08ec08684950f561e9c2e990931f960e9c127864d075e1a8c011882b038220a407585f70d950e9e3038213041e049c092803f0b3208ec08684950a9a424c81a824f0c9a0ebc02e882b074e1f5c04b802c85830b0480685b9821a1254ac742c1821a1254ac7854f017a1c7c27e8179021a072424a82ed0581072605e810d0baa0f6425f84bd039110a62948bb685833cbc7bf8fb6838f01040e3425f8c1e1de414f864481d715341fd85b90a5614a460840bd817a03ac12f8625039108f613d8191012503ae12f823d017a04343d58217040e154426580eb08521f8448a9085058203ecb42863b1049245612f80bd047a043426580eb0831209632d87ff864a27ba3f0c19d0cb503ae3938217040e154407586852db910a612f810d092a423c8028f410b46563212fc23d082a104c086825f092a10a4b8e84bb0d7e3d0483a8eb11f02413c01d809f00ba1f841758fc48d7f1afc21290588d7f15342a88a471ba110a611e8207042e105421480fb04be02f43d586bf0cb60c94a9a83210c760afcb7e46bf882a104c107820703ca154483c8f0b1d7a41640e884251805196e2a7852f8e4e13f2214c23d017a10a420a8217040e03fc71a442984f6105408682170a9e081c2a6819d065213146d8849301fe0084ba4425f817a097c08790491e6a40d42d1810f021a3a9c2a784bb0e4e12b427e8ef5206605e40e889a084bf097c79a90490b463fe408684951eb6221441a80431f1d097e08780bc847b02f42a7855104be08f449b9048847b097c21480bd021a08f4297810f1dea12ec81a4601acd6003c6fa452f8a9e154449b8ff8847b097c05e854f0aa208f43ad8937208d08f611e85a3021a12547ad888111fa0ee412f80bd078614bc2648625098114be2a785512de224dc7dd43c38b463c8212fc23d085202f4086849504be14bc30085a30786189477784c91eb65bc432d869d1dc50f0e1d5810d147e1a5c35f85bf1f223dd402183c28d7f168c11d810d092a196c7ad901f0d8a245441485fd0bfe3ffc8428f988cb7168c3ff4601817a10a411e825f075608ec08684951f2a3c6c86990250b7e2db47ad887b0c4a28fc34b86008c4b153c312452f817a10a42a7865b0a5e3c6a32dc0bd0852153c3ad8f190a5f14bc312c72720d514be214823d04be0eac11d810d092a28fc34b852f16da1d6c7ca90250b7e3d6c43d8601905217f42ff86be8a5f434c3af82f51fe5097e086825f1e3212ec859425f821a0eac11d87990f421dec2a6859f0a5e12ec2568f1b1dba3c143ad85bf0d3637c478285031df6421412f8ede8a5f1e643d0877b216e0eac2a6875b1f123c2c2df971d21261a6c6f88a47210a3e9412fc5ff28c908f6214810d1ece3c7c7b08ed90b36097c11e86010a5e3cec32d83ad104a220c3128f2f09763d2a312c10d092a0eea297cf671ec21d6c12f859b0a5e547c79a452f8c0208f451844298a5e3d9c78f8f610b3608f43ad86010852189479d951f1e6a28c61d585bf28c918967b38429047a3d8432d862488531a6c34e84291e89196e2a785510b6a16fc1f28f348c4b0eb43008f670b3620a4b6346018bfa17fc79d90851e4514be297859f0b46434a297c0bd0a5e1804b788fd9020e00fc086849527f620cc406813903a23b4a300c03f024e04342a784c50e4e13f40878179033a41247408e6327f514be09380bd021a153c2978469098a1c9c27e8179124914be01f81270a5e043401f93fb106220bc47e94590c021d6c85084ad2165180608684950d8a15b434e86250c01079e0f38c108c03153c2a68fd529be4282297c10d092a1324b78958d27f6409480f8fb710621d6c34e9452896f092c418882f11fa5164362856d2835097e34b869b18323d1205ec133146e043429784b7017a3cbc746825f024e24642648429ade23c9a05ec429017a3a82214c133021a12547ad8885106a3ab421444b79c3204cc51b8207041e12dc12f81d1024e079405e8217040e154430084150cb63d02300c7a10f321dec7b086710eb630ba25bc7a10f32180420a877b096e3b3a300c217040e154432d8eb0817b04cc086849504be00ec0e88ead1066193440080bc8a5f04cc51b85511ece14bc8128e191da6097c0e888ef01c603c4233908e8a5f043424a8f5b110a20d47568ed2896f1d6c215c6711bf50bce5538aa30a522a92141ca311821072680696d11e95043614182f3039204342978a4f0f421e6410782ed05ee301c18f87811fd2190c6684283821a293c2a6828285e754340e44283976a324c2958c90821b07242a7810d09360bcc21582830b625a5c785442b83920bcc2d8810d09361802179ca59021b1e84297879905e61e040e49587021a402425282fb1e0904360e495870b620434b4b8f04821b) (q (ReplayFast.packedGroup 6 0x1032422c63b108a3ef43e7885680fb5a442d5857900fa17c425685c309d9215e3298690908b58740a6863b1f7920a63888db3057d209631d82a5083a208eb73966f1cf1204601c904b017520269b1919124fe4c4c01d89728fe71854206451b8a3625b239bd2af25561d8493e4601882a0ecc031805f003e16ac300809308ce1a2438887f30e6e0ca42f88543054a405415448059396148a3fbc59b0eb624144c04737882a007c2d587a306521cdc15247f38c02024c23383210766018c02f87112df91cde2f8961d0a860e6414e43b187320ec410c41398212074401c80a5100a04e2300c3b30046011c031802108ca36cc4ea9013029915c62cd85fd075a140c34d88eb0ae2225c45b86008ddb052450b45838812147a1d9c3b3008e1bb4b4886d5025a02440a784b3029a11940488583046e062417680ff1eda04944cc46ed808e0244a9a812d0b8e17042c1857d008e02441d984652a361cdc31d86ed0d223db401387930fc22d841b695768fc30ba415447378766011c048819d025a171ca8d84652d22160c0a78a170b8215f411b80e30e6e03fcbb387e113311816976934f24fe4b5c30293608fc3131424087b1188e1da41fd47b1a7c64aec9858b7323811da629b852918111cde2328a288757085407f412d808e024419483aa81bb16ac39b8047025a103c230844b01ba023a39bc6570f0d01f6b13807d07551cd60188ed48a27118ca16433da17e1ad20eec13d029622fa0d3c23701a6085a096d69d28c504a64e48cac82230f9439d8e7880af1cdc1118dbf11b6232447283ad034e144c46e881b10c2237c42d83910f7e077439a833f067a416c04f812d02522044b5094431176015c42b8b810221138623c84e085230a440dc95a928450fb62d789dc875716ac2f8410f8b4e48ea02cc5a1007a1a741d581070952513408787b110f6220410e949d0386040c47e941505b21b140b087330f6a1da44ef890b07da01644114347868e085a3d8c4a9114652f47ac47af8b7a3d523d5c7ab0f5e48fc25192188f5f125c24c92228f572bec925436b8e7e0dac3bf47a78cae117c41f84472ecd1e8636789d88f331efcaea94311fe91d1e232863b08411b2e3d285cd0e5a0fa2353c6df0d7e1a9435386810d12086235fd4850dbd1ace2cf824a8d5b322c2948c8e8023004451546a38022278a045c011011510ce00884328a130044284460b8022182a32dc0112151124600884908c4f00445f146258022189a303c011197d173e0088a6e8b730044b07456f802253722b5c0110d59154600895b084e70044139454f802255020c3c011030d15360088e2c8a87004475b450f802240c2282c0111f59133e00886b287e70044b1743f1802258e208ec01102390f6600895ca87870044a6143af8022173a1d3c01120c10b0600894a4856300444c5425f8022512a120c011291908fe0089424843300443d8421780220862109c233113d083e11083592bd25462103c00f000a02e202dc01104861db43b9862f0b9e163a008c01100b5079ea9c803b2d8107262bf85770bdd071e41687db1e6d05f6301858e8267041c0e3410f8b4253fa086c62b0d2103ae2d6825e817b027411f805301790396013829a819350fc2e940bd908a390a052c887116215aa008c011014a0044086874d021d02963a68207041e07940754011802202f408687a10f321e9c05282f705ea132c1e280e50ef618dc06487f7064e03ee2e385ee8193029417a8011021a0bdc26583c505d202f4ac980c9026628dc1ec8011021a12547e58ebd020e074432640e5821a029417a801105ee132c1e282e9019202f424a8f0b007e0394ac98133216e3f2c1e1891d106a093a072c011014a0bd478586fd00220bdc1748a53038203aa052c10d040e083c05280fb01ca049c0e981e681cb00440728f0a821f055407540e5821a055407240fb80223fa2072c0a501d503267a58011817a04342a7854d021e004413a816500c6067481e84fd1b6e1324249857f062e09c2008c0bd02fa043c0868011097612b41ec87a1042e1e64103820f0aa20794075877b082a18dc07d9685211e41d475881d10f421e642a680eb0e9a1dec60486c308262922008c0bd02fa04cc087810d0392165c0728e810022049c10984c92de2395a008c0bd02fa04cc12980110392043424a8597077621f43ed854f07b2065406440e582fa04cc07280bd021e153c12083d9032a13f437e83f0848304cc08684950b2e0eec4428835024e1324b7882412dc23c9a120c469026602f41298011021a12542cb83bb10f61f647cd96af006e015443e87db075603942a685510482041c3eb809704260ac483895052116434a158c253002203942a683f3084a37ac3a383f08427043424a83bb110223f4442880f0d3a228c36281c10e9a03aa0e4c17d026602f412980111cba01547978133006a03942a7824f2b8620cc37e87f528ea13f20bec0bd021e04342a7854d0e4e196c13b85c70c4a542c6d885ab0992124c010946c821f094c3d787a10f32284493582770fc902f62a780bd02fa043c38f8050821f043c7a5417d821e3d2c08780bd021a153c25c871f09fa05e47978f1f1c9e043424a9670821f02f40868495039204cc08785b9056205f425e84b9095e196c7778ff91cba40240bc803f02125bdc3f9943b0add05f615885b90392) (ReplayFast.packedGroup 6 0x34ce6448c830a6e2eca457c8af0a3d244610689109a6348349ae935923224d1409cc49b02712ed6b278bb49a4b16b436f4be98a6e30125bdcb7b1ada2fa44508d6882ef0f0c0bb4a27944e0e2a68ac5510dbd33be65f858e99c716e4b13858e99a301048aa4cbf8dea174a65ac4ff09fa11ec2764c25806a4662293c527184905b6aca816c967315cc2bf86de83170a64056818b2c8922ae45594ae86870e2c1748b3882db59140b68342994f329c03e4cab8c2e0a5a653d51501b9324610b834b0431323e8a593e5257e5b6c9d34c8b8b861bea63fc01f29c131aeb0b829698ab0d243034c2f9332506260dc1612db22e0260cce790831305657c8b1308de2baa607d3992ace485a008c39700221544264406b842201ac15f4817815a205a604c4a92e152fbe27886fb14e315445384be7815a0a6a5f1d50b2cc92f863df87b51c492f3611f898896db16842d28b6d25992f0e2d4876f0add2efe2a8856b098d2e962d3955b28f61ddc3b8856e97470ba417a8124973b1714b134a7d87320864120c24114f92e4e0a2802c96ef286c09248cf9696320c5d988cf18f92dce4da872896c3182c3224b178c2e2c5a5a0d6c909912ce63a491d694ef13f453b84fe965b1f2c346408b8be6183cbb3808a963318f431786f28b1316242bd8644962f0d1414b4b058ad6539a0cdc19b032a0792581c405107d2bf6102821501f125be3c9896e944f289c3a54afb809e1f5410c41f78dca07da139cedb040609ca245d72d091509cebb3857d04e52bde379821884e3019c1384a2b803e28aa56dcb4b1766320c4ed8c7c86870ba4187425b8686096a56ccc7119123fec6414aa798e219ec6414aa380925032547d1712b1e4672543d5eb2cb92a1625287aa95071eac25493da9503080c10581e494fb1d0c2c74a2b802a28aa53dce3d0dea163a53ccaf90cf62c3a53bc4db099129d65508afd163a426c5904859892a3ea424883b48f1708b442c878b0ab5292e52585270a522c82539c229151d29c62b584c88677272c19d4a6f893e12a48df46f7a2b2459c24e915e8de71bdc379858e94db272c45785228c2b185410c4a6b9eae4e42533c70f0e320862532c4a9094e4e5a531c6e90575297e94691e3094a4aea52ec41501f9296e2b5858e940b2814b8f4a598ee21ddc10c4a578e2a1c9410c40e193721e02054c0a901c1294e1f3946709be520410b4a4f9fa20492524c989133202ca51fca3f231d291e82f84fc947f4d449a1920902724d3251bd4c7296928c68c780f101da446a517c1cb1367082c10189b303c5269e0e587cb134e1a32515c021137d28a60b0822d1a722e02508c551099e0bf2096c07d025a58424f7c07d02ea03724f5c0f32b3505de0bb821685cb0b942c742b1936a0ac24f1c7730aa1277e13a9570933f0ab47a3484588be0f920ccc0530b7a38ca0c5c18b0332085a414c05f2e7d1dee39c877a904b272c3f945078a0e59f2404c60110651ec645785208f370aec21b43ab840a0eaa3acc5e5145904360868ac48e7b107405882a48d63272c28e423d80c208f2302c7950f4a1a42300c039101a2004a1e452f815a267a28cc8330491124e08d817687675b5c124423d9112023203ec12d04f60ecc300805f105201f411e879120fe09ec30083b300be01f40968829003e16ac42289df0bdd08f603e827b012608f431d9534847b09ec049860100fa0ecc096805f105216ac11e44518ec21d7c9e9423d832e09ec194841d003e17c4b0e814d0b821034348879b07861464412421b854a0d0c154407d84f60ecc096805f105201f4b7e827b243d04362288cee80fb56b413d83b300c201f403f852f0b5604b413d83b300c201fc02f860101fe08e4249820504365a440118829003e56b403e8021047a01c408644938e3a17c419785c31a79043610980e30b56202409385d5098a04342f8814d065e170c30287b1061e0b6c209863705d2311c24992d726c64d1493f84d325d9124e66c8a1d0eb2278a086c7130e46124c2f7810d0b1e11fc358840d04be1072249c57f0bc6150c24985170e7a4ffc20e49118f46148a302c5f10b82170c488832f061e0b6c1748b2d0c09278e5179435179a426c67149df8afa3ef24eec75b055a35224ecc4ef09da1e543ce87a50f521a442b7445188a233d24d0c2a51875262e0e8859f11dd04b603185c704f204b211ec27b047925f644388352cd6000c9fd487dad3632aa2b1c8a30ac621f24b9d539122b51bc4c049058b3e168c92748eb8ada17dc23b85010819214e28185630aca39a4429847091cb221c458966b001e11ca451c0f1113f00ecac4865290fb03c404f97210ca5217630c8fbd1425194e01d8fb883df17f455541878bfa07ba055c0af0156061a11ec653012606743298601156208f47e4480985322174b0e465390fa0ecc300807f01c656b4030807d00be018c41485ab01fe08e445187270b5618041d9801f00be018c414887d2b5a018403e80e300fe03fc11c88a310ba2022086c653021921762f9829913d615f442e85ee90135a442d583b300be018c41495ad00c201f4071807f10fa180407f823911461b5437e8f6d0046084c24a889f05ea0bac404834d1659228e00f85f12c3a13f42e18299113e0bac474832e913f478c8b0876b23f521f61d9860100be018c414801f0f2221145f54857a926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b2559d37d2da24aa2520cc571941289e91791b327564f0409c93ba91d3264415f48cf8e7e5c1a425c79d0f3e174a379c51708310c362588dc885bb0a7c37942db85ba0c3442586410542183c0ba832f1a76053492d82da90970cbc16e82e9119e212c27e48cf861a0e141b68175065e0b7469d863104861f5427e84ff2eb23bf423d874b0012275a356c44f0d5a56fa379c2bd2a562faa15ed68f00c65a3406982bc861f118439642dd9a76053418688cf1a760cbc0e582dd054216b430786f305f20bb432187d5012623a41878209296a2b62474c32f05420be469d8beb0b5a072c1cd826f1566345216ec8cf061a18c4197864102ea0b6e0e586f32c8a36dc16d804505d623a401642db83961bcc18482fd05b60b74b83858f0cc2174a467c30d065e0bdc1c182f50c62190446780471b3a1bcc0b648cf8996233a486c8bd2da22902186c32f073634ec18681cb121a289c58c87730eda013c10c4a279caa34dc7da490d861a0cbc69d8d69065e34ec513804505d62432513c3091fd90c361978d3b05ea024c7f6830d144e2bb46bc4a278faa0e6c30586450aee013c57d89132a9a0d145134d79873629646b4c30d1fd934ee00e809297c32144a0b8f82945b0ddc19749a9803a013cacf96fc83c708040f141118afe04421f6c91f07d90ec63e783b080b718f402d41858f6a061212cc1cb04b11d660e589a884e70acc13942a780820a9a12ac2550eb10cd63e08334877b12941de45b78f8216da4ead68113a9274648f89d0904316144104997923e265a4c6c91f13191f363de8be08b07088ca4544e18e8a138206ec0dd00f906ee0dd85828523035c14841a7873a069a1b5c7cd06d5259e12a8a2c82df05bc4b3425584aa0d5248fd77306a900261298008903f087440f4395806e247a0ffc39503fd04ee01a813a90e3088c4384847875a211a690c35d2805329e11894c498a312bcb694be3904a25c2559c309056609a43d04a859a4233aa172c1b505c929069c69393094e486a4c1d0bf29bd1d466398ab305863142397d58f26f905a600b8a40803b05a418b801c88c7371c6e287b508c5194693f919126be3d549a74465805a26644c1446394422e246de8d3b1b8a36146d78bfd1b8e1b8c0b183950ca105a6232872f0dce118c0b4474797c617c2231c463194e1d1c3974513854a122414e44d589362a149c54489854a0d0415444638e5e18ec6fa9764803b144c70f81690a2635a42f485e50ea21cbc6bc8b5d054a007427f84fd08c6519c244846511122762244c4fd09fe286c23d8989051e163a231c4fd09fe1cbc15282a916ba09e4a8d85e90bca13547be846329fa5b9c05884df09ba13649a98f6d0682262435b84bd16ed00763978513054a2d7413c951b010e0204244807d08ca1cbc1528b5d26a63db400e4489810e02042f485e509aa3df423194fd01620fac302898909123842716c56b09d127f6a07941113f91d46193851285cb072c1728352823f047c10b45879a66320caa58c708a2705a439785131af20aa200ec01d0ea1144e6bc8d690b0e01f465387cf0a25161e3978d79054a35a42c3951b1c5931be5d98c8906be31c25d8c0cf053925d61c1897528312ebe5d7908106be0d646374baf977a2ebc5d84e3385be0d32421c2ad108506ae6fb8b951bba369c0d58c0a98eb327c5a68c9318ea06ac5dc46518e6619422facdf71816369c2fa8e329c6b4d7c93f911d2db64cfa495c9a51be11eee3dd8ff1125538ce60595a51b1538b61b696e70ea1387e044816885cb0a34172835096832d0417e4c8b8b0a185c64582189c3315ac3584e179e3a09f2708c17109d1380e9ef92bb274a5b6c8a44dffaa960a0c1af8d9186b236426fac27b02d137c6056829c95074f6c54195170f55095612a872e9af318ec3974d6988ca35a2037c17109b201ba0c1cb990452156446f8813030605840b18d789ba31ee4592855c9a8b36b45c287b92eba523c6a24d698dce1cba325d5070c952e065c096231fe9015e295805699ab03dc07a82168e5f11943974a7b94f6086261fd71f199130e666a846e936f26dc160472f8e5e30ec13a80fc8e5f1cbc2328c39187609ec07e4b35966a2d925abcb5716b130e62328c38904f0d744134c3981fa30e411c80f704661a3c31b8df0966b2d645b5909b166930e6232868f0c6e35a418b8313188e31144b78311187231044d7909b175637443ab8c3f08d630da6b4c4651ad137c65e38cfb19ea426c66e4d69809e1a3ca8d8c3b2c0a03fc31b80cf0be625bcacf8b5b19f232ec67d8cdd19ea426c51a8bc706ae34dc6b44de996b632eca478cf49b97372c673485790ae163a6f1d27f2b1e4cd269ecd392b7e34f26d8cdb116b1376eb2283a70e7e059a6e8c4650425332e1ae8cca91ef06e447b4d2197aa0d7c69040a186b202826e6c21d2b0119460d2865096af2dac1ad8b569b975d2c68d4cd586b633526dfc14102a200b26d9c7c10f7634826b4c3571ad233ecb1b835b199936c65b5835f166935de67d835f178d052e0a5813d005935be0da899c875f01146db8158801300241d74d6d99ba19ec67a4d6999f62d6c66e8bc7035633c25d0cba1149a342a69ecd1b16ca341c0d58bd09a73339c6758b5919da419467047698a5a34420ccc59503310ac6158951283175d9c0c543fb87f61da4608852b1be1) (ReplayFast.packedGroup 6 0x196e26d865a80531ee45928028999b2f1c1ae8ccc99a3436415690da9577449407691a0957338bc5624a89955a2aec55c8a89156a1ed438bc2290e2d32f600e8ac4908703b44214967997e259a65ad45b077d124e24983468ba71e742e94ca38a623872650c6190162209453d44298a6e10a264dcb9d0b1e27247164c95851a163a63ad719156131ce2d59696922b167c48a93fa98cf17f44704c5ba8ae24da3fbc4990fed187e30f93fa98af013c3484c55aa7e5bf2608d2c1257612649594583ab66160a607c50317c130162a1858e980356dc2c74bf18b5603ea5f6c11b05cd1b1e20488568d831b1c2b286c09727055c5c94be98a622c9a42ec0d32ecd0826104933710ba07448c6452786fe14cc29341ff843a07fa423c5bd108d1c0638081e88c0716143014b4996922fc46dd835d1b052f2e1ad8c64977736b46d385291b4921c64388c04975b0fec6244b7f9b4237841af8c0496f707443004b73a9d25b4499b920309364cca5a7c6bd0f752d265f8835f06b2365257dccbd18012bde81d802c9507342c670835f1795082610491a303a64562104c1d5039e4872099d16924da476493d81332501078e10481e2937f1dbc2a147ab803a3f9c489411f808254b208dc11b023d19564b386550ba5135654187ab094e135243bc37d03d521768ec958f24051ca62d6860b0eda1912099c1d102651c965a48b4e8e33190c15282a906ea5b9a30aca1306ce5b9a308c6110c291036720840c8e2b013caa689128e1f16647e046d1a87e3e1c32f872c8d93169c07d4557aaa6338a1e9c0430e510d2e101844a856f0e6c57b421ba6a246d40e79230837f47040e792408353197cb4e4183981e4dec24c938082db0aac42e41658afa15d42f7409186ee0aa203cc0791a7601c40b6831706460cdc15b87150e4a1c7c368804702ca024cb228db70122266403083d3089a03dc2ab879f0f5a013c57683c30fc20a9413f929b081e060c154821b06ae06a463a89590cf62deca47834a83070cdc27784ad078a147435b81bf11d20db45f6818312b2316c59f455782da1b4469d832315f50f4e19b83ab1eda15341e9804f15da1f841528613083a1b241548fbd06ae198c0d485870f922b942ab853503551b263cf84ad078a148435b86a11cf1155eadf8c7487a70eac2868913054a2dcc154434b97322cec66d8b7e830725642ab88e710ee13bc69b8d45030659345d6430b8a6e2fd215bc16d06460c5c03c83d30e321c3c36486d505ee0bb4154804f137e013c69d9591122655341ce82190c2e034c0ba830b01ee59146db829b29120d2c15b817696e708642869014968b14d42998c1087a705b419186d102ea03741e98d3b15f7592c5158bea937f34ec02389131456024242fc03d19a11ca601d803f22b11b460b6832300f234ec61d82a9054a205494d836d04fe024c5f580d30bea34cc210844d01ee37fc3688dac8dd716ecae146d197ea336c6bf46ada91e32e221cc065087119463ce87930e5118fe6838cfd1a1505b603c816d08370aa461d425b84b65b9a1f8c7a518ad0c2e02789132b2258c420d830b2a990ede4cc87908617536412dc68b1cf105b669d816d18760ddc5f5416d80f234ec0498b43065e05b4023842104b60b6e1c1838515b1096e1ce8fed009e0c2caa6825b19a905b66db9645123e26fc3d2816c82fb125c9eb415b88fe1ac203cc1751b3a2eec16d8d3b062e0c8c0ad86b90e321c7c38e85ad0da21b2436a82f705da0be44eb8079076e26445f54079854209fc6ce89d70c3634ec038826f2d1a0e9c0f580790e5619442268a210bea25640be8d75291e2e620becdd10a662fa20adc0931b3a36dc0ad8047133205d420a85af0826111416d83231776176432186311eda565406e96450c3634ec1f8817d0f3e148c5f582a104fe0a1457d8baf0bea161c3568c7087e3056c02382db177656541918d3b053e319a0adc2db064636dcb228d3b02b601141f885a70f0e26fc5f543f19776056c17a804501220184b229713012636746db8999207a0b6c191861b1a7618fc37583af046617642a683f1089a06cc42f4adb968a31cc33d8c9290bf320c6328c811912217c63846eb85d60c8c5f5850d0f4a1e7c1e9866109621adc4eb415b85b60c5c6db9645177634ec5b982e92e260a8462a8bbb16e6325416d82e905420c8c18b81751b6e024c69d8beb050a0b9cb64857f0dd653c428683d309ee13b40ad8209111252d42268ada98ab169c391878718aa0b0264acbbb16e60b6c17482a106460c5c69d8beb050a2d02633d53117d52dce16d8323062e024c5dd8d3b05ba0bf25a2cc6718e60d6c64a48cf8b3223ba3e4cb45181505f628683b702fa5c1a31fc2a10c1e5c4c31f87c915da2dcc28688cf14ad31b61af8d7e8ca316d41508285175e194262dd597291e316a62bc79f0d6d048e12281232d92307e145802c97e32fc460f835b17f12eee16d8d3b009e024c19189130a1a553418b94f128f61f246ed46038aee1912170cd7719b90b6e69d814d05b6024c5a183112d1a08e4b1f817518760ddca5887950f261e5c2e98bbb2c8a5c1c3ab84150396275c30182e104120fec65a8c49a71a5b4495d4bbb85b6024c5a1968d06ee52c43ca87970ba6072c11c8f6d01fe033cb83860313ad115e367845708312c661638c4895f72eec6518c9b104e)) (q (ReplayFast.packedGroup 6 0x2fdc2868bea8d9311b48614483835611b436441dd857e0774ab9446d96fe0bdc193846d01fa11345bf829f035609dca958cd315fa0d5c32185a70baa1f542f68a0917b217145ce80d1090608dcabf819f019e04fc5b18d9d02f9120e4fb8da7170a08a4600446d8c862dfc14f81ab04ee169c1c182f505d22cc402582bb0572263406b80db090611b44868a7496ff06ac32185a7183e03f4a6384112cea0c9c2f68c4b167212545bf8de2989706ac13b864314121434617ccb51892362260fc327035609dc2d385ed0b8a2cc4b088a7917f75a1455949bb83a607548ae49ad8eda1dcc2b748e78416112a0e2d13b236a4b8c9558053027506ae0d58377038911b655d96d108da442a0e2c1ab064206ac0e281ed0416525cb3a94b10f26104429180c10f660c7c1888b4b190631645d98c81072605844d641c583560c840d5832303560714473831f19060c7c5588e670f662d2c3cb823503960c4469b84ff1c5e104423381eb27fa07a458f844b024e26f41f08bfa838b06ac0e288e7863e393a0e2c1ab063e320c0d583110c86307c18f85450f9a08b42af88e717662d2c4dd911f01d203b462c8d331896464c0e291629377321c09382f91a6626ea60fc31f1561305645f82b895132a2458e4b519946389a5a7c26300592d365a095571c792a26597852d164d26ee54489bb22a22d3435e8b512ec2318218cc3191c2d26ee5a789ba96332c6462f4b4f81da45dc8e4941f23452bc68da80ed22751c163df870492672a5c5788db7059237e46cc893295e336b45cc8af11bf92a5e60a8a90926724cc5a78a9715e311bc6be82c915e12d8e5b18da0983b07a4a6d8df097ff1b3c4eb4bf99d06275a5a2d6d316e5284666d8bf90a620b2460e45cba3c6563c90d42678cf22c420d5c26703562faa133c1ab0b96284407e844d04fe557c142864314dd06ae19285cb142206ac321827d168a2ffc19384fd0faa091414f80fd19a62bf4307870d062619042308d791a7e13b42dc84af0962286c4eb804b1682099c60f4bff8b9628440d58245053e2ffca638c2f29692ffe32185cb14222d1413e80fd01c60a7c38684111c6a2dfe5d6955705052d1607e844d04fe186caaf8285050617d433d8e12872b002c1ca41ab864e0c9427f86430b9609f450880fd298e038c14f84612c5259d470181ab168a2cee5bf8de289a313448864a119662430c1938a11218529e623384110f09284632187d50b960a1c1ce829f048a09f41318265056a275c2a8856b14f22e4c5084a79970e05f46ef48a182460bf2386cb3b1e29172e5ff8a7901fa11341508357070a0e0c2e581ab0cf636846d68bf511422e12268d29909a24b0a2e5c2a105ea012c1c2870d05d20db41c182f706ae29e407e844d19a6531c30d88272a4e54acaa680d32c52172c20889d70166120c0668aa6904f368c4fb8da7104e2fd25ffca7919a6531c19281a717d52fee65885de971b35ec7124a7994f22e345c390c2974f03b48be4a8faa4e58a44c6947d057129e624a82a106ae29e4a938b3094f3119cb428dd914f203b45474b3b86263c722aac67b16762fec2aa8bfe84c3098413e4b9188f6275a5c6c2a107062e4254bca97171a0b245d34b1b963636d41648e0c9723394c1508e5505ea0d5c32182f7172203f4226890d0356395e33d8da097232cc4a938e571bbe5a145c84e57aa4e119a72acfc7270e0a82617c14302a630ba729c32505423f1cab9957d0c860e0c729470d84861c32729ce4f0b0d324e45f942298db2664abe42838506324c636833106ba0a0a6fbd2832b1e4ce26ecd1072b1e4482227cdfb1bee113c6ec426d9e2a09ac13680670895393e5588c8508aa320a714c75f0bb51f363e687b90f8638a2506c0d91419392608d86069c8312c417586b69c7b5bac17e43338f2a0cca438cddd1b4221c46f04e3b87be32fa716c7a909d1387eac7864d2405387605a958f1e51384e5fa8dad104f209c6bf4dffa6e6223c96f433d85fa0cf41da4847a4a64a24930884725213126624875f1b4537d69e093c709464df26c1cd8326b9376e39c877e9b934cc4ac7927c9b8b073c8e44dbd83aa233a6ddc95b0b4616649cd4db7970a2fd46d589791ac9368e6d68d49058a37ea6c8cdbb1c260b245904d75aec6147a637cc6f1aea36426cec56b091d3656940958f266d05f60be90549b2357dc94a4c939b2236b2637d2c72bda4a3a0bec17d094631ba0bec17d27252ed65da8c929b074d8c251933498571e546bc4c21985614b46104901802a24026bcc79d0f4a29ea6bbd6d1263535d62518497257106b60d68a1093070bf4264898316810ca619480789ad3027c9314d51a3b25b449014cb5a5825b449c947a98f3a1e943d48a7a993b0c5403c4c6f89324e0a19ec33d2d911a8e351858e98bb4a048ec81d122d12d3664e8ab5169a317464f822503090d2665a862081cb185c1a480e50c0d29be6418c651912261c5d946f78dee29bc6a891a6977314e45dc458798de161a6a2c0ed2a5d34eea2d8980992b1efcac587038f7e1c0a600c67b1b5615046d143d987b2325460049bf937e1f92518ca3101e203cc86e4cfd80821f7a671c7cb01c107de6388c8718b232245d981f718f930061ec8c008d67188ca3786b297f32fe46da85311b75336e5508b1b0a622c82070c01d06aa0382592c9b928e1) (q (ReplayFast.packedGroup 6 0xa8418f83130652057417e81cb0cc20a1418e8b4109aa1ac45a48d91163628446ca42e783960c9419482e7010203dc07a85d708760572173c2eb008a072c3cf87a5064a0c7c194808d12020b9c720899102b90b9e598825b8f3e24b41418d88834713047e784c1064a0c7c068832904ea08f40d1825b053e0aec17384ff09920c0437b84fc85cf27e448686a484b7096c26080d105fa072c0d186310c820c9418f8313065208f432182a105ce021c0408889024613f43ea87a909d90b9e06882a109820bf40e581a3064a0c7c1898275047a2cc42fd8641057e58c4142820b2d92137a12dc4c101a20bf418f83130c860a8412d80870102048c1da84c71675096e06882a109820bf4192831f0626190c59882e71042173a0d1c63109820c9418f80d1065209d411e86430c361044249829f06da0aec2e981a301c613f427f87d514ee1254264897b08f61d2c10c80b51d125bfc57b41a381a201c4321823d06521304249829f04ea0aec192831f06260d5412d84c908d21bdc0d145d3889a2e72249c4110c6219042608325062603441948275047a190c0e582fd0926174c65f89d7063a1abc2648be48ba72d3427d449385420bf40e58325063e0c4c19484cb0b9e2cc4043808101ee03d449587d5052a392466a903b02e2124a2e7c2852d920ed45a48de283472a3454a8ae11a52068cab642e794560a14046801905cd1306192831f01a20ca413a823d008a0bd40e584c10b9e174c2ec899f09f6056465f8bf88ba7034431882f5039609d428682a112561904192831f065208f4321861b089a03dc60e84fd0faa32fc1ec8283104d173e02286d2898318c417a81cb05d60344192831304ea08f42e9850d01020a8449584c12d3a277a260c2a10c62072c02280f701ea307414a85cf0c4e130437bccbf17211b4e0468a2b1661174e0688325008a02345158b628b9f05644f09713047d1726420883710a24bbc83392ce83072bec2e496d10305172637b8afb23de1ebc6a744df883225c42e98be284d75a3c13582b3023a266a194c3270651115e50684488873223c92f425b952a173c56f86bd0f6a172211ec0d1047a10e46ac8418847b08f432184570e0203440ce871f09fa137c26c807904ea1434043806509fe12f43698f6d08320bdc17681cb05420494581825a8da703440ce871f09fe12f424a84fd09be137403c82750a1a021c03280f701ea11843a98a15063e0bdc3ea82a11802294c14586d2941f46d4955876b26091c0611e84570c861c024efc25b08311c06068819d00f20c9c27e84d904ea143427f87010992267e0ce807905ea05140e582a12aca2622380c0d1033a01e419384ff092a13f426c831f010e019407b80f508c213243a982eb05ea05545c982a11de2294c369c2831c39115e068823d033a01e419384568b932a545468ad71a521b940b096a288af034411e819d09fe12542e484fd0da60d5403c82750c860c7c17b8457054238ecb4287011b911cbe2b1922c8da7034411e819d06aa1b4c38f84fd08ce0f7c5ff84fe8da7034411e819d00f20c9c2e4c0d100ca08f40ce808d008a13f426c86d2847b283c11e85c901a2360433189df00f20c9c54746f38f3e1e941758a4488770bd46ae8b92847b034421d823d011205d2352cd6b0d4a4a348d0938f15e64bca352c99f2b1e4af2271c72f255108f6068843b09c601e4043864300ca1bcc2d6823d0c6209d419382f70396176415086a50d9e163c2e68c2f2c5a38ec60c46a58dbe2ce4b6986a509d20faa271c6f301a201e413a843b0a1a034407b8079010e01943218327063e0bdc17682f903960964150860f12561184a33943f1672125426184e319aa0e6409946f381a201e421d80870c860c9c18f8c1f047a1f541d586310c820c042ec8c2f1c5a29ec3798bac985f1b44a1f84011759307e068807904ea10ec286844d01a201e4321861b173b0c7c65a8c2f18920db41c18826960700b45068b02887710ec507cb9d01a110ee0688079064e10ea4cfc6792b1e495c4cf92648877034403c8275087601943218313063e17ec0468019008a283c59880651d7242bcb08821113e617348078b38941f2cc4857961128fa283a600c2a12e263244b834b9d864a05d2104c531204104ce14181331bee5b442cc8d51261e08240838e1e941f11b4142829f141d2dfe3ca8d792be910ee068846708762dfc19290c696ff01e413a82bf16c70c7c5984af7807a0f044428803106a02e4b7789691ad12b9e331815c947716647e94301860229541628a3a951f05d46c0961102b929e61d187d4943700d403a498d88da3c724bdc4fd2e5635d207dc27701f5173e4bd8ae688db549c23644839a06036c06f83e688db2a3cb1485732a8506ae2d3959314120aec59840d181a206ac191910081a3190c0d585a708da1c9c3ea848315fa03f466991e115ba17b45ec856f082215fc2e285c301a2173ca9a84fd09da5cac50d84b10e96012c4cc8af68e0334dc364cb31050a0a0a2e7c727170e053227cc32505ee0ba427c833b17b5120e0d5846d0e4e190c2d38483092a47842f68a09166215fc2e282bf2c222634143828514f2080cb42829f0e020a0c6e4448386aa190c0d5846d0e4e1f542d391e109fe2b742f68b3109ea06344e4857f0b8a26342e784ed14f20a1437994ba88db06ac23684830d92) (ReplayFast.packedGroup 6 0x8dc49c883913391d6692093d525764f7c08496b28daf12e425f8d2e8d4719a436b464b96562d4c730455f8fc61a8a2a0c5410cf6157c3258d668e031f8c380822516010a9e1088125141905de15381768de72afc56986e50de62a2a380c7e30d462e2237bc7b90abd1456a9e95bf11b623246728ced0a2a2f12379cacf10d22b4a2e5c02708fa38420e3d74f159d05de0bb8d870b964db49c9928d038e2362153d58f02ee361c2e59297258229fc153462f8c5e29ea378cce9198a28d45b346eb99722d64675818519d91a8e1168a72818b2b545618acf018a2b0215dc60b0d4509c6a9f827105751b760c880788da7067403c46c995922a6455f8ad515a625e454546af99c219ec68346a78a5a380a352c9c11772327a313c41500b1184e20a85d88bc344fc07691ba8bb318ec02c42e5804e0b9414e452da29203b48e0443981da4572159c43915e102a615980a8863b0c749a744b78eba12da23bc91f11d109ce1058272800f0c4c64e4003806a00c401b916b00e24fc48bc917118e612fc8be84b522e61a6c24a8005081e45bc8bb850308ee22dc0018007082a45ec296856911320ff22ebc355003a29522e9c79517dd173e3ca885885632fdc158406f802a01ba2e4c087149115c63098c8a8a5f1dd45e140118fa60042045d6bf011514b624c85708a4f16a435340bd806202f225bc59b096d13ee2d686dc89f317842938c2089c7346c688853117a1137e6fa84e2898f584421b44c1813e0eca137c26f185230c42948c2288a734045638acf08a633fa250c8a51251124e15f8a63041653aa1d9c03b0765123688691130946440a21dc9bd03d1050e0a98143005909be5a885370a56388210dc26f043510e607980f121c910b63078a432b450396072821887e3013c3cd43bb959e345c1648ce686d31e543d44351850e2d3a19dd1a9239245dc6a690e4863b48bc9dd8109255246cc51d93c2842b08543d6883e860315fc4888e1885bb20fc222865f07d509b62cc88a2841320a40464133826606b619390c2826704cc86141aba80a1e141364133864a430c0d6864300b2105420981330b5e0c4c7e781ab008e060c04683cd00be20a430d8209053e30545984209892a0d5415082fd04fe2cc414282bf11d25b24330815b050628fcb1a82dd06020cec3da8531041237b41648da4835701640998fcf062606b43188643082a104c2d7861b04fa282418e829f03550cee54f8c0d08a6300a18ec2fd16620a8413f85ed0afe0e7414282bf2d92082c28f874b0ade1ecc1418a3104110b76940919326d24d1c2d188a284130c0454f8af504122c320d6c1ad053e0d5c13a813300b20c4c1b682e9166226347e782530c8610541aa85af0c3658c4132826313ae0c741e382dd09fa10b471b899a863b0d5416e84fb0de20cec4998dde835b04cc02c841504ea0c4c12981ad054207ac32186c885cf0b9c01c803f22e10b9e8ef803b22b90b767178a9684df26ec1b4426b88fa2e8a12dd24127c612849ea41338266430a11ec96108910786131899a83bf292c54441ad94622a5a099c2eb00b201241aa85af1dd22cc40a284b5117e10ec4cb826307e22752068d3c1278e12649dd405981a2016413d953500f10166068805900f20c84068805900f206443218329062a06b417b81330eb20a840ef8beb0542072c2d686b90c36143406982850cc226443d086a905062dcc43841df80f201fc042819d032e0644a78826f04d6130c59c41ad81a2016403c831502660b740688059026601e403f8085062a06740c882fd0542048c26381a9876a31f2099d0c300b30c7c06881df0102021c02c82f905ee04cc11982588267016417b82ed05f2034419481df04ea08f432185ad0542183c0e581ad1eda22240d4828b026506a64c481252da61aa4240858f03522f6a0d6c5ad0c1e072c23081330faa0e6414289a5035a0d44425858e83bf077c02c82f7289d077e068805905da0bdc17c83290b5a190c59882a1050a04ce1418133092a2d120d1c1e103be0f0a08dc0450322023202cc0d10652068c0ae811b0c820ba417a829f06ae068c30487a5064a0c7c068832904ea08f4321891f0cc2198c4c8952b057217ec0c1820b00b2106442b84f917f5016615c820b2a560aac3cf861b0822148c3d2879f0d6e1a5c0bb825b092a10b473b80588237068c19280d10652072c08d8d3705ce176427f8ab315ce5a12173c11b1a6e068c3cf831f01a20ca413a823d0c8610447e7956905d605040ae82a10c82072c3cf87a50556264414386b71312096e24684cd1bbe0b9c180825b0a5a37bc35e8dfe84b7468c12d939527324dbc01d86bd0dd50c0658a8dad059237ea173d6d104b6128c21c929e84b74a64447925883070064b4141779b76256c94a85952521016602c8847049620ac41985c923364ddc5bd921480b35b441dd887b108220dc66b805902ee060c833925110a249520c1d26f123245b20bbd1dd10a2475202cd17723ca49cc94c8f4d00b1046e0d18609063e0c4c068832904ea190c08d864102ee057417e82a1039619844c88285050e0c7417189891682060c6ef4177864a0c7c194804502ba0bac0e5879f0f4a26443798e4104b5046e06882a1034618243d687a5064a0c4c194823d0c86190420882e705fa0c04043808101ee03d42978123023605dc26495e28603)))) (q (q (ReplayFast.packedGroup 6 0x2cc196838d0b86169c145831305fa03943d9872901110cee042805704ee03f451b82a9089a0c4c18f804f0a1a06fe3c1801d05020cb417089590cf6022429b8cec819b03349f981be819b48348c881d126b9022600e832d037208a42ae88df067602242c589f08113057c6754085863e0c9c0668057003a2e94066835700ae09dc00e80fd298e11341a1836708fa132c042804f0a1a0cb43e19409011111f602b80cd01fa531c669834306ce012c00e8bd906ae09dc0f6841f081250242aa436786ae103ca0495450aa90d0e02b94c7019a0d5c1a1836700fe5024231c4cb0c7d0d9e03f84ff06ae5024264972b0aa90d0e00e8a7906ae09dc2d58d0f0ade50242868b1706861552044c01d011206e4140812f11960cb667397271a2d07b603f84ff09fa132423e84d913d9033602b801d01fa189c15280cd065a07b4a43836715ba2ec2066c01d01fa189c193838500ae0e0c1b682e90626007453c8bd901fa334c1ab8277054a118c06696e7083d033641c804b19a6531c51180cd01c6173a066c07f16ee00b41a880cc88c7007456e8bd908c211342ea807f0b56343c2f6850d0b86171459b8c9b1aa6063c51088190a82192c231426f84de33e202bc05701f918fe69e8d39104218fa317c5af00b117763bb87710c5d15562aa8cf50e522f1a2e7c5cf2da24b6c5ef91248b9f4a3492b90ff2215155667a95bf19b90d461938a47170d015e193831300ae0d42268c7a50b9d015e02b801d0c4d06369f2818d23850f2e59a87171b95015e18f805685230a4401643c986260d4613e825306150cee6628d1d0e2e345a0bbccf9197633742378b5a80af015c0bb430b80fe007465d8cf919ea2d6c5028cf682ef01fc226827d04a6531ca5a82a906260c9c0bb8783166a2a146e5971f056b2f04b728cb8852b34442988d1a80af09f4129844d06ae0c4c193805702ef01fc0428cf50cf633ac65c8a0516b1015e02b827d04ca098c5c18176848719c4167417780ae0c9c00e88150faa0a9406982e906ae334ca63827d00fe0a5413e82b504fe0a2451182a3102a034ca0c8265003a1f5413e824301c6323c0bb841f06160f1452d84c482ef103c48681768617038ca63844d083e380c1fd80e31c0609f4121807f0a46201428f879d079211a465685f5108e14d42aa4295856a0c9c1218b8709fa2ddc2dc8351132e0f2c025426f997628d466e405780ae0d5c2268d6c80af0d5c94d82a5102a0db4b73827d0e1a113402b844d003a1a9c61689f70616368a0bbcd870ce205da02bc27d0e1a0c9c9f894c700fe038c5c384fd092a133420f84ad0a3e015c137829480af531c28f807f003a30b44fb8bf51afe369402b8b84866f4f8415ed2bb238215849d64295867613443f185dd0dad0a2eaa2947b10090a063858bc484b32e346e3419980660662044c01d011108de6658cec837301fc00e966283370ab402e828082930b84afc88468113013c6708d090a1a0b14657408580fe00745b38d172c0633a203fc6ed03120644042807f011208dc12c8315064258ec1c18336815b1e5c3cf877c811305240448237015a52e414a414981fa02b60a48089015a00741ce839717d5052657e80ac81f30db414582a0815b0c9461d80f9015a05241e6857b031203d411b821703721054192844d064220540cd40f9864a03e461d418d90964af207cc0ad031a03e4abe41a9a2825b6c9d140f9aae60bd420a82a8815b0c9405680f9031233541908189062a26bc15e40f9864208dc05683250db502b607c80f50312007402c8b5d046e085c0c88325031a052415280ad133a047415482f7035103e600e80f8909715849d740f980b2063411b80f905520bd4ab947198c861c6420f43e787ce0f9400a94ca834f297402c418d831a212c0d383250529212e105819d2af9211e72b8ddc8e2b007438a470b8e162f4a410c8210a6a14cc5eb483996da528a413cf312881208668d853917a11f8e8a792c527525b6c9f4478793fe1e1a3f0d02b174234423d7ccdf17920d6466744ed86d213b23d6c42d1f7d1ea66668cfa852b0c8400e8bea8293052400e829500b21ea4154429586420c5437680890312007414a87a903961bb40448189057b06e415e47a98dda06440ce8149270d1ca62958cf28ddb08dc00e83250642352c5f542478f3a1e4c394419b975e2a9a0a4c149048e3db4aae414982920214123807f011210543768b5d135d052612381491a5e091ca63819a8f43168c71f479b8eb24b242cd92ca8eb316642ca85932599091e0a782468daf1b5c8e44745acde536414d87450a391b5e96193e90ac24ed2123c247033a03f436b8247095a06740c694c7078e10543f08b5d024a31b236dc01d13d11b5e123819d064a007419089e52af9091e11b82471a590a560d38912848f02140c486d7046e131418a82950396091c23e8999133a0bf4b6588f72d91091e36b84c505fa5b2c1234481882a0a9214ac3150642062414a838506e20cde04482bd8f560224b4694f1057a069c2be8be6852b0a5400e832101120cdc0c486d7098a0074a9a82e90db612041fd46db892a05e492092bb27be3dfc9934247848e537c240c237090224e44ce46d78dae12fc17b81ea89c72ea427141b9837235ba36bc2f7003a54d417686db097212cc25f84950dae06240e58179052a1e6c1fd87588f37) (ReplayFast.packedGroup 6 0xd262ce83488d7f280406e46af882a35da356c5ff0bfa4c02353cc8917962a9a1e7c07f079d1a96307975e8d171ccc1ae901a8d0f072c4ba467f93223502056c0ad1659198e383883c8713190c1c4461f8b3e187a325c38703d50e961d283c08c5300ecb6682508beb5aecae78e8e898f18f431984c70bea16b4226858700960e743144633863e0f22314c6332ce5131e0038329098d17d601482330af617d4303c1e505ea07a22fad4c70be701fc4d180788bbb07ac0668bc68b9f1f2c2d4876d0c5219f44f18c048b7f16a410c89b91a2915be14185f52a96318a2abd6112b8d155612996108a830c7c13a8071062601fc510801d009e2cd4286832d12b254f446f88132cb205846528cb9058a3312263c07100fe007423eccf919ee2d6c67a973d1975112600e83d380b20aa21e7c07901f90f2661d801d0792189c04843cb84520f3c0bf43c980fe01e4a4b43a780fe01e21d2c3d310bd0d9e03f836584f601e21a3c29f1f7d0b7632782dc867b01fc6f4419b8b7e066a186c5a90d7d0c263528bb4811f01e403f808e856b171473f428b809e0a2a137c27b0db906ae39186890299062624b8ec482fb1af4383973882d30a7c0b4817d053e2a4c0b482450bba29640c4860f048a17ccbb3801f16fe112a0c4c4830f0905f63318371132505a630787a71f7d043e38d852681cb1764087831f2cbe0c9c192831f005225bc31b8cf519ba2b1467d909b1c5e2f1c27f84fd1ca20394159410f8bb2043cb30411b99ee2b1422a8cf4821f09d42ec831f02fa0c940148313064e0c7c087806520021a4c3d9811b0c6e09d4038810d0d76298c38882032c762cd40b481890cf61ab20c4ccc319ce05844fe416986ae2a141e582b4821f18dc0c1807106aa043c32b8d2b0892115c200820b040601140f282e10aa9043e31b810d19f633d43dc8de8811709bc5ad40298052184c1ce83970d7500a6014868508ce184c208808b021e05343c28323086d022e2d380fb063e131a014c0290c260b6c0038309064a022cb0884110355022e16d80930c261aea014c61305b6022c19485ad05f20bb417b86b90126001c038844d0c360d5423396e30c561a1c33f81eb02d2569c0ce84fd14f61cac35d95dd0d16288459a8d6d150a372c5d49651005233220b4c3290126001c0b4832503d603345d5416980e207ac06683671669052600c8021011d024e190831f0125022e16d841501160524b718007061a0c8419281690ee21ddc1d396112df905a616d841501165b8c1868149064a05a40c48191032e0bf419e952701be0d1c0b3433d882a5b8c18681490ffd0c360a48309812609d418f817dac221aea0a4c63900b1022e309814906420c94ac8845f0115052616d86130116024c13a9611063e117c21b408b8c260b6c20a844d06aa119c208862b0c661a1c33f83290116569c0ce84fd09fe0da40a484c914e20e920a4c30d2df5022e0a48321064a065c0c88dc302d2022c0be836f03ca059c1058c5482fb0d5c1c595572dfa28ac0478019092205f4357408b864a370c0c88321000e0bf40f5808b1456023c00c86072aae1ad40be8a831a61022e003808b067a1d420a4c329000e024c13a831f0612132c0a4835706ca0dbcaee838d1a7219ecba7436586ae118a0a4c4cb03d60522184c00700e20d5408d806100ca155c67d8b5b2caa5d7467a42ff80ca046a16dc2db05fe184c18f832706260c9417b830886a30f7c275433b96e22bfc54842ff86760d5417f861306a20d94343867f05b60c7c5c384150c5618cc538858f04ca1aea1c6cac3157e2b4c51a8a8a86cb0d4417f86130676119c208841506ca0c9418f838c86cb104423381ab062256421a8c2ff06760d94343867f05b60c941938415170e13f41a88a7112cd0a9e10582a6874b1364677438d86a21e1421b436584fa0d921bdc393071e35921bccc0d153e0b245fa43658c26119cb08880685ff0bfc1b283210c260cec2268637194e0b846b642ff86ca0c8419282fe86cb184c1b2835718760c4c193831f04fa094c0bb4365817e0d921b3cbd1178259445ea436586ca0cec1b3863703d63ed21b3c313064e0c221b2c33b017e1054265890d28fd0cee309833b18750d0e3df87168677184c17a832506260c9c18f8309889a33d45ad8cf919ba32ec3e3871685ff184cac842db8c2630ea145cc932df90a0657c835f162907b63ad86c11cf650aa0dfc1ed062206fc025830905521eaa0f6c04b00fe0cbc0df844d055208e403f83a50f6607b20dfc1bf03ff012c61d41bf809606fc18882da837f1184025807f145a0cbc1bc8b4306ca0dec0df41ed986a31145a38717188106fe03f801d168e311461b8c35188e2eac6198c43187a1ef43728733034a05840ff40e58a5233ca025c327009502ce03b94e51eb9012e07e808504ee012c2ea801d08c22b74059862708222e945048a1f298e5514b3a850d296e186c00e82eb180e15540dc832d153a0bfc3d740b3889a012c18982f5063e0aa407294c7016606fa072c04b010a0bd415482771fcd033e7898dce810b03f4042801d0c4e0f22044c4bb083d021613e8253010a0222059c2f52ce90226189830a810b012c17a82a880af185c14c404b864e015c042833b01fa334c00e862715ba287c51b827714121434a5b844d0502033420884150096072c0f680cf298e)) (q (ReplayFast.packedGroup 6 0x2e4a045c01d06aa13941e3862b0c7617ac342832509fa022c0b880c512c60432106c5e504aa0854341867d0c7605541f58413041a0074086808b8d0a022a1f0c96309f908565c384e4841b19f4342801d06aa34ac41f8c5b07c2082c1018994828718ec062c5eb09ca3a5c062801d06aa17942d3858f0cfa1a143418143041a11ec27683e9042a0faeb6a8a70842b0f1c209967914290836062801d06aa050c2f285a70b1e17ac33e868309ca13f4118955d142a08341e38a70818b03142f584e5042a0c9427e4215803a0d542f285a70cfa1a0c4e48a7d0c6e3dda062c01d06aa17942d3858f0bd619f434184e5018a272c10a84f513920a9e242896d0a4108562d38683003a0d5433e85e51396163c2f584e508fe524c38587b1041a0da41e3906b14e1031600e83550bca169c2c780c50d9e03142f285eb0b4e1a0c00e83550b1e19f434284e507d654dc25683c708262f1c10d810d042a20fc26782a687d700741aa858f17b60fac27e847b172613221f5c13f09e229c41f58894818b00741aa85e50b4e13942f5867d0d0613d44e48a7d0c6e17ac27284ff06561a1430d801d178e1f8406295c905651c3663f88248e17272c4b6949281170c4c192831f038a1394a9b86f30cfa3304045438d863e0c4c192838c8de70d5c4dd973a838b13942d385d5003a572439395930c760acc0e28aa902f20c4c379434d86ae1ea4175834c8e1305c427646ed8a6e2fa214acba905291b7e58c8aac8dbb15d42c28d370dbd1b6e2f996748d5f19c436b4679949a1da468d45cf8b5a173c4d646159a3e16a4354898e8b7b531cb3a4483890658c2272c63b08da09ec342801d1571123e61584e488db18ec61d445b8d06169c00e835504be150c4e785f080db18ec35d4043a4c6010c03691148087010c96883d180fe08f613a807880db010c968823d25ee01b42e883e92a4e1c3211ed6d125e2010c968801d01c6015411e827717e108f638492fc8313015471f4043808608f40c492f105ea47dcace82f72601010e11e836725fa062497885bd12d220b43ed83d125f2460c07b80f51066200403f8079008616640718f9d03964ba447780b9039e025c5e691f68597171412ec5a92e1d08f607e9115006a014c07180770fde20b412e823d25e1097601a805301c601dc3f7882d12d108f68c19539082a4bfa0c4c18906ce4bf42de918325f20d9c7aa92fc83130d9c97e801d082a4bfc152947682eb12c424740dda4f2037401d918a81bb05d496980dd265a16f493c81892646073638783d081bb05d496987232232014c93c81892646037498d85a513d5037606e9537265104ae1aa8045047a060c22b40dd81ba1c8c88c40dda4f235dc9959201039a4c7c1d6817525a6014c93c80dd007e0624991823b231603bc04f81d1016e1fe43fd87d70fde04ac50d41cda4f20624991841323164cbc99580ef1315037693c80dd2b1e4c6a06ec0dd240207341b380652e91073693c81892646446407981cd263e462c12cc653100220ccb3e41cda4f2462c209932f2a72096441940dda4f2480401f8189264605d4969931d00ba563c98d80dd0b3e4cbc12e911901e601dc3f687d9039a1b7212ed27903124c8c03e84130846462c2b1931e81bb49e40c49323263a05d4969958f263601740d1911904f6037212cd18b16f64caa0d1c0f31c7d062693c845b263616944b4958f1066200444181a3265e10448c58729263e4cac31480ed031212940e09119264a4ca49008193808a064c65941a3a4f205d4969845b263625a441794591066220c400882b106e2104ac7804305964cb4236918b2656390c0c484a525ce4c949949201048a02c40d186232ac2199c2b4867903aa14d498a86af0172002c12e82ab0c2a284c38c82588d5f05d496980ed058e44648338e4b263919e64b488331002010c2d280bb2b7a0b1c0058b7883473f5c3b08539262a02ec0769119008a064c4e681a3196511b622d931b05964cb493c817525a625a441794590b4a4c7ca2f8833100220ac443883723161ca416a8f6f058e446421190672b5a4c7222dd279082a103c8c5932f263e4cac18cd5390b3e17f404f862910565584443963c859749e4385931b082a103c997918b263e19c40f74175a4f2116c99681750ce219e499786af264505d693c845b265a16641658319265e1054236817486330c6436d931f0bfa49e4555918a8db705d4207846da64603c48c54319a4f2116c996859905975b3c98d4175a4f2116c99685990596446418c932f0ce21b6c98d8969105a1f6c79b931d08da05d236dc2cb2232018c0238275011d11b6165827522310c6693c845b265a1664385931b082a4c8c8c5841311464c7a165cfd700e211b422d804b24f24cb4b6d931d2dc220b43ed882f28b22134165932f2942422a165cac505960aac18c863b16610b2e16782cb0cce1b6a236d27908b64cb4b6d931d2dc220bc42680711e2a1fac155846d0596090c1cf932f156230ecaaf957b053e474c98a445ba4f2462c01d851923161c8c88c80ed0fea116c3a8931c88b722b4400870b2636462c391911901da49e4b1484230dda4c8c2b1931f08264cbc33a845a8ddb1c2c98d918b0e4644640769279081e1bb23a8c0552cb51ca68c586ed24f11c8e1b395c926511c2eb6892788ddb194c98f46dd88264c7a36dc39f0265) (q (ReplayFast.packedGroup 6 0x48606484c70242183c42e879082430324263860f10ba535c064809b0c7a03e400482e10b5e131c31e8d5b1b0636546e481bb2ab20fea07cc0c92d7e00240ff40c984ce189c03f80790626222403f80790102021c3208643053e026c004860f07a2016420983cd01920ca41e6836701c609143ea8121098a38b45c986d11d92048c07c4121896a228207cd2a923664f0c9a78dbd278103260438367048a0edca5887e72a761e543c987970b96032417240eb80fe01e413a81fa8137026c0759491001203ac1ce809b0c4e07fa04dc0eb01a601fc09080f9082a016411e809a81f301fc03c80eb01a6091407c8661009e0a1ca5c80590c5e2624b88895307d903e603f80eb01a603e2090c0eb00fe034c321804f01f308f415f40eb81d6183c11f80f92d7e3efcad18a130b5e1064aab844d0242062c0aec3fb0a810486b5f80090d4a012c11c858681f3016420a80fd065218bc02c84150826091407e9711079a01fc09087930f3e13f439680f8824318bc02c823f0c1e10541e78245075601fc18f81210faa057410c423f8c860024ad1836b2ce504861b489b509f903ae30780eb02420a7c40b80d328320e74a04823300fe0f0ca718155173d048607582330c1e5924069839d046601fc1229419050e01e44c4823f024103ae075829f06de568a075c2330c1e3072067c2452cde5b9c45740098b5a00243078fbf04da01fc03c808101d6091402c84132d2a1054b4f95f11fa212541d58889019e1b4436584e8819f0d9c7a9848f019e0c72004c5ad0c1e091400486cd0b1d002632185ad0afe1dcc3b6800904d603ac17687ac84db099c07585ad1f7e5afc36682ed15da016c249842c84d7034c23b42678c2603f212fc60f048a169c31c80110cfa5afc158845b0b8e1cfc5318caa840b1a8439642018c1219920ddc12304010496069899682470ca403f807904ea0814043844d1112033c09184ff079a3ba42b9857528ce13ac3d2850d0e7a3ef2091c071019e01fc03c8087000e08141338081003a11341e2826b063e06843ea80f91fa211e425a81231cf20bf41a3841c81f30f1403f80790102222412f84bb01f215fc2c2946709d903e603f8079034209d44448f6d075604944c481bb01f21cf4147874b06d20aec2764125804e2e8c09282df2e0e19fc286426b91123db415082a5082609ac2324267803a1134444807f055e15ec0e58a250ea6502c1ab81610af2363ca08837715c9097e27484e70b9a0fa2102c44d0bb21082100c01d1405033e03f801d055e06bc5728227089a3db4067881310e6280c10083570552190c227967506be1f22100d2690401033e03f81af003a0abc5728227019e01c4ab6420190f237ca0d7c07f063e01e20c3cbc71042342c29b8d06828708c450a40fb806a00fc87940d98cbe110c2e285d10e5a111c06c80fb028610dc049827c8287111c32f872d0886171406c959f0d75036632f883f0406110c2e2872d088e03643738aaf06462abc4a38a41155e1ecc1d18c531c9e2abc18883210dbe1c5c39240d98cbe110c2e286e70cbe20fc06c844307c617142e8872d088e15f413e8325011a3ef4023805881f726a440340c5a3d6031410040dd8b2e050a062d1eb018a103c916924b082a493c8b38905030d03169229237018a081487e85ab01ba03ec39391f30bda014c2e291eb244a068c482841304be06ba062d167018a48dc133922d249a09b48f542678826493c92680c5246e19bc8f5821b8b3254e47c58aaa818b086c8f58415249e54e44158887249a16640624187813e54e40c385fd0c5214c4ab0425f884a48b212ac0fd04cd050e1ca959a81bb050c87e916701da00c412a924f0cce47ac4829539105620cc41781031002213416782ab11c2587c10380b90ada17dc8ff8097053a0a64198848905b2037212ad1670c76050c87e80ed1979086e207922c8287081492691eb0b32086c8b392231d5a20ac4438255082a050c9274255840a49348f58599246e1a3c45184132459086eb6891ea842b509c555420d83aa2eca102d1eb038a0806b689222838b0d9c13d86be835f104c397916682e3117c03e4143881e48b4062c5fd013e18a4ab083fd0a62492a045c01d01ca004627285eb0b4e19f43428683003a0d540088017003e009c31d863704aa2c0ca70808b2a6e3ba42098301018a04345e382950389031600f8017035e285471c955d040a16e427e40b583d60434057c21b178d022e2728011003e00741aa8685004e005c33e8b0329c2095431b863b0bd61a0c05a856b0aa206ec60c808b018a1e745f28a710832065405784fd0b7208040a181e9021a0d346e44143803a0d5427286830cfa17ac008801f002e009c3428b0304aa02d42b594e1018a1e745f282f514e1031600880b50c5617ac2f285a70cfa1a0c272801d06aa0adc53d825f09fa13d40ca85d2816b00741aa8685004e007c00b867d160618dc31d87a3016a583400e8685021a071479e86792b1d022e24a84d5032a13fa008c5eb0bca169c33e86850d06139400e83550c56095400884ff09ea05ac4e48143002a258ca05841917b62094153401184aa083431d85eb0bca022c31b862b0b4e19f4342868309ca00741aa8011029e031420c84fd2a0a272438540118d9e19f4341801114e213241cd83992d7e11ec1c58982818b00741aa814f07c2) (ReplayFast.packedGroup 6 0xc0e294830319010f6635e8c7d02aa21da1e4c0e11c9e2ac40618c87190a322464187cd0a8a2ecc6998fb111b6237448582d718ca0e44399835d2cfe1d9c37f86a285af30ecad582d681c30f24061cc871912320c63890c321362ecc0708c3b018601b2070cc711912271463286a708d6038463e43d189725682108c211171508de11395d881432f1c050823685830e5c16042418f3a09021e1c21d18250c06b9896530669031e0b081a50a96031c0fe41e183c2275216cc4b9043757c417b85dc825b011c16c40ef843648448ec83c32406016c909915701de43b403e89ef08460aa413c812d2a7247b44158841110e390c7b7830081df476402d92132a7220cc400805b24260f4490491d91206002c2cf80ef1c7d0f4690783c32406016c90991d90632103c903421ba2ae016c90983d1241219bc10d91d887a347641e1920300b6484c2079157240e0c6490742e58396163c14e874305c90f0eb6891d8860347d4509920684ab0d9c07e405b80b60f0c02d915704aa48441e8844d01fa02d421184130602481a05ac44d2d7202d21e8d157082a104c03e9209240e108c180c56323b10956906805b04aa104c90384152412455cb4f80c50b2a228c8ec4255a2ae43b4076830104aa0f0e20a920884ab113412a405b80b618ec02d920f19ea18dc67d85372e75016e907805b07864824b4283d1080207ac08d864307f50f4620c83c380b6480c907841108ce455c0f592070846027c02c8bc707860fe42958cf48787227441a896923b1016e1cb9203241e038c00491f5078610448ab81eb240e00f4b7787f910062104443888510a23e0c4ae82ad0a021a6406291ed0d52016c1fd43c3a41203f41b38059296648421dbc657042634aa131c26318290a36142828d1abd0eae38e8d1e87535a5c2bb8fb2874707442fa439d803a062a1cdc5d905510e5e1ce839700d90e6626c84f486c70d8c5e34395830605621c5c4d92e2d0b86170914e8713531ca044375941a11121b8c3691c210d8e1b1921322ca075492442e181da472a12bc1d1229d070e07680f32371047e1c483812b210266254804107521a7408382e11f0a302408f87550e9e21ec440821d0386040c47e9415248e5a4c0b095a50dca2194433886310b607f44798307013217e412b436b81e617821b1c36303a6073c8e54363a32e07449b34073901e200c098801300e602da1a8c35103a607448ca43519b8a4d921a6c3fb0add0d1e3008906867b0424413433b86764642135d11d229a1d748a541ed8b3607b20e4c1c904d601b219dd1c70eba4712199c25b094e126c9eb40b380aa02ca180c01d0c762b12170c59b0d8a540c7c242df85920d8a16cc065011d03ee07d91df0066441a161c58f0e72182c3c0400dad5600346124023803e008a15dc59d28bd0ade00c85ca82b715fc0ad42b18022338a091c39f02450abe02395ba854f1bd41a841b5836a38ca054c55f0e01019e03380a8853f18d4317429986ce5722004c01d00110a5627985d2851f27642734281848a328211fc65b160901be3ba89be8047008c0374239839610ea0adc57702b5084e2e28c5a83f72d1c03f8aa881c31134109406d80da007407080c92ce50386036801d2ce60e0c0368123003a59cc07083851b5903860918bf500da0074070853718590386036801d2ce6048c6d487b700fe2e145fa80e11b5630b439888db11ba0db4430890b1afe569411f909082cf0db46bf40c9803a0324154412380da00740b38da32ce630b4091909b171d059e036801d034259ca091c383003a4a6c064c0c905410386036801d064e2faa036cc75064e2cc435d863b02ce03841618239153e2cc403687cb162a426c50340e18d76038494d8bdc81c3059c5038b3100da1f2c84d8d4880db31d435d816716623cac0fd82c300da1a340918d49070a0382091cc7516623cac0b381fb0586048c5ee81ff089a281c133c35f0ec508e694d86ba83f72cc463a8f2b03fe113435d81fb15ea08e413383891629099e0b38a0718ea0d6cb018266847307ec57a8b3118ea3cac0ff844d0d76059c5038a9f04722c54136c68b130e08fe30d9574847318e41c280e1134d07ee5988c751e5607fc22686bb06da08e454f823f0c7207ec4d3423f82ce281c58a82810ec508e635d836d166231d47958355036258ac2f485e507b107ee31c837501c1059e57c8b3118ea059c79581fb03fe369c1aa86bb146623043c9806d0d1e179411f823901e61754a6683131aca1e64133c325067508fe6d38dad0a6e2eec2998bf52ad206cc6d08441080e1b1a11cc06d15f22cc463a81671e5607ec6d3822d299a1aec5198dad0f6a28f451c86670aba048c5fa95b313a635fa0ffc69300221a420fdcc750d76059c5988f2b03f636b431c87cb070a038434641fb9b4e048c35d8bf5147a2cc43338a3915f211347d895b31afe0db446f822d02ce53343da8c75064a0c4c19d858b1ac9062e34980290d19059e1938c7480db01b459841238d76365c5984121839608c421d40f981f2031424d91be81f31264253915e81d7126487a409ba9b2059c00b8c4c8013032404d8fbf01f201c4004807f01d601e413a84a10a1a1ba4509873f06660c3c3bf973303761ecc19e40eb81d60dc4ad1409b81f20ca430780c910ba026c263807f0242535c31e85af00121e441ab82f508c5))))) (q (q (q (ReplayFast.packedGroup 6 0x202446c41f191861d6c2af895703e224d425a83dd075223c21eec1f1126a1d6c2af89571186152ca9b853b12a20fe44aa41f19262253a02ec3dd00ba149c22c81f08a8715146ee4459807a166c1e0888111aa116444288352a723d3a02ec3dd03e2149c2a78551081e0174093854280bb153c2a8840f20ba157477c84b500ba415a2a1cf3920ba3be422c854311b115762a783dd03e2149c2ae90512eea22d4469845920b9157620785518a4e07c42a8854f1ffa0f7485584010aa7152c2a2818f08f238022a8d007126240422a7c3dd0a4e07c42a58f6f1132235422c8f4f0a963dbc81b889c8a83152c2a48ae887bb0f74285c00b093b5a9420f445b880237aa1eec3dd03e2152c7a795391056221c7b7845a87bb125429381f10b36152c3ad84a30932129c1ee805d200e103c77b905087bb128c3ad859b0a96402c2078ef720ad01760f885270eb6166c2a5805d07ba142c207849c8a17152c20796970aee3ecc77b902887bb002c7fb8541083d01763ad859b00ba3bb4796875b007614ec72d95390a160f7229dc5470a8a064c0e088f887bb152c2a4805507ba15a4275405d881e152c02e849d9dee3be202ec54b18e6017477b8f3880bb152c01d8ef720c601747bd903d1cca0fe62a996e083e3002c293854b0a8e127480e853b092a3d7c86084a71e2e103c63990692196027c0f883f88683027c2a585472d860d0229dc00b093a407420790690a9e16ac8658f5f1d5a14ec415454f813e002c24e901d0a4e152c2a383f9113222dc46a9775213e40fc78b8341218114ee4438118893b002c85885270b42002c29d9045093a427c2a090691fde15422a0c4d9086a063a24ec00b0a4e1274bba88b711022574860453b801614ec86585270a96151c2a4854521822574251887b11021f6446a853307ae14f473e804d03a20d9cb7d8f168a7700f4293800b1fde153a22dc40f20b90ffe2a694ae87ef104c08c893a814f222c44b841102323ff2005c5630016149c22d8e9f0232227441a895f1e59002e22d85270b420ffc2b7845b014e15742938e850016128c760400b9d8225142a585470a9215142b5887b11021f6444388b111aa0fe41fb97750a76002c2b48eb50e9a0f742a08ea48adf116c2b18527201616847a485511d7515ae7628e8a88b7029c2b1845b0aba149c7558ffd1df2417401e895d094621ec3ec856b205214cc2a78e6504de418a2b5c55f0946257443d88b12eea41443a6893b20ae15067d984d90afe211430140a78ac6116c2ae85270a8e151405385411ffa12a42b845418a4e157422d8563014e15042ca856b0b1615042ca80a70ad615e21a0c5470a8a5cba053c54b0a8e151474f8eab09525134760887b1102040c44388d5014e0fe41fb853d1d2a025c2fb81d305363a6c1988341248e3a622a0c56f0b2e161474f8eab1d8e169c342944d1d8221ec440888711aa029c2a08e950e9a3efa2c2c5970a8e15142c28ffd0ae3513482e85711101165e254858b894e40422c2c5790b4215422bcc5470a8a04647d790108ae30744726456f928a24ec4ab85a10ad712a42a8456388b6149c20a85af128a24ec4a785470a8a046444c88b711aa158c00084a72e5d158eb4b84b5092a5dd449a445b8aba149c208894508b6104c4ab445b88b625444a7895d110a20d4756894888b718342a385450ac6287c2728011129e116c4ae84a310f6220445888d52eea14f449a81d10a2e00042588d048ac71d344a7855f8a8e15144ae84a31aa9157629385d9082a2514209893b0aba255404f811928721cd22aec5af0a8e15141e684950232253c44c88b711aa5dd429e893503a212d400045518232224c816454f9eb21536a3483d48a8720d446b45418a8e151429d45279eca149c8688921082a408c2088ed120de16941ff45278a4e3d92299c54b0a925a9a297c2ab0245149e29396d12045149e7688921081e431418c906e80bb16ec2a5854900ba4fec28583dc8087027404f80428a130e0c34341a380aa068a0c4c59f031107fe79581fe8a0b00b424387b089f31b64366899689e700741b3804b029913463bc81cb09a1086e0d0821a89d7167c75944e9a1d643c487d90d5063243e2273d5610bb617f406281d1276d0e5e18995908667190c9ee4257a1f6095c87340eba286031407590f8843f2f1c110821f1585096e199825b018a126491c41bf872e06fa161c397058513561cb8bec89a30e5c2e740ab872e02aa22dc39708b5133e1cb85be85b70e5c16d4085872e0212025c3970095043e1cb810e847f0e5c11f44c7872e326a037c39700dd0a061cb828089270e5c5824491872e2d82123c397048d123e1cb861089130e5c4db447f872e15c223dc39719a911de1cb852e88cb0e5c5df4463872e29c214ac3970529113e1cb84d0888b0e5c5334441872e295a21dc3970a4d10ce1cb8432885b0e5c2844425872e182a20cc39709210ff61cb862487e70e5c2b543eb872e15421f1c3970a9d0f861cb854c87b30e5c2a143c9872e14121bfc39707e504761cb811c86070e5c49c4219872e086210bc397042d0b5e4de94b481c313e4815837f1c1e14dc70540c3990a030c0708ab106060b5c63243038792320c0708ab1045a393c0618c890f9a1bdc6438c831876236c3998ab1045a393c642854506fa0f641818dd10cd25a2c372831118b1) (ReplayFast.packedGroup 6 0x502c53e8495008656e41524043803a0d542e2893709ba086439c84d929c2007cae3962928ce015c333804300b65bcc8d692e110864bea02dc6ad23622aac9534043a7e2437c89a9105225a43c4898875b09ce1b0a020c5c50d021a2400e8355056a243c21a8e9d003e01a449b95c70046137410c848f104a1fcc2f4966f053a268201ec1c10269002e01a93fa8003151c2a28deb00020ee4005854b016e117c2a28cff0c761272005c05b00fe038c053805d016e00041dc854b0a8a118460b8cff173604c40218107083e10240058e09007a154c1c288a6807b152c2a28a61012a06dca6389891919002e2a58545014e305c098818f00ba0104000803d0772002c35c878d0a8e07e43c48549103e154c7008f852cde130c43d88851b2613bc45888031c0e081cb778d2108e6074478140438a96151405380b708c2305c098807f173633fc071805d0082000401e800b0d721e340fc87890822002432180431c1202e440f87f90aa6221c08c807280b7029c05b80010772002c2a4854501be119c200841f0b5a05a45e38d0d048e04c428e805b0d5211e43bc8d250c8a1bbc3e8842482d300041dc80b708ce100420f80df014e15141bb805b0262302a02dc05d00020ee40208fe100b6229c1a08fea8263017402081cf03aa3c3206fc54501be0eea083c05d020e010206fc0b701be100423341079e2e074486040df814e02dc00083b900161ae43c687890a8a107caab861b0b5a190c2338a1d020e037c71281311b35037eaab8355001615242a2816905922b8c5918ab50f0a037c1ef89970d521ac20b4c00b0d721e343c485451b0a371c098c765125e2184ad2827f0325041e2a28aa5184e0b245fe40a780ba02dc0058545014e118422f81070b5a10440f58169026206cc0f282350327549c571413180ba02dc053845f08c2151c2a28e1b164e0b246e088771a21041e05380010772151c2a2845b083d029e2a385450a9638140d9818f00ba00041dc800b0d721e3c0f981eb03ca0d5c11a8daf014e11e426184ef1d7e381a053c5450a96151c702805d020e02dc0f58411031e00040058e010262064c78684971e063c24243838b1de60e1c053810f1e21064e2a2854b1c02151c702805d03d6063c05b80010016129424f9095214e121c1c583872072043c05390ba826301740008f17094a4302083c5470a8a152c70281b300ba00041dc800b0d721e340f98fcd1c12107c0f581e50c360d5c11a87bb1b5d02de00096d11291029e0208001007a0ffa039c5470a8a417477c973720a1004e26e8218800315242a28de5014e004c7768041000202dc808400180260004005854b0a8e15140398deb1ba6294445481b3086a0f7c27d841e80e7004c7fb80a71c720104005854b0a8e15146f58dd314a222a40d98c7903ca080c03985ad0b52407480b8f2d1e8654e2039c40b0d4215f4153844b09da12bc27f85170859004e00080a70016152c2a385490a8a16c4009840f1bd6374c6f28a51115206cc20586a103ca0f7c1a540138082152c20a840f020e00c4009807303a243046a2905c8027103c20a854b1e1a3c5c77c8119113223540c980ef00e6004c2a185391dae167c77b4013801612542598f03002604c2083c40f0016151c0838e471e1a3be4b4a8fd1023201cc24a8f031132075445b80ef1d5204c61788ee0820f103c00581072d2a02dc738410780161254259807303a2425482e85252e09004e2a38ea9116a225c20781191df10006053804112ae0004009894f016f0744039c5451815004e0e08041000200e400581eb1f9e0bc41b78949129a08ec08381f107ee104c44e893b101e200c1d6809f0262004c05b807302f20134071927712a907c60208943083a54e4a6c88332e36252a053c00b014e57c44ab40a78082002c05395f103e2152c2a2841f086a374a0f8c00b2be23cb40f8800b0b5a57c417d86670d0a10cc31685d7202e163c2cc85b52d8a3ab217dc1f1001657c402c41f18a8a33d2053c00b014e57c47fb40a78016029c4ab82fb12a207c41ea42fb801612fcb4889550a6607c6446888b11aa225c1fb8943129e064c17d83388327151c2a281d50ec214fa053c19303e20f5c4488835077a029c80e43d78a9615242a0853307ae3dcc72d804d04f2011404743bd832654e479641f18326405c1ea888b112e04647fe87d911ea16ec208908b2039064eaf8800a80830104742805d85f2002a020c05d1d3e010424a8ec10016151c2a283bd1102235429e81d305ee3a6a02ec041092a002c2598eb52e0a22d444b805d1d562514ba984151d9901762078944808325140058ec11d760174763810f0e361d342688ecd00823a7c2078e8b1d5613fc2cf861d0cce54d2020c5470a8a1294020859d1aad017676081931d4a07c474f84a500b907c64a2800b0a965a547228415081e3e6c7668eab1116225cba941939d763b0400585430936129475a8e9f0d521364a6983d080bb1534820400b80ba3b0402e81931d0a002c766850b03e2149c25388d1081e3aaa0c9c05d03263ad40058ecd0a4e24c476041938a1601740058ecd03e2149c2a385451d160f74722840f1d823aac3ad97531d7622640c988d5038214fa1eec05d0a1607c425a8c731d8e002c766840f1d565d4c459889c83e3251402ec00b0a4e01744a1894f129207c400084a703a2)) (q (ReplayFast.packedGroup 6 0x66409d87b102820bcc71c814301fd04ee026801f004204ec15281e1026904ee56a810d0de62b3c561875b2c0646ec09d92b08333004434487d30f261e542f485e5003a5384ae3801f026a0a9408686f3159e19ec5614193831e17a42f5940b002a005c0c987950d12058ca708be48327063c2f4940b002a064c2f580110bca00741aa942f0d22538420786b117ca077cae882f71649064e2f587a50cae38c45f2418faa6e17a42f580110bca00741aa818e817754dc2f485eb0022179400e83550176063e256940b003202f45928193031e3cac07c418f8bd217ac00885e5003a0d54344841d09ea038420384850b1d03e611f84930832201426d851a817b17a4256940b003217ac2f2801d06aa279c30a96d30d52136c3e580bd058502eea9b827b0bd6004400e80bb01f212e48de916509362b2440a819881f3004407c816da2f645948e893f102fe46f20a0c6ed165214ac59740bbaa6e17a400885e5006202ec0b681b3028204240e88810828306cc33380c523d2168cb0f825123fa20cc4178801109a02e432982cf012e063c155840f028106660c981988367126424d80c4833300745908aa10a6e2c720c9c01d09fe31e40ef416daa6e5c5400b80110cce064c8f4876b049247f4419882f1002213432982cf02da48aa0c9c10903a2126c40840bbaa6e4adc91e81d116ea02ea0c7d2a502fe48aa0c4c0ed22e506060bf80ed11b220c447e91bd0eb624fc2b6861e82ff2364419880d105622c42ed8e150a6251220b4c0ed22ed058e0b184ad170d058e00885e90bd617940a893530c0a00741aa841d0806163c35b82e3003a0d545c38325078e13f44b1802c82a312e45c34141a6a6181420e8135942653f430c85130d6d04c651586ba823f010c2fb88e082332d6c67c8cbb2e3e33d2087d0e3225e442c8a583192291041e2f585e92b2503ee07d917522164a3495f929701da388a07dd6d1224a4e4455d818926d902de19282ed0022179400e83550e3616a435c85d5056203ec22686890d02043c02184fd09c202dc30b946b085e5d443318510816f007405484fd089a086437080b71b66107c22f801d07de0a040f5946b2852138c0508515038d03ee15880110bca0a642d48b87082e00741aa8667092a1b3c2c785f70806043467d80fb0e6e1604ac7937e81ff0a3c27e40998b42348a042c08505f2192a000c00101310396000885481bf0004b4540dd800207f206ac0010fd102f63ba876f043102de6738c9519d502b60088b24810b0e1c04240a7856202b2042c1eb010a590204ac0612c4102160aa8085005218f431b80bd010a02dc04a832701ca2e1ca0980a6817b05547c940b78406082c30340a7ad0a137a04ac64b02820544b208643012a02141c0811f04be0a2a04ad6410c86021401483812b223cccb7e4085870e08cc0e593fd03d217cca0c407381fa03fc06a81ba80d313841b440539516014c18f8aa880a71b940b087bf04522b0c039808500d2204c42d8923046e05fcb988307066a575402980330d3a129c2ca86c52d52246a034cac300e62b5446f8965089a01a43e5863718ad02160b095bf29320f2c1ab88df024e0212039c6e50452156c84d8ac9178e05540398acd0a5256fca4c835711be021642d8923060101ce84d8bc704521b942ad8ac9036602142908e5100e611a45658a872931021600086e502c20e4c3df82290e561d24560835b2c0621e4a078b2b1d7e11bc439886f102623b40bf866b033101ce84d8bc7036614847288469159616dcb2e875f130a231a034cad1086e114c2aa8a0480bb013c02e806900e62b3c4ed816315961be41888ac325b2099c5608ad50a1e0e5a039c05d062201740e083131f6a01a400e805d062631044ed81f5043a14d409783170ab2237440d81db06ae244c3d582690e2a00243c18913135e04bc0e086b905f21b3436c858f0526336454e8a9b0cc614d4338924880d301740348311009e06e40bd81fa80d30c54545405d80ba01cc034853513b6058455f801d198a1f0c10e812f0ab2237c409818100e2012c35c84ab03ea237440d81d9064e331c06e866280d304bc10e804f159e330c00e831f064e0cb40348d1880e701cc567807f16c901ce1928b550a6a2a2c00e8b671432237c491804f063e0c9c5ac81b916d2143419a8277047a1ae404240698a1a094c60d405d83f6310469a8c3480b746dc33891b880af013cacf84e518ad010634480410bfa015c02d928f0c36199c470869f224d016e30d804100ae17f42e286890cce50bca338937099a136402d928b0a06017447288ff0c42188c41c876105ee49ea02ed4e905f231ba02dc5fd0b3e2384310912311fe2424281897c80af171434086890c3600741aa86670b5654dc0b8942f29c224dcb1495c7002a007c26684d909ba0f44a05821914fa1dec24a95b900ae0174034805b013e17f439a87f91006210448480731cea3d8c15692e480e724f498440698cce01a48df917f13ba4612034c50311ca23fc4c0918123120ab45f0405d80ba436c6688c0f21c1017602d914721ea445c2cd875b00720e8a02dc5fd0a06214c472945480af13642fe83ad00ae443493392b524b247948bb81090179015e55588e121c9010e2d483eb0b1d010634086890c3650bc49b84dd0432538400f80152b8e1714020801d06aa107c2d5953707a2) (q (ReplayFast.packedGroup 6 0x4692052c03d02f200cc008802300ea48842f58f2b272e4a4c05293190176040427a849b2712136c07f40a5807a05e40198011004601d491085eb252617a42f2801d06aa1aac2c780bb014a397a01ec0330022008c03a92210bd64a4c27f84fd092a133401e84af2712042405e856508ea22ec41a967c817b008c01980110bd613fc01e84af271213f42668495252609ec894803527f620ac45882ed2d424c6201ec5eb0046004401984ff092a13f403a9221252609ec8948035272e00741aa8b25107213249fd972b09b220cc9b8880d03464dfc34480bd007a2cfa03ac011004600cc949827b225200d42f59397032a13fc27e82f9092a12c42668839273a4e249fd882b106222c447e96a12dbe4c64177933a8067008c13d85eb0022199c0198839018a065427f84fd092a12c426680eb01f244ac005882f28b20bd403a40f98cce12dc07c9127266e4e14005883311725a84177931681f31d6c35940eb8cce4a3c94a87f7251501d631180752732202c99b40c5802200741aa80330bd63cac01185e90bca108420f8689170e118c2c7848f14ee0c6c14a403385ee17ac011827b0bd2179400e83550cce0ac46288b87092a12f4019859f01d620bca2c86210bee0312075d3fb20a600d48774033a51e440c8ed927b251600cc3b081d30212188c83d8906818b1b3c2c740bd8022008c13b92dd02f24e7494985eb1e56049c2f485e5003a0d54231858f14ee0864247861726f2134c97a40bb892a12bc28381092711029617882b080eb1d6c3b0933c80834d449ab934d018a49f2011c02308be004405d4023814a54dc1dc827b0bd2179400e83550cce02f401186890d02103c02080f927e201d488690e503de44c203ac07522c648a416a91e480eb179433380eb02160eb42fe807511c2159c0b49177256a4a647dc809f021201543ee410b803a0d5433393b7023e4a8a075c59b00ea46b4951939f01da01543d040758bfa517c470890702d2226c8bb402380224d4c30280bd014a09ec2f485eb0bca00743338023221a44ec8728aab1e5617dc086873d01d6571c7de402384f602941598011083a4d4c30280bd2a6e17a42f585e5003a01d4a7083e513e6571cb148015003e008cb8a8135054a04345074075a7e20acc20e93530c0a00743338f2b01d646d491892ab2742167c470953900aa587c477882b10664c1445887f5100239e40588075040e05e409788eb2e564ef2075c41d021a1cf415294fd1cf21864075810b095a04e2085cbe50a420f1c0db81e081d73ef408640bd814a004407593d92a6e492405e8179258a24940a893ea81d702f40bc80a504f617a400884ad28160054a7082e12a6e09ec9f880a50022199c07540ff8bd217ac00e8355099e1f2cb6940eba752453c02a80750fe22134167852f05a102f605295370bd600440759249017a12b427f40eb814a17ac00884ff09724faa05ec0a50bd6004427f84fd092a13349ec869b021211d445d883511b24b12052c0eb01fe129c008801d06aa1ae459280bd014a042c0e1875b026e12b46f04139890a13d209bc0eb0022029405e810b0386199c3fb8667002202f407f803301d6129c05281810311042e07580ff094e02f40198011003a0d5405285e90bca199c344868101f206040c480a5017a03ac07f840f002217ac08584cd09fa05e4084869b094e00cc19e81370a06203448d893f01da46ba085c0ff021203ac34d80bd003a0d542f285e90d121a0407c840f0d62004425386b9164a11d445d880f07f600cca2e40f9895a042c07c40ff817a0294a9b85e90bca00741aa8139095a502c07f80190d121a0407c413981d602f4052953701fe103c2f285e9003a0d5435880110d722c94a9b80ed22ca457c3fe915a81ff03cc21c40eb817a02942f480eb2816005400c815104f617a42f580110bca00741aa8667174e0dac344868108be03e427f84f529c205ac27685f711c203b48e840eb817a029413d84b901fe03ac5d340ff881e0daa075c4ad0972125405e80a52a6e09ec008866701da050c0b640c5807e05fa05ec0bd014a54dc13d8011018a095c87d915321ce03c401c913d081e44cc7b588011066236488840c58cce09ec05e80c5014a54dc07f898101d6242481b90ea81ff444c0788319227e103c89a40eb8cce09ec05e80c503a2129c1a38980818b54dc86a90e90b362604484883520a6435a05ec0a52a6e09ec00886672e2a02f401780c501d6435487090d7093604242cf93fb0d661604326882b0ada14c473940eb81fe0744075910901e20c6489b840f225903fe27480f1081e43ca075c49b021204e4821910501e2103c88340c584ae451487d90e72222126c3008518814b029425c8192814b004413d9537014a03fc0b1818f002209eca9b80a501d603148a290fb0212204487340c581fe09ec0c780a52a6e03ac3ad80c5228e042440890e882c7095c3ad90e903a2031207fc011003a0d5407f413b82820bca07fcb25162902ee09d841c814b063ca9b85e90bd600442f2801d06aa199c05d8193092a12e459280ff03fe103c358814105e602943ad929b15a9029606280a522fa050e63391b0814b25043fc8801106654e495c92a70212029207fc6890176064c1e384b9031e54dc008841d01fe04ee202816281ff1a243e987970f261e54008801d06aa2c942f485eb0bca) (ReplayFast.packedGroup 6 0x219c19f40ad87260e3c1c88d628043029c00e83550cb21c7401087cf13560fcc26240218646029c3e78659003a0d5416085e3000a0c5c138861713560fcc38983b10042122438e84e528f20aa417a844d04b62b6a053c659003a1f3c0c540a596b60014347844d25362e541338b3c8133001461d407584ba00143f24055862e1f3c2f385e3058209c41208617004100f631d803c80874f2c3ae93cc807f08cc0f58153047100f6002868e8073001413e402588c200941b3801d00961e1caaf802506ce00e400e804b0f0e034c15c827f15da1134027828d14dd00e601c8367004a012a01cc01d0b822fcc4bf801d02ca1704a544025803a0eaa010cc6b0535004e1b78d368023017c2254005804a00140088021064a17ac00e827b05ea0c4c17c80a719f609ac19d80ed002500ce0298abe804b004415482f50043008401e83c70bd600940ff87cb1e560c942f485e5000a004400e8355006600e401f8e2f03060abc22b403f806601542cf8011000a17942f485eb004200940ff87cb007a00e401b83570846199c01f93c12482414c419882f115a213422e95bf05a100fe01980550b3e17a42f2801d06aa004400285eb1e56008401281ff0f9600f401c8605078e010c201858f080a4d4c21f86670276050471c88ef0c9e4584241803f06e6245416c91c680ab17a42f2801d06aa004400285eb1e56008401281ff0f9600f401980390c0a0f1c02184030b1e10149a9843f278a471492193e101e2074409d88ef1c72168c32793e709060dcc16c4039803a01f471793f100aa4f148e29243021a0a9420e94fd1cf200e49f0405580fa38bc00e83550cce167c9fd8833105e2004a2c86210bee163c02a841d0cce167c9fd882f109a0b3c155945911f620cc400801d00ea245404c894111de47ec0a089b12dcd02668e391870966208a03ad3c12616068c08893a480ab43dc87189412291010e00e8355107e0edc15b8a0c806700148f18025255200842f485e5002200744bb917500660434152841d257639e4a7e803983a2135c54f4033800a478c8ba8039004a25dc00892bf007a17ac0ff87cb26a6008479585e90bca00741aa8667084610fca9792a12576100c20280331282163c71c88030c9e2424241898106e60b64960403d804a0044210402584f617a42f2801d06aa17ac7958689000a008401e84650b1e17dc24a80110cce4fc404c80250fbe4a3201ec689004217ac79585e90bca0014008801d06aa199c0b8840f007a13143bd83f30b1e17dc18993f1021e00dc021835701da0e341528fcf08fe138409d80552575010e8e288e122e900f6002801105ee00de15485dc804317ac79583250bd217940028011003a0d5401b868900ea26e410c8021043602b2010c0750e9a1a2400e83550cce008402185f7007a0264359928d19fa478a04cd2bf2b1e4e4201ec03d24864e4425293e0807b1d343598a5e8043117c344801d12d600f4227802103060fa407d40758d1200741aa8667087601d404c8839076a0fcc2c785f714d618844848835014a25a48f184a9258102968d09539251902663338171081e4fc445e8055021d01d6333801d007a05c420793f1021e01548ba92bf25764b0407688cc80ab01548e29243276203b412c405591c217f49d98915275900f634488390cce009494692bf25764b0469d83a4806f00dc2f581ff0fa6001401e8e2f04f25844036403d8bd607fc3e987cb0022007401e8ac9253629d201ec5eb03fe1f4c3e58325003a17540548b0f162605f458a40378bd6007419281ff0fa602a43e58005006e00f403e8e2f16162c245878b13162a1b8c2ad403d8bca00dc1f28005002203ec1928364806f17ac0ff87d3002217a42f28005006e1cec71b84210c0a05cca058017081a107201bc01d06aa199c2c785f7006e0434152828900d900de9e292a9155646ca019c97702764aea012c01d06aa199cac791a127224e3401d8aab122a17dc021939280470114094837100ca273200fc017003e02ac046401395a62afc0298ace801b0aa40f58362800b09dc00680050046004417b831f055202da006c2f9000b00942f5801104f6008c006803d00ea3cac41c8005259a444494e84a3006e0f0443d88851162213c019800d094600442f2845f00260f9495284cd09b24adc34d850308e100ce33392af03fe03cc3e982cf055601b2002c6670022008c006803d00ea00942f58f2b1072001401b803310fe516415d8981254e4a7c009842080670f0404c849518de0e6494f40058bd6199c008827b0046003401e807510720012012c5eb0cce004413d8023001a00f403a8839004a0294002d113091a260447f89071162220c1e0944d000a43ac0ca803309fa442426696b0804b004413d8023001a00f441c85eb222200dc02a83bf004a21ec0bc87d909fa1334083948324b901d6006802304f600f488685eb00224b1441c866700ea4a64052c055006e0efc1a4802510f615a40bc87d92e125ab203ac00d004609ec01e910d006e17ac7958011258a1794333807508be004c1f292a309b231bc84e4075801a09ec886803700224b142f5866703fe4aac3e980f3115601b421195c6802717a42f2801d06aa1a2422f83e50e1a004a01ed6d1001900ce25884fe801b008c13d801100664a4c8948075244200f40bc80a510724e74532800d01da)))) (q (q (ReplayFast.packedGroup 6 0x1ecc0038357007e00cc5b2867b16b100fe661867b197100ce61d8a350d2a339c16680532e3e41b4424400799ea30ec1898037000e1c4412980332e3e32ea019cc3b04a600dc189801f16a9001e01b804f18760014028818b0f961e4c18f80a90626247c06d80d700be00fc003803280bf082c129827306a6017c5b28b5916aa2dac5af826717265a245e3405f80be018c6618c3919cd018eb8f8cb9196e0d6cb01405f987e346a003c037009e30ec002805103161f2c189803900e200fc0038cc92ca22daa003c051006e00fc61d803900e2080c027800503161f2c3c9831f0626001c02f965119720d7c1ad8bc70eae32da02fc7931b621d5c5ab400780a200dc01f8c3b007201c4189831f000e1e2c0298b59014a00a46e44053aca2580c65c403f98760c4c661803f16c900de61d831f00a230ec01b8327157900de0208051077630ec1928313015201740088053006e0d5c51a8ce908aa38ac502973d11be094c03889230cee09f201bc051006e0d0c129961108a500460088abe80bb57945b34051ac0a30ec027850d04a605ec18540418f821ef4674403f98760c7c02781cb000a062c3e597510e2226cc6738c3b1b9628d200fccf5064e3cac00e800503161f2c192831f00a6007c59a803794520d0a00fc31f064a0c9c795801d000a062c3e5803700a602a469b801f00e22e045af4037800a1a3c226971f16d602945ac401f864a0c9c795801d000a062c3c982db079238ba008ccb905923312006c04f04f609dc2de8437145e0afa003c007003e12fc0f580ef002201f402e82a9178e00341a88c5d0b3e414c417882d28b21f6c338859f1e1d007e00f80070976004403e805d24fe4d7c9b0936323224d743388972803f007c02e8036803f03bc008807d00ba001c24a84ad033a00fc93b82af00c20104347801e8083119c9f79677166e0144220403f800e06740088079010200fc02e8783095a03bc24a8047039606ec020840f055222bc0ae401fad0a0102008c011003e103c02e81c500bd0046023801f00c6103c0088461011a0484211805d000e020c04781cb05522f1c0e880ef2be212d43c188af09c5023e003805d003e103c22f806300221184023808d0846023c04183c5232e04840e5867105520cac68b8bc7086e14ac3c296111a2617445364083a6ce464c9a385fd1ede221c47f96bc80c70174028405fa6d646549a4936506324a0a028c2a9009d007e00383c500a2018c023805f000e007c25d81eb00ba5a7c3c184ad0802100c2028495039613342788709055e0f7c4c482a90b1e041434b84e326ce4a048c9935b1ef254e2028c01f06520142031c05d0835007e02e801f13de04b4599401f80be001c0e580630106024c00f801d0cae0abc095409380ba0aa2041c0830155007e031801f00ba3da467b406380ba0aa401d800d0cea07143478cf680bf011c02e8829011e0aa4027830f022d017602e805f082610542d78007008e20a422386310396036406482a113ae023432e8f871d920b941ba405d80be18ec039805d000e017c24a8415082612ec2568a3f01925ae402fc415000e017c25d8063012601cc01d409380c6001c02f84bb082a007405a803a80c7017cb4f85af00c6195c2504063800e104c20a830f08860abc27880d91f0d017e20984150b5e001c0e5805f012a018caf884a10125025602f841500e64d3a049c829061e20fc4b0962080e706ecb424063839600ec08d83cf111201cc0dd808104060b74102405f8bba017400e8413082a0bfc695810c80bb10549a7403b83d602ba003c05d000e00ec0238ee92d2201fc00e80ef039601e47b48081055234245b3812f05ae2f1a02ec00701c6011c77481cb089a1b6c1548bc700ba33c2003c0471dd2001c04682a9009e024c09840078076011ca0585771dd25a540cb819d064a023c1f1805f05fa001c26a81bd03621e0c070935c8077011c77496910076018c0c8839480c7007403f83af02b20aa408a8113064e001c18f847b1ed21bc468e403b8076051c03c403b80ca051c0238ee92d220234031803b232d018e04a8047011a017c7748063042e08d494d804f0261018e02393fd028e019404680630bf60abc5c381b1008e3ba494d8f2525ae4bb499f9191013a17fc0cd40658396268cb3a403b808e502c2c88ee900ca4a149a0936b007616ec00680f301f24d2c20781cd26a903e60e0862881e70644480401180ca004202ac2c71a8d007e2d5804906ce5a444f7807d003e0d54002975700a903c638d80750b8a170c5f240ed8e3e12e469240ab815604fa075c007065201c402c847c815b169c05640a7962637e41648daa80ab029c02a40d38afa15d405640c5a9760f6205ec30d2a6a13fc10d40ad8be200142f640a7888620fc109816f141901562d58d0f2ad617b2011d1bb00764f44127882d0fb64f4c338859f0429007e639953706aa16ac03e801f08065d5c011843d025500be393802080031964272800500420aac03c819113de28ac190809900aa029c4cd802f054a0a14174831507060bdc40a95b5015a155c41c827f017a031495f917523c64b040009270818b563c24a81f6817b4db49468ecb25b502ee2658c7c814f001400e814880ab026427282a88043029c01080050cb200741aa80548043029c32c82c109ca0a9430b82a905ea008205bc1a501ba) (q (ReplayFast.packedGroup 6 0xb622880428053004c20d401f8b56564a004c009003e0e9a004c63300a6091400483a701ee03d408e8989050e06bc0364009874e091407b80091346181a004c03900120ccc02f4009874e00ec016840f010e091404088af001200a201dc039048a002401683a7010e00f4319840f010222bc0448a1700be0ccc064836d007500f65c383a6805b0d9c07b80f5074e021c0408039005900ee13f844d069900b62308009048a107c01680b11cf21d0428b8745019e16cc092402d88c2107c0588e79005a04743d8403985ee00de064805e8053038c1fd8336804f03142f74017804e0be417b80170bb9009e17b80130551005e2ea871b002e00dc002807d0596009c04180750b86171c5f284bd005200e401d8df31ba62c3c16380471a8500ee35c803b158a2c1cb08806d10ee2a7c111803d0e063254493844d11c623142138b0c807b1b943718aeb16fa2c2a01dc6b9045a00ec6ea8cf7008e01b443b8c0d007a1b943718d7316fa379a01ec703192a249c22688e3118a109c6f6403b8d721c1c63b40399bae37e4589804700a900a60138037000a005c041807d0846119c2104027806e00140148027006e01f421040278b521c6c62884af004e0e1401b80050596005c41d803b1f1a0064b8a83d2804f1aa438d84af0b52314401b80050596005c01c807501a620ec23b85c700761ad47c68a0b004e0a6c18f83f08077119c20088e72ac500e625785a90e36314401b807d00723e3400c9715084100e601b807d000a005c38d841d08421004af884772d0a00ea01bc01305ee106a019c013084100a638d84b90179005e17b8013055200cc12a4015800a005403780aa802b1a149ee80328027005c01b8041003a0c7c014808b0b5e015c00a940b007218ac01e801304ea577435d4057808218ec0208037003a0c940459277002e021402080370116104c01c8005003a00a44b78327064a0f1c58f956909fe0dbc717809b03be015a01cc041006e00e4129808b0b5e00740148313063e0c9c19280172816104c01e815500c62a04b81810c802f010431d8016808f0994b084017808218dc020801d005200dc020808b082616bc0208037000a3c1c00e8327064a005c13a83cd008e029404682af00c21954051807109c604349e04017808218ac01b8313064a16bc00e832708260014783896f0072094c02c87a700ce019417c82f505d640fc00b86b704ca0fb2032c31f064a0c4c086806380760d5c0bb405984a600744c68d2b021a0462020c0630082597c02c8325006d016603480592be216b40318355006e01943218b6f08260c9c7e782f72da62ce406686b101c24aec8e084c1275901960348059096612e424a95f1006e01f4032806306aa0bdc3678413063a5a1406c89d680b30104031805880d3018c02081332cbd0196014806380c601fc01b841500ca03ac025406580c6184c03f80650ef202d2032c0370b5a018c20a861300ca18cc004858928f6180c322832706260bdc17694291cbe1f5405084950922365437d806907f501960318009006e08cc0428613082211842c4947b00ca012c6a585ad048e0804322844505ee1b72032c081010e17cc07a8065142e0dfc2e440bfa3be45749198af323f102d669382f90bb9018e0048037003e03f202cc0592cbd010618f8037816a00a4031804108da321405a8ab1059231c41638c4f006e0a7c02c864305662a8c43b8d32808311b405a8041218502d600e807f187601e40d340af89722dba02bd3df257635848e040418c6600a4020863b00ad010602085d9017d010602085af017e21dc1be8d372d2d010605f86130c660c7c7278041269e46cc10693c0814b011c104407d8e3a16a400282f705f202bc1d58e91014a134403e8413082a245c22180ed01925a1451340af80b21c7405240ad8dca5cc438282d30d723e9a02ec30300b9026604c863b05520262055c0990c720aa2052c0d309a2287a051c2af166d02560e58dda80fb17140564035a5524d3c89c93c1278e03449dd80351c5101761f08dbe807f051c11881e3033d00ce04c8727029a11342ea807d0d7254d418f805d007e198c019965e80fb1c9c0a684f32cc1017603e805c80af1f4c02b4093802a098a047c4ad0751020e25c80f080fb01440dc40718b1a056a031cc3b00f218ec03f90c6809f01fc025832e808b18e4596404186ee30ea017c5a30b3e4f4a00fc2750c6654ac03640178c1e0d3c14b400d801a012417a839a802300bc051400d82ae00340ca805f017e30ec00d8017002a049c1898dbf064e2f1c00f85d5000a2af402e801100825754a1883c2803f30ec19380150036005c6df82f5001a065402f80bf009e0114093827d04a6018c0c5801f0f9618fa031cc3b064e0c4c02f80bf00c62af200fc21f178e30ec1938313009e062c3e58a851506372c00f86eb21363322006c05f009e30ec022801b002e0054b02800d00e20c4c0a58dbf03161f2c36481870a5901c60228c3b001a09f4129960500be02fc21b8abd04c2018e00880bf0036005c00a8127029636fc02e821f18350036b02805f017e30ec00d8017002a1754002947f157a010417a8313001a052c0088bc700ba058437294331b99017e05f805380a201b201fcd1d157a33ac028815e80670074028832c800f33e461d8037000a199c02882ab009e0c7c189818b0152) (ReplayFast.packedGroup 6 0xb246b9802506f20d640d2820f219a21d440e81d701ce03740d081611bf6002c29c814f1bbd00960938085028e05546fd800b030a377a011c35502460e7c861965f001a006c0538aeb15ea008c54f8085028e2c54005835b1469008e1aa8123073e430cb2f800d00362bd405386e5179e08841ac90cd10e621bc409802303c204f40a2800b1bbe05846e640238c8e1e5c33080df162a0e144e88aef0129006e142836d036a024c1484019873e0c94861400f873e597c1b6839f024600acb2f40079afe0b246c64005863e01b432c800506260dec0098325064e0e743478ec301521ecc22680070546365c22f8031050600645fa8da7001e36b200cc3a110ea19ec5878dd31ae2362c0638c0a801f09b46bf400b970a2e5c1648a908013000c07e801306ce000c01680e3001246e495793cf246a233c0e893ca80130d9c001802d01c61074004800b236a4aac579953903ce4c14415882f001e025c30c8103109a516412196bd055615b428996e713f64c82005c003005a0d9c0058673000645c407191df1282200c48487fb0fb60d9c00485931e1d002e001802d00660d9c004841d05ce01fc071824f105e213400580bf048a186405880791eda222433882431312245415580230a26293a005c003005a00cc1b3800905ce093c419880101c62504338891523765a7c8d940098006038c8db92ad2792262c91940038006002417b80c88013002400583850005002e00480130f05000e0018c3a801300dc00c805f06ee36b400d800b00be0ddc004844d04da2fd200dc05f06ee059a00cc3570012113433d40099906000e02f80030012012c17b84488017002c004801905ee00ea00cc0090b79002e00485088007000c0058aa30af615dc20a840f01120124004807f298e334c00c8cb329f608cc02e40198012334c001807f082a103c005808909ee3ea4551857308c229a410883e928322402005c00b0006002403f80af0075002e064848100120e24a63827f0006002c2078415089a00740718019070a009c642801b06da009428f84ad06121aba012cc9718d232644c38bb68037009c001801d049900661c285010006002c2078415003a038c00d8027190a19c436b8025029a00641a283fc804f000c004807f015e012a00dc50100120e2400180e10972012c280910f085214ac5de40198b56053439080268007002400e8003003600bc01285ab002e012c0b281ab0032334c2634019805e005c004804b0356000cb5a801918e60094249825b18f900be01c8035005e105417b8327083500be004802e806b00e401a804906260bdc0f580cd176500e601a804900721054328950f0012012c001803d1f9e002c20784150012007407194c70a460384a2886d6807b002401dc04b187500e60048415037d00d60018415001256840258035037e0bd40648c3a806b000ca0580092b42012c005840f082a118407186512a1e00d43778ab72ad20c2415e40358012118420780032b42502c01c86510aee002c20a80e307ce122c608818d006a0af424c81a88073000c00495a1009631f200dc01b0af6502a018cb99167a2e141338b94800700c437e84950016103c004844d01c600ec00b800300724eb42b092ba807300e401a40038baa438c8d591752382471c00185fd0eb613aa01dc0e300121054207800b00621bf424a86d5031a00d415e875b0d82247441a803921c65b848ba40398eb61b0448e88352a7207b49504035a7664b042b091c68063002c2078415003a038c018814d28a20632018c009062600be319804f2be20bdc06485dc801718cc01a800b0dfa0024226801d005e030c5538c3b298e02148e983f500d900be00e800b0dfa05342078415001201fc9f280af005e06fa005c40f082a118400e80e3006a00e43198c85007a010400592c922f64a943cd8031013e02cc05c929d0ff258a441b925d1f3e0b14638400b807a00d43198039082a0024071967b00761d640598c3b0016032441983570fea011c63882270085011e01e8415007200ec3ac800b10661fd4071807a80870074642866d08c211340718c7124d221d44368c7b00ee032c218403b808200e4207841501c64fb48e7803b2771010601a801d0c6616ac5f881c8807b00e420784150012038c8a990e7222244cc01dc5a3113d00e603f80af2be2105401c4035882a01fc01a95f1015e00e68e293e100720744921403980fe02bc20a801727ca471407188cf257d00d6004804a805f022427f402d85ea00cc02495f1005e12ec7748035005a00cc17a8035005e12ecaf880491dd2107401c803b27a64f2c957895f03aa20c41d9886b013a0d8498383310552536201dc02f0976012477480352a6e072c01d92ad0d1e0aa4a3b403b809212ec7748039083a54e4418886b11fa20ac3ec86b32ac215a455185770b2254dcaf8803d0ce200ea01ec4bb0092023c0ba94fb099a145cb068505009a00f41ed93a0807b075416f88ee807354dc8b891b900b61aca01ac02f09760124774953724fa00d49aa8f690d6500d601784bb2be20124774935526ae1d6c9a8402fabe2004c01c8495096a4d3c01680350f061a3c01793d108564f4a017c02d005e1d6495493bb10fa092a017d2ad007600bc4fa403ba7a24f24b6f93be806b57c401c84b504de00d201cd34f2be231cc00993c725524f143ae8db90d65))) (q (ReplayFast.packedGroup 4 0x7c00d86e6804701b400380051876004c15180210017002c05d40018026001c036800518761b4c00082a90dce0d5c00dc44d154d006600380051905003e00380050cce270c5d9858318c9003600380051911002e003800518e2321c6448c8308d63192003c007001e597c009800b25362fd2005c007001e00646b290c3064a002c009806d2cbe0a8c6bf801b014e0dec57c800d004620546d64023844a01b401180e92e7a369a011c35d0e6606940b087bd016e039413f86492a4e367a00dc00f0359006600783132185003e18883230642003418f8c870f7a316461d8ab1058e313cad58c6507222d2c11281611906393cb2185df18ee03a409388df11b6216c49180d5015a06945d9400d800e36a418f8c84800f0e7c006800f000e0b2400c90c3064a0c4c193800b1ae628d4053401986b60d646fd8085181900361cf965f024600346548af4801b003458a8733073e008c1bc81a506b200640058b110f8a006c8618123071e0c4c193926915d6029c43a886f02c21b9443080dd2aa2037a006c39f00460de40d283590032002c00d8b112cbe430c091838f070a0c4c193926915d6003443a8161060a037416980c109f20bf2011c39f2cbe004c94d401b845e2c3a006cbcf073e029c00681272cbe430c091838f06aa006c01180070456) (q (ReplayFast.packedGroup 3 0x58440048003003a01cc07e40058c6600060098007000a30ec048800f002e00340008007000a30ec036801101320bd432c806b065e0ba43a385ab070a32a4005400f803e001c0028c3b00da1964022801a801b007c003800500da00540068c3b195200644e3800e803f001c0028c3b0706007a008c0130021007e0038005005100060098007000a30ec1548007000a30ec0368001002a0e0c00f40158cb230ecad780150089007e003800515b1006e003800518761b9c22685868003001c0368659000a30ec00d8099008a001c000801b000a00fc56c401b86ae01b40038021000219640028c3b070a077417b82f50046) (ReplayFast.packedGroup 0 0x1000601fc002806d00a2001c11e80fc800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36215 : (runProg 6 (evenMask 217) (s36215,get4 s36215 0) p36215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h24 h36 h44 h70 h82 h88 h90 h92 h100 h102 h110 h112
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z6542,(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R Z4304 u22 22),Z7106,(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),Z5147,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2712 49),(R Z5819 u112 112),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z173,Z3637,Z6642,Z173⟩,⟨(R Z1046 u22 22),(R Z4720 u112 112),(R (R Z7244 u82 82) u110 110),(R Z1046 u22 22)⟩,⟨Z2116,(R (R (R Z5272 u20 20) u36 36) u100 100),Z2116,Z2116⟩,⟨Z2891,Z6028,Z2891,Z2891⟩⟩,⟨⟨(R Z404 u88 88),Z3811,(R Z6751 u82 82),(R Z404 u88 88)⟩,⟨Z1355,(R Z4855 u112 112),Z7467,Z1355⟩,⟨Z2295,(R Z5394 u22 22),Z2295,Z2295⟩,⟨Z3082,Z6144,Z3082,Z3082⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4072,(R Z6931 u70 70),(R (R Z589 u28 28) u44 44)⟩,⟨Z1542,(R (R Z4992 u36 36) u100 100),Z7753,Z1542⟩,⟨(R u113 Z2532 113),Z5655,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3227 u110 110),Z6268,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3460,Z6566,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4425,Z7135,(R u15 Z761 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z5183 u112 112),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R (R Z2776 u22 22) u38 38),Z5868,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,Z6668,(R u1 Z206 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z4761,(R (R Z7267 u44 44) u82 82),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2146,(R Z5310 u20 20),Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R Z6064 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,Z6841,(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4888,(R Z7614 u110 110),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2344 u110 110),(R Z5417 u22 22),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3114,(R Z6174 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z618,Z4164,(R (R Z6996 u44 44) u70 70),Z618⟩,⟨(R Z1629 u28 28),Z5049,(R Z7778 u110 110),(R Z1629 u28 28)⟩,⟨(R u49 Z2549 49),(R (R Z5710 u36 36) u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3255 127),Z6323,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z6592,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4538 u112 112),(R (R Z7163 u44 44) u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,(R (R (R Z5204 u20 20) u22 22) u112 112),Z2022,Z2022⟩,⟨(R u102 Z2798 102),Z5943,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z300,Z3718,(R Z6695 u110 110),Z300⟩,⟨Z1181,(R Z4787 u22 22),(R (R Z7286 u44 44) u82 82),Z1181⟩,⟨(R Z2183 u110 110),(R Z5346 u22 22),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2988 u26 26),(R (R Z6087 u70 70) u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z3885,(R Z6869 u44 44),(R u90 Z491 90)⟩,⟨Z1478,(R Z4917 u112 112),Z7703,Z1478⟩,⟨(R Z2374 u38 38),(R (R Z5466 u36 36) u100 100),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3162 127),(R Z6208 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4211 u20 20),(R (R (R Z7027 u44 44) u70 70) u110 110),Z671⟩,⟨(R Z1736 u36 36),(R Z5075 u22 22),(R (R Z7823 u44 44) u110 110),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),(R Z5743 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),Z6422,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z6618,(R u65 Z116 65)⟩,⟨Z948,(R Z4634 u112 112),(R Z7192 u82 82),Z948⟩,⟨(R u102 Z2060 102),(R Z5246 u20 20),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2850 127),Z5996,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3761,(R Z6725 u70 70),Z349⟩,⟨(R u90 Z1268 90),Z4807,(R Z7373 u110 110),(R u90 Z1268 90)⟩,⟨Z2229,(R Z5366 u22 22),Z2229,Z2229⟩,⟨Z3018,Z6119,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4010 u36 36) u100 100),(R (R Z6896 u44 44) u70 70),(R u15 Z518 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4946 u22 22),(R Z7725 u44 44),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2509 49),Z5508,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3197,(R Z6228 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4264 u22 22),(R Z7047 u82 82),Z709⟩,⟨Z1809,(R Z5098 u112 112),(R (R Z7844 u44 44) u110 110),Z1809⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5773 u36 36) u100 100),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3323,Z6503,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,Z6548,(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z4312 u22 22),Z7121,(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),(R (R Z5152 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2727 113),(R Z5834 u112 112),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z184,Z3644,Z6647,Z184⟩,⟨Z1053,(R Z4734 u20 20),(R Z7249 u82 82),Z1053⟩,⟨Z2125,(R (R (R Z5276 u20 20) u36 36) u100 100),Z2125,Z2125⟩,⟨Z2902,(R (R Z6034 u70 70) u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),Z3817,(R Z6758 u82 82),(R u1 Z415 1)⟩,⟨(R u92 Z1369 92),(R (R Z4861 u36 36) u100 100),Z7478,(R u92 Z1369 92)⟩,⟨Z2303,(R Z5400 u22 22),Z2303,Z2303⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6151 u44 44),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4084 u36 36) u100 100),(R Z6945 u70 70),(R u92 Z599 92)⟩,⟨Z1546,(R Z5008 u112 112),Z7757,Z1546⟩,⟨(R u113 Z2536 113),Z5662,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3235 63),(R Z6276 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,Z6571,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4440,(R Z7148 u110 110),(R u15 Z765 15)⟩,⟨Z1989,(R Z5188 u112 112),Z1989,Z1989⟩,⟨Z2781,Z5872,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R (R Z6676 u44 44) u110 110),(R u65 Z232 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z4768 u20 20) u22 22),(R (R Z7273 u44 44) u82 82),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2156,(R Z5316 u22 22),Z2156,Z2156⟩,⟨(R u113 Z2946 113),(R Z6070 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,Z3864,Z6846,Z460⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4897,(R Z7626 u44 44),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2351,Z5440,Z2351,Z2351⟩,⟨Z3118,(R Z6190 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R (R Z7005 u70 70) u110 110),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5056,(R Z7792 u110 110),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z5714 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),Z6338,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,Z6600,(R u65 Z70 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4564 u36 36) u100 100),(R Z7168 u110 110),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2028,(R Z5209 u20 20),Z2028,Z2028⟩,⟨(R u63 Z2814 63),Z5960,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3733,Z6702,(R u15 Z315 15)⟩,⟨(R u24 Z1202 24),(R Z4792 u22 22),(R Z7290 u82 82),(R u24 Z1202 24)⟩,⟨(R Z2187 u110 110),(R Z5351 u22 22),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u90 Z2995 90),(R Z6092 u70 70),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z498,Z3976,(R (R Z6874 u44 44) u110 110),Z498⟩,⟨Z1491,(R Z4922 u20 20),Z7709,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5472 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),(R (R Z6215 u44 44) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z680,(R (R (R Z4216 u20 20) u36 36) u100 100),(R (R Z7031 u70 70) u110 110),Z680⟩,⟨(R u102 Z1757 102),(R Z5080 u22 22),(R Z7827 u110 110),(R u102 Z1757 102)⟩,⟨(R u113 Z2632 113),Z5750,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R Z6430 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z6623,(R u65 Z127 65)⟩,⟨Z961,(R Z4660 u112 112),(R Z7200 u82 82),Z961⟩,⟨Z2083,(R Z5253 u20 20),Z2083,Z2083⟩,⟨Z2860,Z6002,Z2860,Z2860⟩⟩,⟨⟨(R u24 Z359 24),Z3765,(R Z6730 u70 70),(R u24 Z359 24)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4827,Z7436,(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2238,(R Z5370 u22 22),Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z6128,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4034 u112 112),(R (R Z6906 u70 70) u82 82),(R u15 Z531 15)⟩,⟨Z1529,(R Z4950 u22 22),(R Z7729 u110 110),Z1529⟩,⟨(R u49 Z2514 49),(R Z5604 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,Z6234,Z3201,Z3201⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4272 u22 22),(R Z7051 u82 82),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1814 u100 100),Z5116,(R Z7849 u110 110),(R Z1814 u100 100)⟩,⟨Z2686,(R (R Z5778 u36 36) u100 100),Z2686,Z2686⟩,⟨Z3327,(R Z6516 u44 44),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R Z6555 u110 110),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R (R Z4330 u36 36) u100 100),Z7125,(R u79 Z751 79)⟩,⟨(R u102 Z1953 102),(R (R Z5156 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2738 113),(R Z5849 u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3651,(R Z6654 u44 44),(R Z191 u100 100)⟩,⟨Z1063,(R (R Z4741 u36 36) u100 100),(R Z7254 u82 82),Z1063⟩,⟨Z2134,(R Z5293 u20 20),Z2134,Z2134⟩,⟨(R Z2909 u88 88),(R Z6040 u70 70),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R Z6762 u82 82),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z4865 u36 36) u100 100),Z7581,(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2315,(R (R Z5408 u22 22) u112 112),Z2315,Z2315⟩,⟨Z3105,Z6159,Z3105,Z3105⟩⟩,⟨⟨(R u92 Z605 92),Z4120,(R (R Z6987 u44 44) u70 70),(R u92 Z605 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5015 u36 36) u100 100),(R Z7761 u44 44),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R (R Z5671 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u63 Z3247 63),Z6288,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z6576,(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R Z4476 u36 36) u100 100),(R Z7154 u110 110),(R u79 Z785 79)⟩,⟨Z2002,Z5192,Z2002,Z2002⟩,⟨(R u102 Z2789 102),Z5914,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R Z6683 u44 44),(R u65 Z239 65)⟩,⟨(R u24 Z1136 24),(R (R (R Z4774 u20 20) u36 36) u100 100),(R Z7277 u82 82),(R u24 Z1136 24)⟩,⟨Z2166,(R (R Z5323 u22 22) u112 112),Z2166,Z2166⟩,⟨(R u113 Z2955 113),(R Z6076 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3874,(R Z6859 u110 110),(R Z480 u26 26)⟩,⟨Z1447,Z4901,Z7690,Z1447⟩,⟨Z2358,Z5452,Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R Z6198 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4191 u20 20) u22 22),(R Z7015 u70 70),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5062 u20 20),(R Z7810 u44 44),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z5729,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),Z6344,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,Z6607,(R u1 Z90 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z7173 u82 82),(R (R Z889 u22 22) u26 26)⟩,⟨Z2039,(R Z5215 u20 20),Z2039,Z2039⟩,⟨(R u63 Z2826 63),Z5968,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,Z6711,(R u79 Z331 79)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R Z4796 u22 22),Z7299,(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2204,(R Z5356 u22 22),Z2204,Z2204⟩,⟨(R u90 Z3004 90),(R Z6099 u70 70),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3986 u22 22),(R Z6880 u110 110),(R u90 Z502 90)⟩,⟨Z1496,(R Z4936 u20 20),(R Z7714 u110 110),Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5491,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3183,(R (R Z6220 u82 82) u110 110),Z3183,Z3183⟩⟩,⟨⟨Z689,(R (R Z4240 u20 20) u112 112),(R Z7036 u70 70),Z689⟩,⟨Z1782,(R (R Z5084 u22 22) u112 112),Z7831,Z1782⟩,⟨(R u113 Z2636 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),Z6440,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z6628,Z141⟩,⟨Z967,Z4688,(R (R Z7222 u44 44) u82 82),Z967⟩,⟨Z2104,(R (R (R Z5258 u20 20) u36 36) u100 100),Z2104,Z2104⟩,⟨(R u24 Z2872 24),(R Z6015 u110 110),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z369 24),Z3773,Z6740,(R u24 Z369 24)⟩,⟨(R u90 Z1321 90),Z4837,Z7445,(R u90 Z1321 90)⟩,⟨Z2272,(R (R (R Z5375 u22 22) u36 36) u100 100),Z2272,Z2272⟩,⟨(R u127 Z3056 127),Z6134,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4052,(R (R Z6910 u70 70) u82 82),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),(R (R Z4956 u36 36) u100 100),Z7739,(R u90 Z1533 90)⟩,⟨(R u49 Z2524 49),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3212,Z6254,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z728 15),(R Z4288 u22 22),Z7062,(R u15 Z728 15)⟩,⟨Z1885,Z5131,Z1885,Z1885⟩,⟨(R Z2697 u100 100),(R (R Z5782 u36 36) u100 100),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3353,Z6524,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,Z6560,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4348,Z7131,(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5173,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u113 Z2745 113),(R Z5859 u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3666,Z6663,(R u1 Z195 1)⟩,⟨Z1072,(R Z4752 u22 22),(R (R Z7261 u82 82) u110 110),Z1072⟩,⟨Z2142,(R Z5306 u20 20),Z2142,Z2142⟩,⟨(R u49 Z2917 49),(R Z6051 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z6817,(R u65 Z441 65)⟩,⟨(R u92 Z1425 92),Z4880,Z7595,(R u92 Z1425 92)⟩,⟨Z2339,(R (R Z5413 u22 22) u112 112),Z2339,Z2339⟩,⟨(R u92 Z3110 92),Z6164,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z609,Z4140,(R Z6992 u70 70),Z609⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5020 u36 36) u100 100),(R Z7765 u110 110),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z5699,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3251 127),Z6312,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z6587 u110 110),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R (R Z4513 u36 36) u100 100),(R Z7158 u44 44),(R u79 Z792 79)⟩,⟨Z2009,(R (R Z5197 u20 20) u22 22),Z2009,Z2009⟩,⟨Z2794,Z5930,Z2794,Z2794⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3704,(R Z6690 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z4782 u20 20),(R Z7282 u82 82),(R Z1176 u88 88)⟩,⟨Z2176,(R Z5341 u22 22),Z2176,Z2176⟩,⟨Z2965,(R (R Z6082 u44 44) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z484 u26 26),Z3880,(R Z6864 u44 44),(R Z484 u26 26)⟩,⟨Z1465,Z4909,Z7694,Z1465⟩,⟨Z2367,Z5458,Z2367,Z2367⟩,⟨(R u127 Z3151 127),(R Z6203 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4204 u20 20),(R Z7020 u70 70),(R u79 Z658 79)⟩,⟨Z1712,(R (R Z5069 u20 20) u112 112),Z7815,Z1712⟩,⟨(R u49 Z2596 49),Z5736,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3267 63),Z6414,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R Z6612 u44 44),(R u1 Z101 1)⟩,⟨(R Z938 u20 20),(R (R Z4584 u36 36) u100 100),(R (R Z7184 u82 82) u110 110),(R Z938 u20 20)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5237 u20 20) u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z5990,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R Z6715 u70 70),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),Z4801,Z7356,(R Z1260 u26 26)⟩,⟨Z2217,(R Z5361 u22 22),Z2217,Z2217⟩,⟨(R u90 Z3009 90),(R Z6104 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z507,Z3998,(R Z6891 u70 70),Z507⟩,⟨Z1503,(R Z4941 u22 22),(R Z7718 u44 44),Z1503⟩,⟨(R Z2476 u44 44),(R Z5504 u112 112),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3193,(R Z6224 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z693,(R Z4252 u20 20),(R Z7042 u82 82),Z693⟩,⟨(R Z1788 u36 36),Z5090,(R Z7838 u110 110),(R Z1788 u36 36)⟩,⟨Z2658,(R (R Z5767 u36 36) u100 100),Z2658,Z2658⟩,⟨Z3318,Z6448,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3620,(R Z6636 u44 44),(R (R Z165 u20 20) u36 36)⟩,⟨Z1006,Z4708,(R Z7226 u82 82),Z1006⟩,⟨Z2110,(R Z5267 u20 20),Z2110,Z2110⟩,⟨(R u24 Z2878 24),Z6020,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3799,(R Z6744 u110 110),(R (R Z400 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z4849 u36 36) u100 100),Z7461,(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2291 u112 112),(R (R (R Z5380 u22 22) u36 36) u100 100),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u127 Z3063 127),Z6139,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,(R Z4060 u22 22),(R (R Z6914 u70 70) u82 82),Z565⟩,⟨(R u90 Z1538 90),Z4965,Z7746,(R u90 Z1538 90)⟩,⟨(R u113 Z2528 113),Z5642,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,Z6262,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4298 u22 22) u112 112),Z7075,(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),Z5141,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z5786 u36 36) u100 100),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3372,Z6536,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z6543,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R Z4306 u22 22),Z7118,(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R (R Z5149 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2717 49),(R Z5824 u112 112),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z175,Z3639,Z6643,Z175⟩,⟨(R Z1048 u22 22),Z4724,(R Z7245 u82 82),(R Z1048 u22 22)⟩,⟨Z2119,(R (R (R (R Z5273 u20 20) u36 36) u100 100) u112 112),Z2119,Z2119⟩,⟨Z2896,(R Z6030 u70 70),Z2896,Z2896⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3813,(R Z6754 u82 82),(R (R Z405 u70 70) u88 88)⟩,⟨Z1356,Z4857,(R Z7469 u44 44),Z1356⟩,⟨Z2300,(R Z5395 u22 22),Z2300,Z2300⟩,⟨(R Z3092 u44 44),Z6147,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4076,(R Z6938 u70 70),(R (R Z590 u28 28) u44 44)⟩,⟨(R u90 Z1543 90),Z5000,(R Z7754 u44 44),(R u90 Z1543 90)⟩,⟨(R u113 Z2533 113),Z5656,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3228 u110 110),Z6270,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3462,Z6567,(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4427,Z7136,(R u15 Z762 15)⟩,⟨Z1977,Z5185,Z1977,Z1977⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5869 u112 112),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3686,Z6672,(R u1 Z207 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4763,(R (R Z7268 u82 82) u110 110),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2153,(R Z5311 u20 20),Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R Z6066 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3860,Z6842,(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4890 u112 112),Z7617,(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2345 u110 110),Z5432,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u92 Z3115 92),(R Z6176 u82 82),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z619 15),Z4168,(R (R Z6997 u70 70) u110 110),(R u15 Z619 15)⟩,⟨(R u92 Z1645 92),Z5050,(R Z7782 u44 44),(R u92 Z1645 92)⟩,⟨(R u49 Z2550 49),(R (R Z5711 u36 36) u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3256 127),(R Z6330 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,Z6594,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4545,(R Z7165 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2024,(R (R Z5205 u20 20) u22 22),Z2024,Z2024⟩,⟨(R u102 Z2799 102),(R Z5954 u70 70),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3719,(R Z6696 u110 110),(R u15 Z305 15)⟩,⟨(R u24 Z1190 24),(R Z4788 u22 22),(R (R Z7287 u82 82) u110 110),(R u24 Z1190 24)⟩,⟨(R Z2184 u110 110),(R (R Z5348 u22 22) u112 112),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2989 u26 26),(R (R Z6088 u70 70) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z492,Z3886,(R Z6870 u110 110),Z492⟩,⟨Z1481,Z4919,Z7705,Z1481⟩,⟨Z2401,(R (R (R Z5469 u36 36) u100 100) u112 112),Z2401,Z2401⟩,⟨(R u127 Z3163 127),(R Z6211 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R (R (R Z4213 u20 20) u36 36) u100 100),(R (R Z7028 u44 44) u70 70),Z676⟩,⟨(R Z1737 u38 38),(R Z5076 u22 22),(R Z7824 u44 44),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R Z5747 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),Z6423,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z6619,(R u65 Z117 65)⟩,⟨Z949,Z4638,(R Z7194 u82 82),Z949⟩,⟨Z2066,(R Z5247 u20 20),Z2066,Z2066⟩,⟨(R u127 Z2852 127),Z5998,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3762,(R (R Z6726 u44 44) u70 70),Z353⟩,⟨(R u90 Z1271 90),(R Z4809 u112 112),(R Z7379 u110 110),(R u90 Z1271 90)⟩,⟨Z2230,(R Z5367 u22 22),Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z6120,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4012 u36 36) u100 100),(R (R Z6897 u70 70) u110 110),(R u15 Z519 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4947 u22 22),(R Z7726 u44 44),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2510 49),Z5587,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3198,(R Z6230 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z718 u70 70),(R Z4266 u22 22),(R (R Z7048 u44 44) u82 82),(R Z718 u70 70)⟩,⟨Z1810,Z5099,(R (R Z7845 u44 44) u110 110),Z1810⟩,⟨Z2678,(R (R Z5774 u36 36) u100 100),Z2678,Z2678⟩,⟨Z3324,Z6507,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z6551 u44 44),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4320,Z7122,(R u79 Z748 79)⟩,⟨Z1911,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1911,Z1911⟩,⟨(R u113 Z2731 113),(R Z5843 u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z188,Z3645,Z6648,Z188⟩,⟨Z1057,(R Z4735 u22 22),(R Z7251 u82 82),Z1057⟩,⟨Z2130,(R Z5287 u20 20),Z2130,Z2130⟩,⟨Z2906,(R (R Z6035 u70 70) u82 82),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z421 1),Z3823,(R (R Z6759 u44 44) u82 82),(R u1 Z421 1)⟩,⟨(R u92 Z1375 92),(R (R Z4862 u36 36) u100 100),(R (R Z7479 u44 44) u110 110),(R u92 Z1375 92)⟩,⟨Z2304,(R Z5402 u22 22),Z2304,Z2304⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6152 u44 44),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z600,Z4104,(R Z6970 u70 70),Z600⟩,⟨Z1550,Z5009,Z7758,Z1550⟩,⟨(R u113 Z2537 113),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),(R Z6278 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z6572,(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4448,Z7150,(R u15 Z766 15)⟩,⟨Z1990,(R Z5189 u112 112),Z1990,Z1990⟩,⟨(R u102 Z2782 102),Z5882,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z6679 u44 44),(R u65 Z233 65)⟩,⟨Z1129,(R Z4769 u20 20),(R (R Z7274 u82 82) u110 110),Z1129⟩,⟨(R Z2162 u44 44),(R (R (R Z5317 u22 22) u36 36) u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2947 113),(R Z6071 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z463,Z3866,Z6847,Z463⟩,⟨(R u92 Z1437 92),(R Z4898 u112 112),(R Z7629 u110 110),(R u92 Z1437 92)⟩,⟨Z2352,Z5442,Z2352,Z2352⟩,⟨Z3124,(R Z6194 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z643,Z4188,(R (R Z7011 u44 44) u70 70),Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5057 u20 20) u22 22),(R Z7798 u44 44),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z5715 u36 36) u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3260 127),Z6340,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3546,Z6602,(R (R Z87 u70 70) u82 82)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4568 u36 36) u100 100),(R Z7169 u110 110),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2029,(R Z5210 u20 20),Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R Z5962 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3735,Z6703,(R u15 Z318 15)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R Z4793 u22 22),(R Z7291 u82 82),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R Z2188 u110 110),(R Z5352 u22 22),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2997,(R Z6094 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u90 Z499 90),Z3978,(R Z6876 u44 44),(R u90 Z499 90)⟩,⟨Z1493,(R (R (R Z4927 u20 20) u36 36) u100 100),Z7710,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5484 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,(R (R Z6216 u44 44) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z681,(R Z4232 u20 20),(R (R Z7032 u70 70) u110 110),Z681⟩,⟨Z1758,(R Z5081 u22 22),(R Z7828 u110 110),Z1758⟩,⟨(R u113 Z2633 113),Z5751,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R Z6432 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,Z6624,(R u65 Z128 65)⟩,⟨Z964,Z4672,(R Z7201 u82 82),Z964⟩,⟨Z2084,(R (R Z5254 u20 20) u112 112),Z2084,Z2084⟩,⟨Z2865,Z6003,Z2865,Z2865⟩⟩,⟨⟨Z364,Z3767,(R Z6731 u82 82),Z364⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z4828 u36 36) u100 100),Z7437,(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2240,(R Z5371 u22 22),Z2240,Z2240⟩,⟨(R u127 Z3045 127),Z6130,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4038,(R (R Z6907 u70 70) u82 82),(R u79 Z545 79)⟩,⟨Z1530,(R Z4951 u22 22),Z7730,Z1530⟩,⟨(R u49 Z2515 49),Z5605,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,Z6242,Z3203,Z3203⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z4274 u22 22) u36 36) u100 100),(R Z7052 u82 82),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1815 u100 100),Z5124,(R Z7851 u110 110),(R Z1815 u100 100)⟩,⟨Z2691,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2691,Z2691⟩,⟨Z3328,(R Z6519 u110 110),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z6556 u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R (R Z4332 u36 36) u100 100),Z7126,(R u79 Z753 79)⟩,⟨(R u102 Z1956 102),Z5166,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2739 113),Z5851,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3661,(R Z6656 u44 44),(R Z192 u100 100)⟩,⟨Z1064,(R Z4747 u112 112),(R Z7255 u82 82),Z1064⟩,⟨Z2135,(R (R Z5294 u20 20) u112 112),Z2135,Z2135⟩,⟨(R Z2910 u88 88),(R Z6042 u70 70),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R Z6763 u82 82),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z4866 u36 36) u100 100),(R Z7583 u44 44),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2318,(R Z5409 u22 22),Z2318,Z2318⟩,⟨(R u92 Z3106 92),Z6160,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z606,(R Z4126 u22 22),(R (R Z6988 u70 70) u110 110),Z606⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5016 u36 36) u100 100),(R Z7762 u44 44),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5683 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),Z6290,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z6580,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4492,Z7155,(R u79 Z786 79)⟩,⟨Z2003,(R (R Z5193 u20 20) u22 22),Z2003,Z2003⟩,⟨(R u102 Z2791 102),Z5915,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z244 u70 70),Z3699,(R Z6684 u44 44),(R Z244 u70 70)⟩,⟨Z1167,(R Z4777 u20 20),(R (R Z7278 u44 44) u82 82),Z1167⟩,⟨Z2170,(R Z5324 u22 22),Z2170,Z2170⟩,⟨(R u113 Z2956 113),(R Z6078 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,Z3875,Z6861,Z481⟩,⟨Z1452,Z4902,Z7691,Z1452⟩,⟨Z2360,Z5453,Z2360,Z2360⟩,⟨(R u63 Z3128 63),(R Z6199 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4192 u20 20) u22 22),(R (R Z7017 u44 44) u70 70),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5063 u20 20) u36 36) u100 100),(R Z7811 u44 44),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),Z5731,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3264,Z6348,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,Z6608,(R u1 Z91 1)⟩,⟨Z917,(R (R (R Z4576 u36 36) u100 100) u112 112),(R Z7178 u82 82),Z917⟩,⟨Z2040,(R (R Z5218 u20 20) u112 112),Z2040,Z2040⟩,⟨(R u127 Z2834 127),Z5970,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,Z6712,(R u79 Z334 79)⟩,⟨Z1235,(R Z4797 u22 22),Z7331,Z1235⟩,⟨(R Z2210 u44 44),(R Z5357 u22 22),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z3006 90),(R Z6100 u70 70),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z503,(R Z3987 u22 22),Z6883,Z503⟩,⟨Z1497,(R Z4937 u22 22),Z7715,Z1497⟩,⟨Z2469,Z5492,Z2469,Z2469⟩,⟨Z3184,(R Z6221 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z690,(R Z4242 u20 20),(R Z7037 u82 82),Z690⟩,⟨Z1783,(R Z5085 u22 22),Z7832,Z1783⟩,⟨Z2645,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2645,Z2645⟩,⟨(R u127 Z3299 127),Z6442,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z146,Z3616,Z6631,Z146⟩,⟨Z969,Z4692,(R (R Z7223 u82 82) u110 110),Z969⟩,⟨Z2105,(R Z5261 u20 20),Z2105,Z2105⟩,⟨(R u24 Z2874 24),(R Z6016 u110 110),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 Z372 24),Z3774,Z6741,(R u24 Z372 24)⟩,⟨(R u90 Z1324 90),Z4838,(R Z7448 u44 44),(R u90 Z1324 90)⟩,⟨Z2284,(R (R (R Z5377 u22 22) u36 36) u100 100),Z2284,Z2284⟩,⟨(R u127 Z3057 127),Z6135,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4056 u20 20),(R (R Z6911 u70 70) u82 82),(R u79 Z556 79)⟩,⟨Z1534,Z4958,Z7740,Z1534⟩,⟨(R u113 Z2525 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3214,Z6255,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z730 15),(R Z4292 u22 22),Z7067,(R u15 Z730 15)⟩,⟨Z1886,(R Z5134 u112 112),Z1886,Z1886⟩,⟨(R Z2698 u100 100),(R (R (R Z5783 u36 36) u100 100) u112 112),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3355,Z6528,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z6562,(R u65 Z22 65)⟩,⟨Z758,Z4361,(R Z7132 u44 44),Z758⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5174 u112 112),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨Z2753,(R Z5863 u112 112),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3668,Z6664,(R u1 Z199 1)⟩,⟨Z1074,Z4756,(R Z7262 u82 82),Z1074⟩,⟨Z2143,(R (R Z5307 u20 20) u112 112),Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R Z6059 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z6832,(R u65 Z446 65)⟩,⟨(R u92 Z1428 92),Z4884,Z7596,(R u92 Z1428 92)⟩,⟨Z2340,(R (R Z5414 u22 22) u112 112),Z2340,Z2340⟩,⟨Z3111,Z6168,Z3111,Z3111⟩⟩,⟨⟨(R u92 Z610 92),Z4144,(R Z6993 u70 70),(R u92 Z610 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5032 u112 112),Z7767,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z5702 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3252 127),Z6314,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R Z6588 u110 110),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4514 u36 36) u100 100),(R Z7159 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2010,(R (R (R (R Z5198 u20 20) u22 22) u36 36) u100 100),Z2010,Z2010⟩,⟨(R u102 Z2795 102),(R Z5934 u44 44),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3706,(R Z6691 u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z4783 u20 20),(R (R (R Z7283 u44 44) u82 82) u110 110),(R Z1177 u88 88)⟩,⟨Z2177,(R (R (R Z5342 u22 22) u36 36) u100 100),Z2177,Z2177⟩,⟨Z2976,(R (R Z6083 u44 44) u70 70),Z2976,Z2976⟩⟩,⟨⟨(R Z485 u26 26),Z3881,(R Z6865 u110 110),(R Z485 u26 26)⟩,⟨Z1466,Z4910,Z7695,Z1466⟩,⟨(R Z2369 u38 38),(R Z5460 u112 112),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3152 127),(R Z6204 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4208 u20 20),(R Z7021 u70 70),(R u79 Z659 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5070 u20 20),(R Z7818 u44 44),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),Z5737,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),Z6416,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R Z6614 u110 110),(R u1 Z103 1)⟩,⟨(R Z939 u20 20),(R (R Z4588 u36 36) u100 100),(R Z7185 u82 82),(R Z939 u20 20)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5241 u20 20),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),Z5991,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R Z6716 u70 70),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z4802,(R Z7357 u44 44),(R u90 Z1262 90)⟩,⟨Z2218,(R Z5362 u22 22),Z2218,Z2218⟩,⟨(R u90 Z3010 90),Z6106,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z512,Z4000,(R Z6893 u70 70),Z512⟩,⟨Z1504,(R (R (R Z4942 u22 22) u36 36) u100 100),(R Z7719 u110 110),Z1504⟩,⟨(R Z2477 u44 44),(R Z5505 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3194,(R Z6225 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z694,(R Z4254 u22 22),(R Z7043 u82 82),Z694⟩,⟨(R Z1789 u36 36),Z5091,(R Z7839 u110 110),(R Z1789 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z5769 u36 36) u100 100),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3320,Z6494,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3632,(R Z6638 u110 110),(R (R Z166 u20 20) u36 36)⟩,⟨(R u92 Z1016 92),(R Z4710 u112 112),(R Z7238 u82 82),(R u92 Z1016 92)⟩,⟨Z2112,(R (R (R Z5269 u20 20) u36 36) u100 100),Z2112,Z2112⟩,⟨Z2880,Z6022,Z2880,Z2880⟩⟩,⟨⟨(R Z401 u70 70),Z3800,Z6746,(R Z401 u70 70)⟩,⟨(R u90 Z1333 90),Z4851,(R Z7464 u110 110),(R u90 Z1333 90)⟩,⟨(R Z2292 u100 100),(R (R (R Z5381 u22 22) u36 36) u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3068,Z6140,Z3068,Z3068⟩⟩,⟨⟨Z567,Z4061,(R (R Z6915 u70 70) u82 82),Z567⟩,⟨(R u90 Z1539 90),Z4980,Z7748,(R u90 Z1539 90)⟩,⟨(R u113 Z2529 113),(R Z5647 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3224 u110 110),Z6263,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4299 u22 22) u112 112),(R Z7077 u44 44),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),Z5142,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3373,Z6538,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z6544,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4308 u22 22),Z7119,(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),(R (R Z5150 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),(R Z5828 u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z178,Z3641,Z6644,Z178⟩,⟨Z1051,Z4732,(R Z7246 u82 82),Z1051⟩,⟨Z2121,(R (R (R Z5274 u20 20) u36 36) u100 100),Z2121,Z2121⟩,⟨Z2897,(R Z6031 u70 70),Z2897,Z2897⟩⟩,⟨⟨Z406,Z3814,(R Z6756 u82 82),Z406⟩,⟨(R Z1364 u28 28),Z4858,(R Z7470 u110 110),(R Z1364 u28 28)⟩,⟨Z2301,(R Z5398 u22 22),Z2301,Z2301⟩,⟨(R (R Z3094 u28 28) u44 44),Z6148,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4077,(R Z6940 u70 70),(R (R Z591 u28 28) u44 44)⟩,⟨(R u90 Z1544 90),(R (R Z5002 u36 36) u100 100),(R Z7755 u110 110),(R u90 Z1544 90)⟩,⟨(R u113 Z2534 113),(R Z5659 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3229 u110 110),Z6272,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,Z6568,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R (R Z4430 u36 36) u100 100),Z7144,(R u15 Z763 15)⟩,⟨Z1978,Z5186,Z1978,Z1978⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5870 u112 112),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3688,(R (R Z6674 u44 44) u110 110),(R u1 Z212 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z4764 u112 112),(R Z7270 u82 82),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2154,(R Z5314 u22 22),Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R Z6067 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z3861,(R Z6843 u44 44),Z455⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4891,Z7622,(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2347,(R (R Z5433 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u92 Z3116 92),(R Z6182 u82 82),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R Z6999 u70 70),(R u15 Z621 15)⟩,⟨(R Z1656 u88 88),(R Z5053 u112 112),(R (R Z7787 u44 44) u110 110),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3257 127),(R Z6332 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z6595,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4547,(R Z7166 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2025,(R (R Z5206 u20 20) u22 22),Z2025,Z2025⟩,⟨Z2801,(R Z5955 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R Z6699 u110 110),(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),(R (R (R Z4789 u22 22) u36 36) u100 100),(R (R Z7288 u82 82) u110 110),(R u24 Z1191 24)⟩,⟨(R Z2185 u110 110),(R Z5349 u22 22),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2990 u26 26),(R Z6090 u70 70),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z3914,Z6872,(R u90 Z495 90)⟩,⟨Z1482,Z4920,(R Z7707 u44 44),Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5470 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6212 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,(R (R (R Z4214 u20 20) u36 36) u100 100),(R (R Z7029 u44 44) u70 70),Z677⟩,⟨(R u102 Z1755 102),(R Z5077 u22 22),(R Z7825 u44 44),(R u102 Z1755 102)⟩,⟨(R u113 Z2623 113),(R Z5748 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),Z6424,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,Z6620,(R u65 Z118 65)⟩,⟨Z950,Z4644,(R (R Z7197 u44 44) u82 82),Z950⟩,⟨(R u102 Z2072 102),(R (R (R Z5248 u20 20) u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2855,Z5999,Z2855,Z2855⟩⟩,⟨⟨Z354,Z3763,(R (R Z6727 u70 70) u110 110),Z354⟩,⟨Z1280,Z4811,Z7387,Z1280⟩,⟨Z2236,(R Z5368 u22 22),Z2236,Z2236⟩,⟨(R u63 Z3025 63),Z6125,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4018,(R Z6899 u70 70),(R u15 Z524 15)⟩,⟨(R u90 Z1527 90),(R (R Z4948 u22 22) u112 112),(R Z7727 u110 110),(R u90 Z1527 90)⟩,⟨(R u49 Z2511 49),(R (R Z5598 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3199,(R Z6231 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4268 u22 22),(R (R Z7049 u82 82) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1812 u100 100),Z5100,(R Z7846 u44 44),(R Z1812 u100 100)⟩,⟨Z2680,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2680,Z2680⟩,⟨Z3325,Z6512,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z6552 u44 44),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z4325,(R Z7123 u44 44),(R u79 Z749 79)⟩,⟨Z1923,(R (R Z5154 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z5844,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3647,Z6651,(R Z189 u100 100)⟩,⟨Z1058,Z4736,(R (R Z7252 u44 44) u82 82),Z1058⟩,⟨Z2131,(R (R Z5288 u20 20) u112 112),Z2131,Z2131⟩,⟨(R Z2907 u88 88),(R (R Z6036 u70 70) u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z423 1),Z3828,(R (R Z6760 u82 82) u110 110),(R u1 Z423 1)⟩,⟨(R u92 Z1376 92),(R (R Z4863 u36 36) u100 100),(R Z7485 u110 110),(R u92 Z1376 92)⟩,⟨Z2312,(R (R Z5404 u22 22) u112 112),Z2312,Z2312⟩,⟨Z3100,(R Z6155 u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u92 Z601 92),Z4112,(R Z6982 u70 70),(R u92 Z601 92)⟩,⟨Z1553,Z5011,(R (R Z7759 u44 44) u110 110),Z1553⟩,⟨(R u113 Z2538 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3239 63),(R Z6280 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z6574,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4464,Z7151,(R u15 Z767 15)⟩,⟨Z1998,Z5190,Z1998,Z1998⟩,⟨Z2783,(R Z5886 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z237 65),Z3694,(R Z6680 u44 44),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),(R Z4771 u20 20),(R Z7275 u82 82),(R u24 Z1130 24)⟩,⟨Z2164,(R Z5319 u22 22),Z2164,Z2164⟩,⟨(R u113 Z2952 113),(R Z6074 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,Z3868,Z6857,Z470⟩,⟨(R u92 Z1438 92),(R Z4899 u112 112),Z7631,(R u92 Z1438 92)⟩,⟨Z2354,Z5443,Z2354,Z2354⟩,⟨(R u63 Z3125 63),(R Z6195 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4189 u20 20) u22 22),(R (R Z7012 u70 70) u110 110),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5058 u20 20),(R (R Z7808 u44 44) u110 110),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z5716 u36 36) u100 100),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3261 127),Z6342,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z6603,Z88⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4570 u36 36) u100 100),Z7171,(R (R Z887 u20 20) u22 22)⟩,⟨Z2030,(R Z5211 u20 20),Z2030,Z2030⟩,⟨(R u63 Z2820 63),(R Z5963 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3737,Z6704,(R u15 Z320 15)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R Z4794 u22 22),(R Z7292 u82 82),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨Z2189,(R (R (R Z5353 u22 22) u36 36) u100 100),Z2189,Z2189⟩,⟨(R u90 Z2998 90),(R Z6095 u70 70),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z500,(R Z3982 u20 20),(R Z6877 u44 44),Z500⟩,⟨Z1494,(R (R Z4933 u20 20) u112 112),Z7712,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5485,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R (R Z6217 u82 82) u110 110),Z3177,Z3177⟩⟩,⟨⟨Z686,(R Z4236 u20 20),(R (R Z7033 u70 70) u110 110),Z686⟩,⟨(R Z1762 u100 100),(R Z5082 u22 22),(R Z7829 u110 110),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),Z5752,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),(R Z6434 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z6626,(R u65 Z130 65)⟩,⟨Z965,(R Z4678 u112 112),(R Z7216 u82 82),Z965⟩,⟨Z2087,(R Z5255 u20 20),Z2087,Z2087⟩,⟨(R u24 Z2866 24),Z6008,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3769,Z6737,(R u24 Z365 24)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4834 u112 112),(R Z7439 u44 44),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2241,(R Z5372 u22 22),Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6131,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4044,(R (R Z6908 u70 70) u82 82),(R u79 Z550 79)⟩,⟨(R u90 Z1531 90),Z4954,(R Z7736 u44 44),(R u90 Z1531 90)⟩,⟨(R u49 Z2518 49),Z5607,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,Z6244,Z3208,Z3208⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R (R Z4276 u22 22) u36 36) u100 100),Z7057,(R (R Z723 u70 70) u110 110)⟩,⟨Z1817,Z5127,Z7852,Z1817⟩,⟨(R Z2694 u100 100),(R (R Z5780 u36 36) u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3351,(R Z6520 u110 110),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z6558,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),Z4340,Z7129,(R u79 Z754 79)⟩,⟨(R u102 Z1962 102),Z5167,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2743 113),(R Z5853 u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3663,(R Z6659 u110 110),(R Z193 u100 100)⟩,⟨Z1070,Z4748,(R Z7256 u82 82),Z1070⟩,⟨Z2136,(R Z5297 u20 20),Z2136,Z2136⟩,⟨(R Z2911 u88 88),(R Z6043 u70 70),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,Z6785,(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z4867 u36 36) u100 100),Z7587,(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2319,(R Z5411 u22 22),Z2319,Z2319⟩,⟨(R u92 Z3107 92),Z6162,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4128 u22 22),(R Z6989 u70 70),(R u92 Z607 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5017 u36 36) u100 100) u112 112),(R Z7763 u110 110),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z5692,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),Z6292,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z6584 u44 44),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4496,Z7156,(R u79 Z787 79)⟩,⟨Z2004,(R (R Z5195 u20 20) u22 22),Z2004,Z2004⟩,⟨Z2792,Z5918,Z2792,Z2792⟩⟩,⟨⟨(R Z268 u22 22),Z3701,(R Z6686 u44 44),(R Z268 u22 22)⟩,⟨Z1168,(R (R Z4780 u20 20) u112 112),(R (R Z7279 u82 82) u110 110),Z1168⟩,⟨Z2171,(R Z5325 u22 22),Z2171,Z2171⟩,⟨(R u113 Z2958 113),(R Z6079 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3878,Z6862,(R Z482 u26 26)⟩,⟨Z1454,(R Z4905 u22 22),(R Z7692 u44 44),Z1454⟩,⟨Z2361,(R (R Z5454 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u63 Z3138 63),(R Z6200 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4194 u20 20),(R (R Z7018 u70 70) u110 110),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5066 u20 20),(R Z7812 u110 110),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z5733,Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z6410,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R Z6610 u44 44),(R u1 Z92 1)⟩,⟨Z935,(R (R Z4578 u36 36) u100 100),(R Z7180 u82 82),Z935⟩,⟨Z2050,(R Z5219 u20 20),Z2050,Z2050⟩,⟨(R u127 Z2837 127),Z5978,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3746,(R Z6713 u70 70),(R u79 Z335 79)⟩,⟨Z1247,(R Z4798 u22 22),Z7346,Z1247⟩,⟨(R Z2212 u44 44),(R (R Z5359 u22 22) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3007 90),(R Z6102 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z504 90),(R Z3988 u22 22),(R (R Z6884 u70 70) u82 82),(R u90 Z504 90)⟩,⟨Z1499,(R Z4939 u22 22),Z7716,Z1499⟩,⟨Z2470,Z5496,Z2470,Z2470⟩,⟨Z3188,(R Z6222 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z691,(R Z4244 u20 20),(R Z7038 u82 82),Z691⟩,⟨(R Z1786 u36 36),(R Z5086 u22 22),(R (R Z7833 u44 44) u110 110),(R Z1786 u36 36)⟩,⟨Z2647,(R (R Z5765 u36 36) u100 100),Z2647,Z2647⟩,⟨(R Z3316 u112 112),Z6444,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3618,Z6632,(R Z162 u20 20)⟩,⟨(R u92 Z1004 92),(R Z4696 u112 112),(R Z7224 u82 82),(R u92 Z1004 92)⟩,⟨Z2107,(R (R Z5264 u20 20) u112 112),Z2107,Z2107⟩,⟨(R u24 Z2875 24),Z6018,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z386,Z3793,Z6742,Z386⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z4839 u36 36) u100 100),Z7451,(R u92 (R u90 Z1326 90) 92)⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3061 127),Z6136,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4058 u22 22),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u79 Z557 79)⟩,⟨Z1535,(R Z4962 u112 112),(R Z7743 u44 44),Z1535⟩,⟨(R u113 Z2526 113),(R (R Z5616 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3216,Z6256,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z731 15),(R Z4296 u22 22),Z7071,(R u15 Z731 15)⟩,⟨Z1887,(R (R Z5138 u36 36) u100 100),Z1887,Z1887⟩,⟨(R Z2699 u100 100),(R (R (R Z5784 u36 36) u100 100) u112 112),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3357,Z6534,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z6563,(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4363,(R Z7133 u110 110),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z5175,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R Z2774 u38 38),(R Z5864 u112 112),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,Z6666,(R u1 Z200 1)⟩,⟨Z1075,Z4757,(R Z7263 u82 82),Z1075⟩,⟨Z2144,(R (R Z5308 u20 20) u112 112),Z2144,Z2144⟩,⟨(R u49 Z2921 49),(R Z6062 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R Z6834 u44 44),(R u65 Z447 65)⟩,⟨(R u92 Z1429 92),(R Z4885 u112 112),Z7604,(R u92 Z1429 92)⟩,⟨(R Z2342 u110 110),(R Z5415 u22 22),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u92 Z3112 92),(R Z6170 u82 82),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4152 u36 36) u100 100),(R Z6994 u70 70),(R u92 Z611 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5041,Z7768,(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z5704 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3253 127),Z6318,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z6590,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4515 u36 36) u100 100),Z7161,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R (R Z5200 u20 20) u22 22),Z2015,Z2015⟩,⟨(R u102 Z2796 102),(R Z5938 u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3708,(R Z6692 u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4784 u22 22),(R (R Z7284 u44 44) u82 82),(R Z1179 u88 88)⟩,⟨Z2178,(R Z5344 u22 22),Z2178,Z2178⟩,⟨Z2977,(R (R Z6084 u44 44) u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z488 90),Z3882,Z6867,(R u90 Z488 90)⟩,⟨Z1470,(R (R Z4911 u36 36) u100 100),Z7696,Z1470⟩,⟨(R Z2370 u38 38),Z5462,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3153 127),(R Z6206 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4209 u20 20),(R Z7025 u70 70),(R u79 Z660 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5072 u20 20),(R Z7819 u110 110),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R Z5739 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z6418,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R Z6615 u110 110),(R u1 Z104 1)⟩,⟨(R Z940 u20 20),Z4624,(R Z7186 u82 82),(R Z940 u20 20)⟩,⟨(R Z2054 u38 38),(R (R Z5243 u20 20) u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2847 127),Z5992,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,(R Z6720 u70 70),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),(R (R Z4803 u36 36) u100 100),Z7360,(R u90 Z1265 90)⟩,⟨Z2223,(R (R (R Z5363 u22 22) u36 36) u100 100),Z2223,Z2223⟩,⟨(R u90 Z3011 90),Z6108,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z513 15),Z4002,(R Z6894 u70 70),(R u15 Z513 15)⟩,⟨Z1510,(R Z4944 u22 22),(R (R Z7723 u44 44) u110 110),Z1510⟩,⟨Z2478,Z5506,Z2478,Z2478⟩,⟨Z3195,(R Z6226 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z695,(R Z4256 u22 22),(R Z7045 u82 82),Z695⟩,⟨Z1791,(R (R Z5092 u36 36) u100 100),Z7841,Z1791⟩,⟨(R Z2669 u20 20),(R (R (R Z5770 u36 36) u100 100) u112 112),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3321,Z6495,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3633,(R Z6639 u110 110),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4712 u112 112),(R Z7241 u82 82),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2113,(R (R (R Z5270 u20 20) u36 36) u100 100),Z2113,Z2113⟩,⟨Z2886,Z6023,Z2886,Z2886⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3808,Z6747,(R (R Z402 u70 70) u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4852,Z7465,(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z5391 u22 22),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3071,Z6142,Z3071,Z3071⟩⟩,⟨⟨Z576,Z4063,(R (R Z6916 u70 70) u82 82),Z576⟩,⟨Z1540,(R (R Z4981 u36 36) u100 100),(R Z7749 u44 44),Z1540⟩,⟨(R u113 Z2530 113),Z5651,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3225,Z6264,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4300 u22 22) u112 112),Z7080,(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R Z5144 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3375,Z6539,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,Z6547,(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R Z4310 u22 22),Z7120,(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),(R (R Z5151 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2724,(R Z5833 u112 112),Z2724,Z2724⟩⟩,⟨⟨Z179,Z3642,Z6646,Z179⟩,⟨Z1052,Z4733,(R Z7247 u82 82),Z1052⟩,⟨Z2122,(R (R (R Z5275 u20 20) u36 36) u100 100),Z2122,Z2122⟩,⟨Z2899,(R Z6032 u70 70),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R Z6757 u82 82),(R u1 Z414 1)⟩,⟨(R Z1366 u28 28),(R (R Z4860 u36 36) u100 100),Z7472,(R Z1366 u28 28)⟩,⟨Z2302,(R (R Z5399 u22 22) u112 112),Z2302,Z2302⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6150 u44 44),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z593,Z4079,(R (R Z6941 u44 44) u70 70),Z593⟩,⟨(R u90 Z1545 90),Z5004,Z7756,(R u90 Z1545 90)⟩,⟨(R u113 Z2535 113),Z5661,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3233 63),(R Z6274 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,Z6570,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R (R Z4432 u36 36) u100 100),(R Z7147 u44 44),(R u15 Z764 15)⟩,⟨Z1983,(R Z5187 u112 112),Z1983,Z1983⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z5871 u112 112),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3689,(R (R Z6675 u44 44) u110 110),(R u1 Z213 1)⟩,⟨(R (R Z1126 u70 70) u88 88),Z4767,(R Z7271 u82 82),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2155,(R Z5315 u22 22),Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R Z6068 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3863,(R Z6844 u110 110),Z459⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4894 u112 112),(R (R Z7623 u44 44) u110 110),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2349,(R Z5439 u112 112),Z2349,Z2349⟩,⟨(R u92 Z3117 92),(R Z6184 u82 82),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4176 u112 112),(R Z7000 u70 70),(R u15 Z622 15)⟩,⟨Z1659,Z5055,(R Z7789 u44 44),Z1659⟩,⟨(R u113 Z2568 113),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3258 127),(R Z6336 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z6596,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4560 u36 36) u100 100),(R Z7167 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2027,(R (R Z5207 u20 20) u22 22),Z2027,Z2027⟩,⟨Z2806,Z5959,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3724,(R Z6700 u110 110),(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),(R Z4791 u22 22),(R (R Z7289 u82 82) u110 110),(R u24 Z1192 24)⟩,⟨Z2186,(R Z5350 u22 22),Z2186,Z2186⟩,⟨(R Z2991 u26 26),(R Z6091 u70 70),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z3934 u36 36) u100 100),Z6873,(R u90 Z497 90)⟩,⟨Z1490,(R (R Z4921 u20 20) u22 22),(R Z7708 u110 110),Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5471 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),(R (R Z6214 u44 44) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z678,(R (R (R Z4215 u20 20) u36 36) u100 100),(R (R Z7030 u44 44) u70 70),Z678⟩,⟨(R u102 Z1756 102),(R (R (R Z5078 u22 22) u36 36) u100 100),(R Z7826 u44 44),(R u102 Z1756 102)⟩,⟨(R u113 Z2624 113),(R Z5749 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),Z6428,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z6622,(R u65 Z126 65)⟩,⟨Z953,Z4656,(R (R Z7198 u82 82) u110 110),Z953⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5251 u20 20),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2859,Z6000,Z2859,Z2859⟩⟩,⟨⟨(R u24 Z356 24),Z3764,(R Z6729 u70 70),(R u24 Z356 24)⟩,⟨Z1287,Z4812,Z7422,Z1287⟩,⟨Z2237,(R (R Z5369 u22 22) u112 112),Z2237,Z2237⟩,⟨(R u63 Z3036 63),Z6127,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4028,(R Z6900 u70 70),(R u15 Z525 15)⟩,⟨Z1528,(R Z4949 u22 22),(R Z7728 u110 110),Z1528⟩,⟨(R u49 Z2513 49),Z5602,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3200,(R Z6232 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z720 u110 110),(R Z4270 u22 22),(R Z7050 u82 82),(R Z720 u110 110)⟩,⟨(R Z1813 u100 100),Z5101,(R Z7848 u44 44),(R Z1813 u100 100)⟩,⟨Z2684,(R (R Z5776 u36 36) u100 100),Z2684,Z2684⟩,⟨Z3326,(R Z6514 u44 44),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R Z6554 u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4327,(R Z7124 u110 110),(R u79 Z750 79)⟩,⟨(R u102 Z1951 102),(R (R Z5155 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2733 113),Z5846,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3649,Z6652,(R Z190 u100 100)⟩,⟨Z1059,Z4740,(R (R Z7253 u82 82) u110 110),Z1059⟩,⟨Z2133,(R Z5291 u20 20),Z2133,Z2133⟩,⟨(R Z2908 u88 88),(R Z6038 u70 70),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z424 1),Z3829,(R Z6761 u82 82),(R u1 Z424 1)⟩,⟨Z1393,(R (R (R Z4864 u36 36) u100 100) u112 112),Z7578,Z1393⟩,⟨Z2314,(R Z5406 u22 22),Z2314,Z2314⟩,⟨(R u92 Z3101 92),(R Z6156 u110 110),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z602,Z4116,(R Z6985 u70 70),Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5013 u36 36) u100 100),(R Z7760 u44 44),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z5670 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3242 63),Z6286,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z6575,Z35⟩,⟨(R u15 Z768 15),Z4468,(R Z7153 u44 44),(R u15 Z768 15)⟩,⟨Z2001,Z5191,Z2001,Z2001⟩,⟨(R u102 Z2787 102),Z5890,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3696,(R Z6682 u44 44),(R u65 Z238 65)⟩,⟨(R u24 Z1135 24),(R Z4773 u20 20),(R Z7276 u82 82),(R u24 Z1135 24)⟩,⟨Z2165,(R Z5320 u22 22),Z2165,Z2165⟩,⟨(R u113 Z2953 113),(R Z6075 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z3873,(R Z6858 u44 44),Z472⟩,⟨(R u92 Z1445 92),(R Z4900 u112 112),Z7632,(R u92 Z1445 92)⟩,⟨Z2355,(R Z5450 u112 112),Z2355,Z2355⟩,⟨(R u63 Z3126 63),(R Z6196 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4190 u20 20) u22 22),(R Z7014 u70 70),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5061 u20 20),(R Z7809 u44 44),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z5728 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3262 127),Z6343,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3551,Z6604,(R u1 Z89 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4572 u36 36) u100 100),Z7172,(R (R Z888 u20 20) u26 26)⟩,⟨Z2038,(R (R (R Z5212 u20 20) u36 36) u100 100),Z2038,Z2038⟩,⟨(R u63 Z2824 63),(R Z5964 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,Z6708,(R u79 Z328 79)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R (R Z4795 u22 22) u112 112),Z7297,(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2203,(R Z5355 u22 22),Z2203,Z2203⟩,⟨(R u90 Z3001 90),(R Z6096 u70 70),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z501 90),(R Z3984 u20 20),(R Z6879 u110 110),(R u90 Z501 90)⟩,⟨Z1495,(R Z4934 u20 20),(R Z7713 u44 44),Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5487,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R (R Z6219 u82 82) u110 110),Z3182,Z3182⟩⟩,⟨⟨Z688,(R (R Z4238 u20 20) u112 112),(R Z7034 u70 70),Z688⟩,⟨Z1765,(R Z5083 u22 22),Z7830,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R Z6436 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,Z6627,Z139⟩,⟨Z966,(R Z4680 u112 112),(R Z7218 u82 82),Z966⟩,⟨Z2096,(R Z5257 u20 20),Z2096,Z2096⟩,⟨Z2871,(R Z6012 u44 44),Z2871,Z2871⟩⟩,⟨⟨Z366,Z3771,Z6738,Z366⟩,⟨(R u90 Z1320 90),Z4835,Z7444,(R u90 Z1320 90)⟩,⟨Z2271,(R (R (R Z5374 u22 22) u36 36) u100 100),Z2271,Z2271⟩,⟨(R u127 Z3050 127),Z6132,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4046,(R (R Z6909 u70 70) u82 82),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),Z4955,(R Z7737 u110 110),(R u90 Z1532 90)⟩,⟨(R u49 Z2520 49),(R (R Z5611 u36 36) u100 100),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3210,Z6250,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z727 15),(R Z4286 u22 22),Z7058,(R u15 Z727 15)⟩,⟨Z1871,(R (R Z5128 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2696 u100 100),(R (R Z5781 u36 36) u100 100),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3352,Z6523,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z6559,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),Z4344,Z7130,(R u79 Z755 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5168 u112 112),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u113 Z2744 113),(R Z5858 u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3665,(R Z6660 u110 110),Z194⟩,⟨Z1071,Z4750,(R (R Z7260 u44 44) u82 82),Z1071⟩,⟨Z2141,(R (R Z5303 u20 20) u112 112),Z2141,Z2141⟩,⟨Z2912,(R Z6050 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3843,Z6787,(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4879 u112 112),(R Z7593 u110 110),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2338,(R (R Z5412 u22 22) u112 112),Z2338,Z2338⟩,⟨Z3109,Z6163,Z3109,Z3109⟩⟩,⟨⟨(R u92 Z608 92),Z4132,(R Z6990 u70 70),(R u92 Z608 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5018 u36 36) u100 100),(R Z7764 u110 110),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R Z5694 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),Z6310,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z6586 u110 110),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4508,Z7157,(R u79 Z789 79)⟩,⟨Z2006,(R (R Z5196 u20 20) u22 22),Z2006,Z2006⟩,⟨(R u102 Z2793 102),Z5922,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3703,(R Z6688 u44 44),(R Z269 u38 38)⟩,⟨Z1174,(R Z4781 u20 20),(R Z7281 u82 82),Z1174⟩,⟨Z2172,(R Z5340 u22 22),Z2172,Z2172⟩,⟨Z2961,(R Z6080 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R Z483 u26 26),Z3879,Z6863,(R Z483 u26 26)⟩,⟨Z1464,Z4906,(R Z7693 u110 110),Z1464⟩,⟨Z2364,Z5457,Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R Z6202 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4196 u20 20),(R Z7019 u70 70),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5068 u20 20),(R Z7814 u110 110),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z5735,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3266 63),Z6412,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,(R Z6611 u44 44),(R u1 Z100 1)⟩,⟨Z937,(R (R Z4580 u36 36) u100 100),(R (R Z7183 u44 44) u82 82),Z937⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5220 u20 20),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z5980,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3749,(R (R Z6714 u70 70) u82 82),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),Z4800,(R Z7348 u44 44),(R Z1259 u26 26)⟩,⟨(R Z2214 u44 44),(R Z5360 u22 22),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3008,(R Z6103 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z505 90),Z3992,(R Z6890 u70 70),(R u90 Z505 90)⟩,⟨Z1500,(R Z4940 u22 22),Z7717,Z1500⟩,⟨(R Z2475 u44 44),(R Z5503 u112 112),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3189,(R Z6223 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z692,(R Z4248 u20 20),(R Z7040 u82 82),Z692⟩,⟨(R Z1787 u36 36),(R Z5087 u22 22),(R Z7836 u44 44),(R Z1787 u36 36)⟩,⟨Z2652,(R (R Z5766 u36 36) u100 100),Z2652,Z2652⟩,⟨Z3317,Z6446,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3619,(R Z6635 u44 44),(R (R Z164 u20 20) u36 36)⟩,⟨(R u92 Z1005 92),Z4704,(R Z7225 u82 82),(R u92 Z1005 92)⟩,⟨Z2108,(R Z5265 u20 20),Z2108,Z2108⟩,⟨(R u24 Z2877 24),Z6019,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z397,Z3794,(R Z6743 u44 44),Z397⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4845 u112 112),Z7453,(R u92 (R u90 Z1327 90) 92)⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R (R Z5379 u22 22) u36 36) u100 100),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨(R u127 Z3062 127),Z6138,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z562,(R Z4059 u22 22),(R (R (R Z6913 u70 70) u82 82) u110 110),Z562⟩,⟨(R u90 Z1537 90),Z4963,(R Z7744 u110 110),(R u90 Z1537 90)⟩,⟨(R u113 Z2527 113),(R Z5639 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3218,Z6260,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4297 u22 22) u112 112),Z7074,(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),Z5140,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2700,Z2700⟩,⟨Z3359,Z6535,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z6564,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4364,Z7134,(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5177,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R Z2775 u22 22),(R Z5865 u112 112),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z6667,(R u1 Z201 1)⟩,⟨Z1111,(R (R Z4758 u36 36) u100 100),(R Z7264 u82 82),Z1111⟩,⟨Z2145,(R (R Z5309 u20 20) u112 112),Z2145,Z2145⟩,⟨(R u49 Z2929 49),(R Z6063 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R Z6835 u110 110),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4886,Z7611,(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2343 u110 110),(R Z5416 u22 22),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u92 Z3113 92),(R Z6172 u82 82),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z613,Z4160,(R Z6995 u70 70),Z613⟩,⟨Z1606,(R Z5047 u112 112),(R Z7772 u110 110),Z1606⟩,⟨(R u49 Z2548 49),(R (R Z5709 u36 36) u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3254 127),Z6322,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z6591,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4516 u36 36) u100 100),Z7162,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2019,(R (R Z5201 u20 20) u22 22),Z2019,Z2019⟩,⟨Z2797,Z5942,Z2797,Z2797⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3716,(R Z6694 u110 110),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z4786 u22 22),(R (R Z7285 u44 44) u82 82),(R Z1180 u88 88)⟩,⟨Z2182,(R Z5345 u22 22),Z2182,Z2182⟩,⟨Z2986,(R (R Z6086 u70 70) u110 110),Z2986,Z2986⟩⟩,⟨⟨Z489,Z3883,Z6868,Z489⟩,⟨Z1471,Z4916,(R Z7700 u44 44),Z1471⟩,⟨(R Z2372 u38 38),Z5463,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3154 127),(R Z6207 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4210 u20 20),(R Z7026 u70 70),Z669⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5073 u22 22),Z7820,(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z5740,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),Z6420,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z6616 u110 110),(R u65 Z115 65)⟩,⟨(R Z941 u20 20),Z4628,(R Z7187 u82 82),(R Z941 u20 20)⟩,⟨(R u102 Z2059 102),(R Z5244 u20 20),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2849 127),Z5994,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,(R Z6723 u70 70),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),Z4806,Z7361,(R u90 Z1267 90)⟩,⟨Z2224,(R Z5365 u22 22),Z2224,Z2224⟩,⟨Z3012,Z6112,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z517 15),Z4006,(R Z6895 u70 70),(R u15 Z517 15)⟩,⟨Z1516,(R Z4945 u22 22),(R Z7724 u44 44),Z1516⟩,⟨(R Z2479 u44 44),Z5507,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3196,(R Z6227 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z703,(R Z4262 u22 22),(R Z7046 u82 82),Z703⟩,⟨Z1808,Z5094,(R (R Z7843 u44 44) u110 110),Z1808⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5771 u36 36) u100 100),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3322,Z6496,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z172,Z3635,(R Z6640 u110 110),Z172⟩,⟨Z1023,(R Z4716 u112 112),(R (R Z7243 u44 44) u82 82),Z1023⟩,⟨Z2115,(R (R (R Z5271 u20 20) u36 36) u100 100),Z2115,Z2115⟩,⟨Z2888,Z6024,Z2888,Z2888⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3810,(R Z6748 u82 82),(R (R Z403 u70 70) u88 88)⟩,⟨Z1341,Z4853,Z7466,Z1341⟩,⟨(R (R Z2294 u100 100) u112 112),(R (R Z5393 u22 22) u112 112),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3073,Z6143,Z3073,Z3073⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4064,(R Z6926 u70 70),(R (R Z588 u28 28) u44 44)⟩,⟨Z1541,Z4991,Z7752,Z1541⟩,⟨(R u113 Z2531 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3226 u110 110),Z6266,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4302 u22 22),Z7081,(R u79 Z742 79)⟩,⟨Z1897,Z5146,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z5818,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3376,Z6540,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36215 ok36215)
