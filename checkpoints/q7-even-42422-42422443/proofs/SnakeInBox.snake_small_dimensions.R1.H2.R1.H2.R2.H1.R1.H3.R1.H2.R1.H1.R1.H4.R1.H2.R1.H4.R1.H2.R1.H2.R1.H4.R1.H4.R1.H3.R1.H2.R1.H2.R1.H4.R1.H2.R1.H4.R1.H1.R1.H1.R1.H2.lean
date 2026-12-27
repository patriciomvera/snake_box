import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s23675 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 9297861653864642740240) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1400995) (lf 1135026961187029076) (lf 1400995) (lf 1400995)) (node (lf 1761367) (lf 9002893903664964468772) (lf 1761367) (lf 1761367)) (lf 17249018081)) (node (node (lf 11476770955) (lf 8043645190834743672856) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 860278799299035172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 134148204101692) (lf 778319) (lf 778319)) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 95668786593838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 1098986069003329604) (lf 16711622825) (lf 16711622825)) (lf 16175194319) (lf 1116999919636250640)) (node (node (lf 85837127537679366701088780) (lf 7600923349557583544374) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127556637982856) (lf 76971183144972) (lf 127556637982856) (lf 127556637982856)) (lf 8255135803) (lf 878307492936286266))) (node (node (node (lf 2483101701) (lf 9150404794865009737744) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298439) (lf 1135039062123446362) (lf 127005875298439) (lf 127005875298439)) (node (lf 16711950489) (lf 9002812842170206535722) (lf 16711950489) (lf 16711950489)) (lf 3195149)) (node (node (lf 10537279629) (lf 1080983767537631256) (lf 10537279629) (lf 10537279629)) (node (lf 12416606357) (lf 1099000915631702052) (lf 12416606357) (lf 12416606357)) (node (lf 1990887) (lf 1044942872938086468) (lf 1990887) (lf 1990887)) (lf 3408215)) (node (node (lf 10268893331) (lf 1008908582387449914) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 7248535632) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443662547) (lf 1135014318682636312)) (node (node (lf 990878240020267148) (lf 8265006138411358617658) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14765605060) (lf 7748434233061047418900) (lf 14765605060) (lf 14765605060)) (lf 68727329235005) (lf 1135014321366990912))) (node (node (node (lf 2617319431) (lf 8265105194513416765456) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 909832137216704520) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9224371956933029675210) (lf 990893079265771576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440927)) (node (node (lf 13892706443) (lf 1116985077034582044) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 1004423674591936554) (lf 31339772796967) (lf 31339772796967)) (node (lf 958501) (lf 127550597431376) (lf 958501) (lf 958501)) (lf 3285391)) (node (node (lf 84122774184073) (lf 123156577386580) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575929) (lf 6051162634893771505672) (lf 4362575929) (lf 4362575929)) (lf 8121147479) (lf 107214867333178)) (node (node (lf 1269911) (lf 1135012667535818816) (lf 1269911) (lf 1269911)) (node (lf 1071978770998050958) (lf 7748515297854340235284) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1007735) (lf 1008923975214694486))) (node (node (node (lf 9731907719) (lf 92369177968664) (lf 9731907719) (lf 9731907719)) (node (lf 11409850508) (lf 882782499154460684) (lf 11409850508) (lf 11409850508)) (node (lf 12839492374438441861148) (lf 909834881834975292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3506487)) (node (node (lf 87970662170760) (lf 1008892084881096732) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136281) (lf 127558314950716) (lf 66524279136281) (lf 66524279136281)) (lf 16712081641) (lf 3359103)) (node (node (lf 10537361555) (lf 138554572603516) (lf 10537361555) (lf 10537361555)) (node (lf 179226167328839) (lf 9002839845076273135624) (lf 179226167328839) (lf 179226167328839)) (lf 13872528070710259417144) (lf 963877534318641198)) (node (node (lf 6509830169) (lf 8265105228598277226574) (lf 6509830169) (lf 6509830169)) (node (lf 981902380672499858) (lf 801730900873592868) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023615) (lf 1135043458626453624)))) (node (node (node (node (lf 1597573) (lf 864783497096069136) (lf 1597573) (lf 1597573)) (node (lf 1384613) (lf 138554572243028) (lf 1384613) (lf 1384613)) (node (lf 14430134471) (lf 90167201890340) (lf 14430134471) (lf 14430134471)) (lf 17248821441)) (node (node (lf 11476885643) (lf 8265069170114444247064) (lf 11476885643) (lf 11476885643)) (node (lf 168229171806259) (lf 105014366797860) (lf 168229171806259) (lf 168229171806259)) (node (lf 1827023) (lf 7748542345840383574084) (lf 1827023) (lf 1827023)) (lf 3293511)) (node (node (lf 10182981044251920580612) (lf 1116988376374771758) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184537) (lf 122608834936902) (lf 136902151184537) (lf 136902151184537)) (lf 16040911055) (lf 878297595049787416)) (node (node (lf 85837127663781805736230924) (lf 8265069186607118663734) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 181424653688842) (lf 9002956940865608237068) (lf 181424653688842) (lf 181424653688842)) (lf 16980598971) (lf 981891933633462330))) (node (node (node (lf 2483200005) (lf 7600923328666862616592) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 860264503768612872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51133398278219) (lf 9002956957358282653738) (lf 51133398278219) (lf 51133398278219)) (lf 3293461)) (node (node (lf 10537246853) (lf 9298167903037351002136) (lf 10537246853) (lf 10537246853)) (node (lf 16443138197) (lf 105014501015590) (lf 16443138197) (lf 16443138197)) (node (lf 1990851) (lf 9002956972751445442630) (lf 1990851) (lf 1990851)) (lf 3359067)) (node (node (lf 14429642899) (lf 927847087629516864) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 1098993765584617535) (lf 68723839311931) (lf 68723839311931)) (lf 16846315731) (lf 878304192388087836)) (node (node (lf 270351) (lf 1135009369000935482) (lf 270351) (lf 270351)) (node (lf 120959836651660) (lf 8117396136133673811988) (lf 120959836651660) (lf 120959836651660)) (lf 114852675792889672121417788) (lf 1008919579315667022))) (node (node (node (lf 10134560903) (lf 1080987065535692816) (lf 10134560903) (lf 10134560903)) (node (lf 163830319898634) (lf 1004418174752014344) (lf 163830319898634) (lf 163830319898634)) (node (lf 9224371956382669815962) (lf 7748515317645549535288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 7600842263877932630150) (lf 837755298235498524) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 1044957721042681906) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638257863) (lf 1098999263142969436) (lf 15638257863) (lf 15638257863)) (lf 3424633)) (node (node (lf 10805780629) (lf 981902377785966678) (lf 10805780629) (lf 10805780629)) (node (lf 1153027620231119008) (lf 666607515668217864) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16712130791) (lf 117660831776854)) (node (node (lf 1237135) (lf 1080983770221985856) (lf 1237135) (lf 1237135)) (node (lf 184724396580942) (lf 9002902902068126203924) (lf 184724396580942) (lf 184724396580942)) (lf 115457138689183988937637950) (lf 1135024766928781398))) (node (node (node (lf 9731907717) (lf 131952670867480) (lf 9731907717) (lf 9731907717)) (node (lf 1343628) (lf 1004423672578670604) (lf 1343628) (lf 1343628)) (node (lf 16980353243) (lf 107759387836476) (lf 16980353243) (lf 16980353243)) (lf 3440955)) (node (node (lf 3422724115) (lf 8265105201110486532124) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 909834889686761540) (lf 12416639145) (lf 12416639145)) (lf 1117024664621465768) (lf 3539327)) (node (node (lf 12550627475) (lf 7084387489496965791790) (lf 12550627475) (lf 12550627475)) (node (lf 14430101703) (lf 7748515291257270468616) (lf 14430101703) (lf 14430101703)) (lf 16712130745) (lf 1116999921649516590)) (node (node (lf 10805813401) (lf 8265123242996786741326) (lf 10805813401) (lf 10805813401)) (node (lf 51132995625029) (lf 828752498637864996) (lf 51132995625029) (lf 51132995625029)) (lf 2105473) (lf 7084234350616960499728)))) (node (node (node (node (lf 1597575) (lf 981877087407915024) (lf 1597575) (lf 1597575)) (node (lf 161631296610310) (lf 9298140915524447191126) (lf 161631296610310) (lf 161631296610310)) (node (lf 1843415) (lf 990882085223497764) (lf 1843415) (lf 1843415)) (lf 3219847)) (node (node (lf 1155085) (lf 1008889885857841176) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 909832139095752740) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450695200) (lf 990899676335702084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293515)) (node (node (lf 10537345173) (lf 927841590071377974) (lf 10537345173) (lf 10537345173)) (node (lf 67624059232307) (lf 1004418179181199434) (lf 67624059232307) (lf 67624059232307)) (lf 140753663541480) (lf 927848735823216664)) (node (node (lf 88521223348365) (lf 8043744286519220420662) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893197963) (lf 7231862348601457147924) (lf 13893197963) (lf 13893197963)) (lf 16846250171) (lf 1135014320964337722))) (node (node (node (lf 11074084997) (lf 9150449830861283524624) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 860280996443275272) (lf 128104447402149) (lf 128104447402149)) (node (lf 104576584825608357357895706) (lf 9002893911361545863218) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490073)) (node (node (lf 3154255887) (lf 819747501627588636) (lf 3154255887) (lf 3154255887)) (node (lf 16443023509) (lf 122606687453222) (lf 16443023509) (lf 16443023509)) (node (lf 893033) (lf 9002956974950468698186) (lf 893033) (lf 893033)) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 131954281611328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 122610311331932) (lf 516155) (lf 516155)) (lf 8389599349) (lf 963877533110681628)) (node (node (lf 778267) (lf 1135039059975962682) (lf 778267) (lf 778267)) (node (lf 61028197556295) (lf 81369229656084) (lf 61028197556295) (lf 61028197556295)) (lf 140754468946164) (lf 117660831105108))) (node (node (node (lf 13355835527) (lf 7084252369413516525592) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 122604674187272) (lf 15772016811) (lf 15772016811)) (node (lf 53332555816989) (lf 990893079265935416) (lf 53332555816989) (lf 53332555816989)) (lf 3244331)) (node (node (lf 1140957193) (lf 864776895999770652) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 105015709139000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15503777959) (lf 3187075)) (node (node (lf 12416393353) (lf 1135024765116842070) (lf 12416393353) (lf 12416393353)) (node (lf 1630403) (lf 738665111048454152) (lf 1630403) (lf 1630403)) (lf 16577781975) (lf 136350717468792)) (node (node (lf 8191210140627507527822) (lf 1117024661869101120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 81371108868116) (lf 1728595) (lf 1728595)) (lf 2105567) (lf 1135026965952036954))) (node (node (node (lf 11342585993) (lf 1080959578281459736) (lf 11342585993) (lf 11342585993)) (node (lf 7449468967) (lf 860278798225293332) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 7248412732) (lf 15101304989) (lf 15101304989)) (lf 3375425)) (node (node (lf 10403094675) (lf 9298167905236374257692) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719513) (lf 990899676537126980) (lf 106115288719513) (lf 106115288719513)) (lf 16846250155) (lf 878301992559493136)) (node (node (lf 14698373275) (lf 9298023799943902789678) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 9003056017858387312648) (lf 127008023109831) (lf 127008023109831)) (lf 16712114361) (lf 927848737836482614)) (node (node (lf 12953329817) (lf 9298167932724164952142) (lf 12953329817) (lf 12953329817)) (node (lf 46734814781461) (lf 990882084149493796) (lf 46734814781461) (lf 46734814781461)) (lf 8658034785) (lf 756690508969115664)))) (node (node (node (node (lf 1597587) (lf 1134999474738790416) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 1117024663345496150) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761433) (lf 1098968476817391652) (lf 1761433) (lf 1761433)) (lf 3211529)) (node (node (lf 1206980094170578948) (lf 8043744270026546003992) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133602945163411) (lf 1044957720103157796) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101304993) (lf 945863681135755332) (lf 15101304993) (lf 15101304993)) (lf 3244369)) (node (node (lf 1237015) (lf 131953610522678) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 120952655151184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140753663541480) (lf 981891931351760920)) (node (node (lf 720662262378037388) (lf 9150593966940080570422) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14832722117) (lf 9002749779680795328532) (lf 14832722117) (lf 14832722117)) (lf 68727732084829) (lf 981891934036115520))) (node (node (node (lf 11074183301) (lf 8043708236831480463376) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 882810539452432392) (lf 128105521160357) (lf 128105521160357)) (node (lf 138003542139083) (lf 882806686598266936) (lf 138003542139083) (lf 138003542139083)) (lf 3490077)) (node (node (lf 9731956871) (lf 963862689703706652) (lf 9731956871) (lf 9731956871)) (node (lf 1098979476094877844) (lf 860288695306485802) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 958573) (lf 1098993765584617552) (lf 958573) (lf 958573)) (lf 3490145)) (node (node (lf 10330320810210796666888) (lf 1008919577503727694) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564859) (lf 1099005867393450088) (lf 1564859) (lf 1564859)) (lf 16980549875) (lf 1116999920441557020)) (node (node (lf 1319063) (lf 1080977173152120896) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 1098959680723976212) (lf 113813078204559) (lf 113813078204559)) (lf 140754468896988) (lf 16107724884))) (node (node (node (lf 1122313) (lf 9297861658262689251352) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 860278797688422412) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725987057749) (lf 990893080339775544) (lf 68725987057749) (lf 68725987057749)) (lf 3162419)) (node (node (lf 720655664502898824) (lf 7896134290838605381660) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 107764957872188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175145191) (lf 3416479)) (node (node (lf 1946378251) (lf 131956429095008) (lf 1946378251) (lf 1946378251)) (node (lf 178126521409540) (lf 7231952413996934955016) (lf 178126521409540) (lf 178126521409540)) (lf 2039929) (lf 878304193596047406)) (node (node (lf 4362346525) (lf 981897974504915022) (lf 4362346525) (lf 4362346525)) (node (lf 133605361377491) (lf 9003056024455457079316) (lf 133605361377491) (lf 133605361377491)) (lf 2056415) (lf 1135030262339436640))) (node (node (node (lf 5033271307) (lf 1080963976328036376) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 1004423673115541524) (lf 131403384971407) (lf 131403384971407)) (node (lf 1826911) (lf 120953527566396) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 14161207443) (lf 819750800967778350) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 1044957722250641476) (lf 12953526441) (lf 12953526441)) (lf 1957999) (lf 963877532305375248)) (node (node (lf 33537050976269) (lf 1080983769014026286) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630345) (lf 9002677717688710758412) (lf 1630345) (lf 1630345)) (lf 9445854497302812360888) (lf 1008913531129298998)) (node (node (lf 15101075617) (lf 1008923970718318676) (lf 15101075617) (lf 15101075617)) (node (lf 64327672045589) (lf 7748515306650433257508) (lf 64327672045589) (lf 64327672045589)) (lf 17249050865) (lf 7895909104260166680592))))) (node (node (node (node (node (lf 1106053) (lf 783718703803252752) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 131956428505172) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 891802891542118436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249018049)) (node (node (lf 13624254603) (lf 8265006119719660945432) (lf 13624254603) (lf 13624254603)) (node (lf 4362461201) (lf 860280998322323492) (lf 4362461201) (lf 4362461201)) (node (lf 1843423) (lf 7748524331441874059332) (lf 1843423) (lf 1843423)) (lf 3211591)) (node (node (lf 1220629) (lf 963865989043896366) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1099000917779185732) (lf 16711622809) (lf 16711622809)) (lf 16175194287) (lf 1135014318145765392)) (node (node (lf 85837127663781805736280084) (lf 864791189650931766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 7748515293456293724172) (lf 1663051) (lf 1663051)) (lf 16980599027) (lf 927848738104918074))) (node (node (node (lf 4630585349) (lf 7084387473004291375120) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 1117024664016584800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2039961) (lf 828755793951522858) (lf 2039961) (lf 2039961)) (lf 3293453)) (node (node (lf 10537279629) (lf 9298140881439586730008) (lf 10537279629) (lf 10537279629)) (node (lf 16443187379) (lf 860280998456541222) (lf 16443187379) (lf 16443187379)) (node (lf 1892547) (lf 9003056050843736145988) (lf 1892547) (lf 1892547)) (lf 3424599)) (node (node (lf 10268893319) (lf 131953878958138) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998013082) (lf 14966161488) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16443662515) (lf 107213659275292)) (node (node (lf 990879889489035404) (lf 1080969476167958586) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120959836651660) (lf 9002812830075578630164) (lf 120959836651660) (lf 120959836651660)) (lf 68726792364093) (lf 113262784577614))) (node (node (node (lf 4764803079) (lf 1080981567977472016) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1004413776705437704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8191345281055680184474) (lf 101162318004280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490079)) (node (node (lf 11745222791) (lf 1134999475544096796) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 1004403883919212594) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 565285) (lf 134148204101712) (lf 565285) (lf 565285)) (lf 3252619)) (node (node (lf 10268893333) (lf 16107503700) (lf 10268893333) (lf 10268893333)) (node (lf 96718788228421268288241696) (lf 6789032397843495747592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121147447) (lf 107215269986368)) (node (node (lf 1269903) (lf 8043744292016778559552) (lf 1269903) (lf 1269903)) (node (lf 1071978770998018190) (lf 882786898073387028) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1007727) (lf 1008923977362178134))) (node (node (node (lf 92919001325703) (lf 963862689435271192) (lf 92919001325703) (lf 92919001325703)) (node (lf 1392804) (lf 1004413776973873164) (lf 1392804) (lf 1392804)) (node (lf 15101305051) (lf 107757508788284) (lf 15101305051) (lf 15101305051)) (lf 3522871)) (node (node (lf 87970662154376) (lf 131951865004060) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023577) (lf 14966161468) (lf 66524816023577) (lf 66524816023577)) (lf 136905372803241) (lf 3383707)) (node (node (lf 10537361547) (lf 1135043456814514296) (lf 10537361547) (lf 10537361547)) (node (lf 1468220762757849094) (lf 882780298319200264) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 13872528070710125199416) (lf 981891932828155950)) (node (node (lf 4362346513) (lf 1080981572138221646) (lf 4362346513) (lf 4362346513)) (node (lf 1089988771729391762) (lf 828752495416639524) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1958111) (lf 5756068777307456864272)))) (node (node (node (node (lf 1138823) (lf 927833891879370768) (lf 1138823) (lf 1138823)) (node (lf 11342749829) (lf 8265123247394833252438) (lf 11342749829) (lf 11342749829)) (node (lf 16577650899) (lf 8117513238520078680100) (lf 16577650899) (lf 16577650899)) (lf 9482761497348356702400)) (node (node (lf 13624369291) (lf 1080977170467766296) (lf 13624369291) (lf 13624369291)) (node (lf 168228903346194) (lf 882810541331480612) (lf 168228903346194) (lf 168228903346194)) (node (lf 1843297) (lf 8117477227315245695044) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 10182981046450943836164) (lf 1135002774884286510) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9150449853405433495704) (lf 1098987168514957382) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040911023) (lf 878301993096364056)) (node (node (lf 86322065875085) (lf 9150512902146787754038) (lf 86322065875085) (lf 86322065875085)) (node (lf 181425458995210) (lf 1044912086612508684) (lf 181425458995210) (lf 181425458995210)) (lf 16846315739) (lf 1008913531397734458))) (node (node (node (lf 4630683653) (lf 864770298930003984) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1004379691844468744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033349713947) (lf 9003001993354556440618) (lf 50033349713947) (lf 50033349713947)) (lf 3326229)) (node (node (lf 1155205) (lf 1117024659184746520) (lf 1155205) (lf 1155205)) (node (lf 12416491669) (lf 1004410480183771174) (lf 12416491669) (lf 12416491669)) (node (lf 1990819) (lf 1044943972449714246) (lf 1990819) (lf 1990819)) (lf 3391835)) (node (node (lf 12282159239) (lf 105564391243840) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 1099000918718709842) (lf 68723570860061) (lf 68723570860061)) (lf 16309182643) (lf 878307490923020316)) (node (node (lf 778273) (lf 8043744288718243676218) (lf 778273) (lf 778273)) (node (lf 14765555852) (lf 828743702544842772) (lf 14765555852) (lf 14765555852)) (lf 139105067245789) (lf 131955221356622))) (node (node (node (lf 11208302727) (lf 1117024658647875600) (lf 11208302727) (lf 11208302727)) (node (lf 163831125205002) (lf 1004423672310235144) (lf 163831125205002) (lf 163831125205002)) (node (lf 1810525) (lf 8117450199120411656248) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 1187857) (lf 8264979100320919928860) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 122607492759602) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638257831) (lf 1099005860212736104) (lf 15638257831) (lf 15638257831)) (lf 3449251)) (node (node (lf 10268876937) (lf 1008923975550238806) (lf 10268876937) (lf 10268876937)) (node (lf 140750441922720) (lf 6789140484234552836104) (lf 140750441922720) (lf 140750441922720)) (lf 16712130743) (lf 119859855032410)) (node (node (lf 1826967) (lf 1080987068756918336) (lf 1826967) (lf 1826967)) (node (lf 1513262256791076880) (lf 7748542319452104507412) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2105595) (lf 1008926176385433690))) (node (node (node (lf 92919001325701) (lf 1116985076766146584) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 1044957718492545036) (lf 1433647) (lf 1433647)) (node (lf 14832853149) (lf 1098986069003108412) (lf 14832853149) (lf 14832853149)) (lf 3506491)) (node (node (lf 5570207763) (lf 8265123215508996046876) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 107758515519556) (lf 12416639129) (lf 12416639129)) (lf 16040943819) (lf 878285499884830736)) (node (node (lf 14698111123) (lf 1080966176827719726) (lf 14698111123) (lf 14698111123)) (node (lf 15503843527) (lf 882780301003620360) (lf 15503843527) (lf 15503843527)) (lf 141303956283625) (lf 1135014320159031342)) (node (node (lf 10805813393) (lf 1080983771161509966) (lf 10805813393) (lf 10805813393)) (node (lf 64327672045651) (lf 9002839860469435924516) (lf 64327672045651) (lf 64327672045651)) (lf 8658067577) (lf 8264825971336519286800)))) (node (node (node (node (lf 1204363) (lf 1008898685172187152) (lf 1204363) (lf 1204363)) (node (lf 161631833481222) (lf 1080987070233313366) (lf 161631833481222) (lf 161631833481222)) (node (lf 16711950551) (lf 9003001990056021557284) (lf 16711950551) (lf 16711950551)) (lf 3293443)) (node (node (lf 15944059559941) (lf 131951596568600) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550824083) (lf 105014366961700) (lf 12550824083) (lf 12550824083)) (node (lf 106390194929471084095471648) (lf 107759387934788) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359055)) (node (node (lf 10268876933) (lf 100066833104950) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232299) (lf 1044957722653294666) (lf 67624059232299) (lf 67624059232299)) (lf 140753663541480) (lf 107212584943640)) (node (node (lf 121506840682645) (lf 1080981570527608886) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772377291) (lf 738671708118220820) (lf 15772377291) (lf 15772377291)) (lf 16846119099) (lf 927848738507571264))) (node (node (node (lf 10000375941) (lf 9298023783451228373008) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160359) (lf 860285394489851912) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510733439179) (lf 9002956961756329164850) (lf 121510733439179) (lf 121510733439179)) (lf 3375389)) (node (node (lf 5301739535) (lf 837761900137103388) (lf 5301739535) (lf 5301739535)) (node (lf 101167016476820) (lf 1098983323579875366) (lf 101167016476820) (lf 101167016476820)) (node (lf 958569) (lf 9003002010946742485066) (lf 958569) (lf 958569)) (lf 3375457)) (node (node (lf 1253401) (lf 1116998271979421760) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 1099000919389798492) (lf 516151) (lf 516151)) (lf 68727597867093) (lf 981891931620196380)) (node (node (lf 778263) (lf 9298276008120105762874) (lf 778263) (lf 778263)) (node (lf 100949364644900102929465358) (lf 990873288056471572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153060609606975708) (lf 119859854393428))) (node (node (node (lf 11208417415) (lf 8043483061248158040088) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 1098953083654496264) (lf 12550758539) (lf 12550758539)) (node (lf 68725718605909) (lf 101162318168120) (lf 68725718605909) (lf 68725718605909)) (lf 3309867)) (node (node (lf 44531361882121) (lf 8265006121918684200988) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 122607895183416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870068535266164902) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 1008926174573494362) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663171) (lf 738665112927502344) (lf 1663171) (lf 1663171)) (lf 16577781943) (lf 136352529449080)) (node (node (lf 1318945) (lf 1135039060378615872) (lf 1318945) (lf 1318945)) (node (lf 50033618231379) (lf 1098959680724140052) (lf 50033618231379) (lf 50033618231379)) (lf 2105535) (lf 131956429316192))) (node (node (node (lf 11342651529) (lf 7600878297068635340824) (lf 11342651529) (lf 11342651529)) (node (lf 91277957943849737030778894) (lf 122605479100436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 139103322218653) (lf 134148203872316) (lf 139103322218653) (lf 139103322218653)) (lf 3408193)) (node (node (lf 12013707411) (lf 1117024659453181980) (lf 12013707411) (lf 12013707411)) (node (lf 101717107875993) (lf 1004423676336767044) (lf 101717107875993) (lf 101717107875993)) (lf 15772246187) (lf 878307490117713936)) (node (node (lf 8043618171440365453450) (lf 1080977171944161326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1098953083654602760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17249018089) (lf 107214598209590)) (node (node (lf 15100813465) (lf 1117024662808625230) (lf 15100813465) (lf 15100813465)) (node (lf 64327135158293) (lf 1044925280483246116) (lf 64327135158293) (lf 64327135158293)) (lf 8658034753) (lf 6862891436130552741904)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080959577744588816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 1080987070501748826) (lf 100616656707719) (lf 100616656707719)) (node (lf 16711868569) (lf 7748515307749944885286) (lf 16711868569) (lf 16711868569)) (lf 3260681)) (node (node (lf 10537246859) (lf 8265105198911463276568) (lf 10537246859) (lf 10537246859)) (node (lf 133603213598867) (lf 105014367191076) (lf 133603213598867) (lf 133603213598867)) (node (lf 17248821409) (lf 9002956971651933814852) (lf 17248821409) (lf 17248821409)) (lf 3162451)) (node (node (lf 3691192343) (lf 1116992774421282870) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 127550328922192) (lf 102816351084699) (lf 102816351084699)) (lf 17181843688) (lf 1008913529116033048)) (node (node (lf 8117288054694580748428) (lf 1117024661198012470) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713357) (lf 7231871355800711905300) (lf 13624713357) (lf 13624713357)) (lf 68727732019261) (lf 1008913531800387648))) (node (node (node (lf 13221666949) (lf 1008885487811330064) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 882780300131205128) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510733373595) (lf 891813885987225656) (lf 121510733373595) (lf 121510733373595)) (lf 3522845)) (node (node (lf 11745239183) (lf 981877088213221404) (lf 11745239183) (lf 11745239183)) (node (lf 134152365310100) (lf 105014769451050) (lf 134152365310100) (lf 134152365310100)) (node (lf 892997) (lf 1044956066809086032) (lf 892997) (lf 892997)) (lf 3514795)) (node (node (lf 10330428900450345598996) (lf 131955221135438) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 134153237332076) (lf 1564855) (lf 1564855)) (lf 16980582645) (lf 1135014318951071772)) (node (node (lf 1319055) (lf 9150512907644345892928) (lf 1319055) (lf 1319055)) (node (lf 131405532684431) (lf 7305793440084505690132) (lf 131405532684431) (lf 131405532684431)) (lf 1056891) (lf 136352529055828))) (node (node (node (lf 13745036271623) (lf 783718704340123672) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167055019) (lf 1004403881369075724) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332555767837) (lf 9003002001051137835064) (lf 53332555767837) (lf 53332555767837)) (lf 3227955)) (node (node (lf 720655664502898824) (lf 8265069172313467502620) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 12818448444) (lf 1515577) (lf 1515577)) (lf 16712016103) (lf 3441021)) (node (node (lf 3959660571) (lf 1117015864165466208) (lf 3959660571) (lf 3959660571)) (node (lf 1613957) (lf 828737103596027912) (lf 1613957) (lf 1613957)) (lf 13872528070710259515496) (lf 878307492130979886)) (node (node (lf 6509830173) (lf 1008919572671791182) (lf 6509830173) (lf 6509830173)) (node (lf 120410953375891) (lf 1098959680724369428) (lf 120410953375891) (lf 120410953375891)) (lf 2056383) (lf 1135030264486920288))) (node (node (node (lf 5033517067) (lf 8043618169236979400728) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 1044957719029415956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794719) (lf 1098999263142838332) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 12013756563) (lf 837765199477293102) (lf 12013756563) (lf 12013756563)) (node (lf 12953526425) (lf 107764958199876) (lf 12953526425) (lf 12953526425)) (lf 7449731119) (lf 981891930814890000)) (node (node (lf 51129237020685) (lf 1080987067548958766) (lf 51129237020685) (lf 51129237020685)) (node (lf 1908933) (lf 738667310071709708) (lf 1908933) (lf 1908933)) (lf 2056315) (lf 131954483052598)) (node (node (lf 8265006124671490523280) (lf 131955757334612) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 64327135043605) (lf 8117450188125295378468) (lf 64327135043605) (lf 64327135043605)) (lf 17249050849) (lf 8043483056850111528976))))) (node (node (node (node (node (lf 1138821) (lf 819747500822282256) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1135030259721961556) (lf 1351717) (lf 1351717)) (node (lf 12618104422856248672278) (lf 945846087204864036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17248952545)) (node (node (lf 11476787339) (lf 1080969473886257176) (lf 11476787339) (lf 11476787339)) (node (lf 20401471504) (lf 860285396368900132) (lf 20401471504) (lf 20401471504)) (node (lf 1827035) (lf 8117459212916736180292) (lf 1827035) (lf 1827035)) (lf 3227975)) (node (node (lf 46731190542357) (lf 1008901985317683246) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288604825) (lf 108858027147334) (lf 106115288604825) (lf 106115288604825)) (lf 16040943823) (lf 878287699444989976)) (node (node (lf 85837127663781805736280076) (lf 8265006136212335362102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 181425459019851) (lf 9002893890470824935436) (lf 181425459019851) (lf 181425459019851)) (lf 16980599019) (lf 107214866645050))) (node (node (node (lf 1409392645) (lf 1080966174814453776) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 1135039062526099552) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 136354475983000) (lf 882798990016872490) (lf 136354475983000) (lf 136354475983000)) (lf 3178773)) (node (node (lf 1187981) (lf 1080987066072563736) (lf 1187981) (lf 1187981)) (node (lf 12013838485) (lf 860285396503117862) (lf 12013838485) (lf 12013838485)) (node (lf 1990891) (lf 1098986069003436100) (lf 1990891) (lf 1990891)) (lf 3490135)) (node (node (lf 12282175639) (lf 1116994973444538426) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 1044957723190165586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577880275) (lf 878297595318222876)) (node (node (lf 270363) (lf 9150449853951027707962) (lf 270363) (lf 270363)) (node (lf 13557596300) (lf 7231952420594004721684) (lf 13557596300) (lf 13557596300)) (lf 114852675792889672658419804) (lf 963883583041880142))) (node (node (node (lf 4765048839) (lf 8265123208911926280208) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962452104) (lf 105012487913480) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9224371956933029675162) (lf 1098979471933276216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522847)) (node (node (lf 13892706439) (lf 1080959578549895196) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 882810542271004722) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040927463) (lf 1098993765584830546) (lf 16040927463) (lf 16040927463)) (lf 3375481)) (node (node (lf 12416393367) (lf 136350717116500) (lf 12416393367) (lf 12416393367)) (node (lf 106115624272032) (lf 630578718649188360) (lf 106115624272032) (lf 106115624272032)) (lf 7986667575) (lf 113262785265742)) (node (node (lf 1564827) (lf 8265105220901695832128) (lf 1564827) (lf 1564827)) (node (lf 8781650092016033906830) (lf 9002893894868871446548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007711) (lf 131955758227542))) (node (node (node (lf 10268778631) (lf 981877087944785944) (lf 10268778631) (lf 10268778631)) (node (lf 11409850508) (lf 76972189941772) (lf 11409850508) (lf 11409850508)) (node (lf 139103322218715) (lf 945863679390810172) (lf 139103322218715) (lf 139103322218715)) (lf 3178809)) (node (node (lf 1204243) (lf 1134992876326518812) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331224) (lf 134155384815676) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 16175145129) (lf 3408255)) (node (node (lf 12550643867) (lf 6863008546213539004462) (lf 12550643867) (lf 12550643867)) (node (lf 179225630400518) (lf 74772159889416) (lf 179225630400518) (lf 179225630400518)) (lf 136905775554793) (lf 1008913530592428078)) (node (node (lf 6509830161) (lf 9150548944137946316878) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970752647314) (lf 7231952429390097743908) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1958079) (lf 756688309945827344)))) (node (node (node (node (lf 1204359) (lf 92368641097744) (lf 1204359) (lf 1204359)) (node (lf 1351813) (lf 1080983771698380886) (lf 1351813) (lf 1351813)) (node (lf 14430134423) (lf 9002956954059747770404) (lf 14430134423) (lf 14430134423)) (lf 3162371)) (node (node (lf 13624500363) (lf 9150512885654113337368) (lf 13624500363) (lf 13624500363)) (node (lf 12550856883) (lf 1004410480049553444) (lf 12550856883) (lf 12550856883)) (node (lf 12987084341976450695248) (lf 9002920942854914785348) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3195211)) (node (node (lf 10268876947) (lf 837769597523804214) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 111057050402890) (lf 1531963) (lf 1531963)) (lf 16040714415) (lf 878304192119652376)) (node (node (lf 121506572230805) (lf 131953609834550) (lf 121506572230805) (lf 121506572230805)) (node (lf 14698537163) (lf 9003056020057410568204) (lf 14698537163) (lf 14698537163)) (lf 16846315707) (lf 131954483085370))) (node (node (node (lf 9463472261) (lf 8265006115321614434320) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 860268901815189512) (lf 101716168335525) (lf 101716168335525)) (node (lf 104575551798932480008470554) (lf 1098971775352274986) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3375385)) (node (node (lf 1286285) (lf 1135039057694261272) (lf 1286285) (lf 1286285)) (node (lf 16443187365) (lf 1044957720237375526) (lf 16443187365) (lf 16443187365)) (node (lf 1597603) (lf 1098989367538090058) (lf 1597603) (lf 1597603)) (lf 3490139)) (node (node (lf 14429642887) (lf 963875884648546368) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 1044956066809110620) (lf 68723839311901) (lf 68723839311901)) (lf 9224480056519836713138) (lf 927848736091652124)) (node (node (lf 221207) (lf 8265105217603160948794) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 9002839851673342902292) (lf 1695823) (lf 1695823)) (lf 141304224719069) (lf 1117005970372755534))) (node (node (node (lf 13355786375) (lf 1135039057157390352) (lf 13355786375) (lf 13355786375)) (node (lf 12550791339) (lf 1044957718224109576) (lf 12550791339) (lf 12550791339)) (node (lf 53332555817045) (lf 882806689282687032) (lf 53332555817045) (lf 53332555817045)) (lf 3162407)) (node (node (lf 1140973581) (lf 1080966175619760156) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 882810542673657912) (lf 135801968418983) (lf 135801968418983)) (lf 16040911015) (lf 3506553)) (node (node (lf 12416393365) (lf 131955758006358) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620231119008) (lf 738665109706276872) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577880279) (lf 123158389915744)) (node (node (lf 1564815) (lf 9150593972437638709312) (lf 1564815) (lf 1564815)) (node (lf 184723389923344) (lf 9002920916466635718676) (lf 184723389923344) (lf 184723389923344)) (lf 2105591) (lf 131956026663002))) (node (node (node (lf 11342520453) (lf 1134999475275661336) (lf 11342520453) (lf 11342520453)) (node (lf 3154468903) (lf 122604942622732) (lf 3154468903) (lf 3154468903)) (node (lf 139103053766813) (lf 115454224498748) (lf 139103053766813) (lf 139103053766813)) (lf 3522875)) (node (node (lf 5570453523) (lf 9298140883638609985564) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 945863686705791044) (lf 16711622839) (lf 16711622839)) (lf 16040943787) (lf 878287698908119056)) (node (node (lf 12550627467) (lf 9150422825756193669166) (lf 12550627467) (lf 12550627467)) (node (lf 13893165191) (lf 1098953083654373384) (lf 13893165191) (lf 13893165191)) (lf 17249018101) (lf 878304194132918326)) (node (node (lf 12953329821) (lf 9298140911126400680014) (lf 12953329821) (lf 12953329821)) (node (lf 51132995624981) (lf 882795691481989156) (lf 51132995624981) (lf 51132995624981)) (lf 8658067553) (lf 1080947483116503056)))) (node (node (node (node (lf 1597579) (lf 131952670801936) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 9150593984532266614870) (lf 100617059377319) (lf 100617059377319)) (node (lf 15101255833) (lf 1044925280752042020) (lf 15101255833) (lf 15101255833)) (lf 3318163)) (node (node (lf 9887580933094851559428) (lf 1116976278525345816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308986035) (lf 945860936114782244) (lf 16308986035) (lf 16308986035)) (node (lf 12987084341976450596896) (lf 1098986069003206724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178833)) (node (node (lf 10537312389) (lf 963870387090407478) (lf 10537312389) (lf 10537312389)) (node (lf 94902964506261946789871642) (lf 122609103372362) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16175186152) (lf 963859940656201752)) (node (node (lf 121506840682637) (lf 8265123229802647207990) (lf 121506840682637) (lf 121506840682637)) (node (lf 14698504331) (lf 7748371182666264117268) (lf 14698504331) (lf 14698504331)) (lf 9298289549712696230074) (lf 107215269298240))) (node (node (node (lf 11074117765) (lf 927820693713305616) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 860288693024784392) (lf 128104447402121) (lf 128104447402121)) (node (lf 138003542139091) (lf 9003056040948131495986) (lf 138003542139091) (lf 138003542139091)) (lf 3391773)) (node (node (lf 5301985295) (lf 864783497901375516) (lf 5301985295) (lf 5301985295)) (node (lf 134152768077988) (lf 1099000915765919782) (lf 134152768077988) (lf 134152768077988)) (node (lf 860229) (lf 1044946171472969802) (lf 860229) (lf 860229)) (lf 3408225)) (node (node (lf 31337759301653) (lf 1135012670488936512) (lf 31337759301653) (lf 31337759301653)) (node (lf 516143) (lf 127556167499880) (lf 516143) (lf 516143)) (lf 8121131093) (lf 1008913529384468508)) (node (node (lf 86441664369572614215221262) (lf 7896134310629814681664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929432590) (lf 1044916484390223892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754468946140) (lf 123156241842260))) (node (node (node (lf 13356032135) (lf 8264843990133075312664) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 1004384090159480844) (lf 15772115115) (lf 15772115115)) (node (lf 51133398294557) (lf 945857084065988664) (lf 51133398294557) (lf 51133398294557)) (lf 3359023)) (node (node (lf 5435957261) (lf 1080969474154692636) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1004418177973239864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1908841) (lf 3375485)) (node (node (lf 1269787) (lf 131956026441818) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 7231925392399170682888) (lf 1728707) (lf 1728707)) (lf 16577650871) (lf 138551552704636)) (node (node (lf 2214830105) (lf 9298276011418640646208) (lf 2214830105) (lf 2214830105)) (node (lf 50033483997203) (lf 9002956945263654748180) (lf 50033483997203) (lf 50033483997203)) (lf 2056439) (lf 1117015863829921888))) (node (node (node (lf 6198790635083801870468) (lf 819738700702728216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218744414351) (lf 882810540257738772) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353181) (lf 1098993765584617532) (lf 16980353181) (lf 16980353181)) (lf 3440961)) (node (node (lf 14161191059) (lf 1135039057962696732) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297257) (lf 1044942878508122180) (lf 136901614297257) (lf 136901614297257)) (lf 1126030764498567338) (lf 927848735286345744)) (node (node (lf 1286173) (lf 131953072963630) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 7231790286609372577804) (lf 1630405) (lf 1630405)) (lf 17249018041) (lf 963877534855512118)) (node (node (lf 12953329809) (lf 1135039061318139982) (lf 12953329809) (lf 12953329809)) (node (lf 64327672045637) (lf 90167201726500) (lf 64327672045637) (lf 64327672045637)) (lf 8657838145) (lf 7084252365015470014480)))) (node (node (node (node (lf 872488965) (lf 7084369458605781860368) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 9150593986731289870426) (lf 127005875314855) (lf 127005875314855)) (node (lf 2040033) (lf 7231925411090868355114) (lf 2040033) (lf 2040033)) (lf 3293449)) (node (node (lf 10537246859) (lf 1080981568514342936) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 122606553235492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1153045214564941984) (lf 990899677409542212) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424597)) (node (node (lf 5838675991) (lf 1135007172930797622) (lf 5838675991) (lf 5838675991)) (node (lf 855786745484361882) (lf 127558314950736) (lf 855786745484361882) (lf 855786745484361882)) (lf 16577896691) (lf 131954482806808)) (node (node (lf 990879889489084564) (lf 1135039059707527222) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14832722061) (lf 7748380189865518874644) (lf 14832722061) (lf 14832722061)) (lf 68727329366109) (lf 131954483134528))) (node (node (node (lf 7231862348606289805445) (lf 131951059697680) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828755251310133384) (lf 1004410478170505224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410684874907) (lf 909828284765143096) (lf 120410684874907) (lf 120410684874907)) (lf 3359007)) (node (node (lf 13892722831) (lf 1008898685977493532) (lf 13892722831) (lf 13892722831)) (node (lf 134152767963284) (lf 882810541734133802) (lf 134152767963284) (lf 134152767963284)) (node (lf 892965) (lf 120953527566416) (lf 892965) (lf 892965)) (lf 3539297)) (node (node (lf 10330428900450345598984) (lf 1117005968560816206) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564847) (lf 134148204101727) (lf 1564847) (lf 1564847)) (lf 138555110105330) (lf 107214062026798)) (node (node (lf 1564833) (lf 131954280923200) (lf 1564833) (lf 1564833)) (node (lf 1071978770998051014) (lf 7453367392674450538516) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1056887) (lf 138551552344148))) (node (node (node (lf 1188959098322862084) (lf 819747501359153176) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913991695749628042) (lf 122604942229516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057693) (lf 1098979471933669432) (lf 68725987057693) (lf 68725987057693)) (lf 3359031)) (node (node (lf 79724123619464) (lf 1080977170736201756) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558553) (lf 6375997500) (lf 35737953558553) (lf 35737953558553)) (lf 136904835915945) (lf 3506557)) (node (node (lf 6107144219) (lf 1135030262674980960) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 8560117987306438590472) (lf 1630279) (lf 1630279)) (lf 13872528070710259515448) (lf 927848737299611694)) (node (node (lf 2214797329) (lf 131955220447310) (lf 2214797329) (lf 2214797329)) (node (lf 133605092909203) (lf 747687703466000420) (lf 133605092909203) (lf 133605092909203)) (lf 2023663) (lf 136355549569144))) (node (node (node (lf 9597722763) (lf 7600923333064909127704) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 122605479493652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778331) (lf 127550597431356) (lf 778331) (lf 778331)) (lf 3178821)) (node (node (lf 14161240211) (lf 864786797241565230) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 122608700719172) (lf 16711688377) (lf 16711688377)) (lf 16175194347) (lf 1008913528579162128)) (node (node (lf 51131384569877) (lf 1117024660661141550) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613961) (lf 828739301277106188) (lf 1613961) (lf 1613961)) (lf 8389615707) (lf 1116999922186387510)) (node (node (lf 1351843) (lf 1008926169741606996) (lf 1351843) (lf 1351843)) (node (lf 12544308438262509879364) (lf 8560172045895129923620) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249050817) (lf 8264843985735028801552))))) (node (node (node (node (node (lf 1204357) (lf 837761899331797008) (lf 1204357) (lf 1204357)) (node (lf 19596091396) (lf 136355548954708) (lf 19596091396) (lf 19596091396)) (node (lf 12618104422856248573974) (lf 990882084149657636) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17248952513)) (node (node (lf 13624270987) (lf 7896134288639582126104) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 860288694903832612) (lf 1466419) (lf 1466419)) (node (lf 1827031) (lf 9002902928456405270596) (lf 1827031) (lf 1827031)) (lf 3260743)) (node (node (lf 10182728842672787832836) (lf 131953073651758) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184553) (lf 1044957722384859206) (lf 136902151184553) (lf 136902151184553)) (lf 16040943791) (lf 107213659242520)) (node (node (lf 85837127663780156267462668) (lf 1080969475899523126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1486237360290619402) (lf 1098955282677628940) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16980599003) (lf 963877535123947578))) (node (node (node (lf 4630618117) (lf 9297996761853464100880) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 1135043461646352504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794139) (lf 9002893906963499352106) (lf 1794139) (lf 1794139)) (lf 3277077)) (node (node (lf 10537246853) (lf 9150593950447406153752) (lf 10537246853) (lf 10537246853)) (node (lf 16443138213) (lf 860288695038050342) (lf 16443138213) (lf 16443138213)) (node (lf 1925315) (lf 1098987168514834502) (lf 1925315) (lf 1925315)) (lf 3539287)) (node (node (lf 12282159251) (lf 1135009371954053178) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 122609640243282) (lf 35738222026781) (lf 35738222026781)) (lf 16577880243) (lf 878301993364799516)) (node (node (lf 270359) (lf 131953878270010) (lf 270359) (lf 270359)) (node (lf 14765605004) (lf 7748461254658811691028) (lf 14765605004) (lf 14765605004)) (lf 114852675792889672658288700) (lf 981897981551394894))) (node (node (node (lf 9597689991) (lf 1080983767000760336) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 122604673957896) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029609626) (lf 882806687403638840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195173)) (node (node (lf 13892968591) (lf 1080963976596471836) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730988573316399126) (lf 105015306485810) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577798375) (lf 1044956067077619804) (lf 16577798375) (lf 16577798375)) (lf 3408249)) (node (node (lf 88520954912905) (lf 138549740404820) (lf 88520954912905) (lf 88520954912905)) (node (lf 140750441922744) (lf 7231754255613330292744) (lf 140750441922744) (lf 140750441922744)) (lf 16712130803) (lf 13087604820)) (node (node (lf 1826971) (lf 1080981571198697536) (lf 1826971) (lf 1826971)) (node (lf 53331750412305) (lf 7748524305053594992660) (lf 53331750412305) (lf 53331750412305)) (lf 974943) (lf 1117010368419266646))) (node (node (node (lf 11342520455) (lf 1008898685709058072) (lf 11342520455) (lf 11342520455)) (node (lf 1392780) (lf 1004418175020449804) (lf 1392780) (lf 1392780)) (node (lf 123709890977949) (lf 990899676335603772) (lf 123709890977949) (lf 123709890977949)) (lf 3359035)) (node (node (lf 1543675923) (lf 8043744272225569259548) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 891820484734795844) (lf 12953526455) (lf 12953526455)) (lf 16712016041) (lf 3506559)) (node (node (lf 14698127515) (lf 1080963977804431406) (lf 14698127515) (lf 14698127515)) (node (lf 179226167271430) (lf 74774038937608) (lf 179226167271430) (lf 179226167271430)) (lf 16712130793) (lf 131954482987054)) (node (node (lf 6510092321) (lf 9298122896727891165262) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 828752496758816804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9445859000902036996286) (lf 6715299469142098378768)))) (node (node (node (node (lf 1335431) (lf 963862688898400272) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9150566962934502342742) (lf 1368103) (lf 1368103)) (node (lf 9076798001593970114710) (lf 8560280132286187012132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 7453250302387237781643) (lf 981868287690965016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 891817740586237988) (lf 12282388627) (lf 12282388627)) (node (lf 12986944728738600452128) (lf 945863679390908484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244363)) (node (node (lf 10537312403) (lf 864791195288076342) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 122609103142986) (lf 33539064487979) (lf 33539064487979)) (lf 8855513644349823500462) (lf 878307490654584856)) (node (node (lf 121506572230797) (lf 1116992771199762486) (lf 121506572230797) (lf 121506572230797)) (node (lf 15772278987) (lf 738671706776043540) (lf 15772278987) (lf 15772278987)) (lf 16846250203) (lf 1116999922454822970))) (node (node (node (lf 10000343173) (lf 1080969473349386256) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 860277697908342792) (lf 92919941079177) (lf 92919941079177)) (node (lf 104576584825608357357961242) (lf 828760191998033970) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424537)) (node (node (lf 1171471) (lf 783718704608559132) (lf 1171471) (lf 1171471)) (node (lf 16443187349) (lf 105014501408806) (lf 16443187349) (lf 16443187349)) (node (lf 1089999768120737954) (lf 8117513259410799607882) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3277149)) (node (node (lf 14429905047) (lf 1008911880922333248) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1044957723861254236) (lf 532543) (lf 532543)) (lf 2007157) (lf 107212853379100)) (node (node (lf 221199) (lf 9298167921729048674362) (lf 221199) (lf 221199)) (node (lf 44535523139655) (lf 882786895388966932) (lf 44535523139655) (lf 44535523139655)) (lf 1153060609606975708) (lf 1135020368882270286))) (node (node (node (lf 11208351879) (lf 756690509505986584) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 105012488142856) (lf 11745452171) (lf 11745452171)) (node (lf 68725987057755) (lf 9002893914660080746552) (lf 68725987057755) (lf 68725987057755)) (lf 3309863)) (node (node (lf 5435957263) (lf 9150422815860589019164) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 1004410481391730744) (lf 135801968320663) (lf 135801968320663)) (lf 16577781927) (lf 3539321)) (node (node (lf 12416458905) (lf 1117010366607327318) (lf 12416458905) (lf 12416458905)) (node (lf 1614019) (lf 7231862342004387381256) (lf 1614019) (lf 1614019)) (lf 16577880247) (lf 16107724968)) (node (node (lf 1826959) (lf 9298167925027583557696) (lf 1826959) (lf 1826959)) (node (lf 184724396580880) (lf 945837291111841812) (lf 184724396580880) (lf 184724396580880)) (lf 2105583) (lf 1117012567442522202))) (node (node (node (lf 10268844169) (lf 6862972505321892069400) (lf 10268844169) (lf 10268844169)) (node (lf 3154436111) (lf 860277698713649172) (lf 3154436111) (lf 3154436111)) (node (lf 16980386013) (lf 120952453726268) (lf 16980386013) (lf 16980386013)) (lf 3350935)) (node (node (lf 10134659219) (lf 1080987066340999196) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 1004418178778546244) (lf 106115288719529) (lf 106115288719529)) (lf 16846250187) (lf 878297594512916496)) (node (node (lf 14698111115) (lf 1080969475362652206) (lf 14698111115) (lf 14698111115)) (node (lf 15503909063) (lf 1044909887589253128) (lf 15503909063) (lf 15503909063)) (lf 16712114409) (lf 878307492667850806)) (node (node (lf 15100813469) (lf 9150593980134220103758) (lf 15100813469) (lf 15100813469)) (node (lf 64327135158341) (lf 90165322678308) (lf 64327135158341) (lf 64327135158341)) (lf 8658067521) (lf 9150269686876188377104)))) (node (node (node (node (lf 1335443) (lf 1116985076229275664) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 9298167937122211463254) (lf 96218610196615) (lf 96218610196615)) (node (lf 2040023) (lf 9003056033251550101540) (lf 2040023) (lf 2040023)) (lf 3178761)) (node (node (lf 1206973497100812292) (lf 1134990677303263256) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16308920467) (lf 1044940127917113380) (lf 16308920467) (lf 16308920467)) (node (lf 17248821469) (lf 8117513256112264724548) (lf 17248821469) (lf 17248821469)) (lf 3211601)) (node (node (lf 702645114753925252) (lf 1008906383364194358) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 120959097602128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17181843694) (lf 963877532842246168)) (node (node (lf 121506572181645) (lf 1080987068085829686) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 8117306064141126238228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2072701) (lf 963877535526600768))) (node (node (node (lf 13221601413) (lf 7896134284241535614992) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 105012487749640) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510733439131) (lf 1098976173398786098) (lf 121510733439131) (lf 121510733439131)) (lf 3440925)) (node (node (lf 9731956875) (lf 92369446404124) (lf 9731956875) (lf 9731956875)) (node (lf 134152768077972) (lf 860285396771553322) (lf 134152768077972) (lf 134152768077972)) (node (lf 860197) (lf 115455969345616) (lf 860197) (lf 860197)) (lf 3440993)) (node (node (lf 31337759285257) (lf 113260972638286) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 127558314983528) (lf 1581247) (lf 1581247)) (lf 16712114419) (lf 131954482839580)) (node (node (lf 1319067) (lf 8265069192104676802624) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 81371108704276) (lf 131405532717255) (lf 131405532717255)) (lf 139105000128732) (lf 123158389325908))) (node (node (node (lf 7305658333200028598407) (lf 1080949682676662296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 1004392886252634124) (lf 15771984011) (lf 15771984011)) (node (lf 68725718605853) (lf 9002956965054864048184) (lf 68725718605853) (lf 68725718605853)) (lf 3244337)) (node (node (lf 5435957257) (lf 9150449837458353291292) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 1044957721445335096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136905372803303) (lf 3391869)) (node (node (lf 1946378259) (lf 1117012565630582874) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 828737102253850632) (lf 1613893) (lf 1613893)) (lf 9150697582724241866934) (lf 878301994572759086)) (node (node (lf 2214830097) (lf 963883575726997582) (lf 2214830097) (lf 2214830097)) (node (lf 1522263958689046546) (lf 1044916484659019796) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 2056431) (lf 1117015865977405536))) (node (node (node (lf 2885787659) (lf 8264961083723387158552) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 1004410478975811604) (lf 131403384971431) (lf 131403384971431)) (node (lf 1135030266232520860) (lf 1044956066809086012) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3506497)) (node (node (lf 12013723795) (lf 9298275991627431346204) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 1044942872669577284) (lf 136901614297241) (lf 136901614297241)) (lf 24428642413) (lf 107212048072720)) (node (node (lf 51131384569883) (lf 1080981569990737966) (lf 51131384569883) (lf 51131384569883)) (node (lf 1908935) (lf 7748299120674179547148) (lf 1908935) (lf 1908935)) (lf 16712016057) (lf 981891933365026870)) (node (node (lf 15100813457) (lf 981902372551442516) (lf 15100813457) (lf 15100813457)) (node (lf 51132995510293) (lf 882795692287361060) (lf 51132995510293) (lf 51132995510293)) (lf 17249050873) (lf 702640712344371216)))) (node (node (node (node (lf 1409359877) (lf 1080963975791165456) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 9298167939321234718810) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843353) (lf 7748434245155675324458) (lf 1843353) (lf 1843353)) (lf 3178765)) (node (node (lf 1155211) (lf 8265123213309972791320) (lf 1155211) (lf 1155211)) (node (lf 12416606373) (lf 1098983323445657636) (lf 12416606373) (lf 12416606373)) (node (lf 1925351) (lf 9003002007648207601732) (lf 1925351) (lf 1925351)) (lf 3359063)) (node (node (lf 5838921751) (lf 864793394311331898) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 12818677840) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16846332147) (lf 1116999920173121560)) (node (node (lf 990879889489084556) (lf 864793388674187322) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14832672909) (lf 9002776801278559600660) (lf 14832672909) (lf 14832672909)) (lf 68727329366077) (lf 1116999922857476160))) (node (node (node (lf 1105927) (lf 1134986279256752144) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 891817738707189768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 138003407855771) (lf 945857082320977976) (lf 138003407855771) (lf 138003407855771)) (lf 3408159)) (node (node (lf 11745222795) (lf 131952670900252) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 105014769614890) (lf 1499191) (lf 1499191)) (node (lf 958533) (lf 1098999263142838352) (lf 958533) (lf 958533)) (lf 3309933)) (node (node (lf 10330428900450345582600) (lf 117659019165780) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1581121) (lf 134155384815724) (lf 1581121) (lf 1581121)) (lf 2023543) (lf 107214598897718)) (node (node (lf 1826977) (lf 1116998268757901376) (lf 1826977) (lf 1826977)) (node (lf 999912930287337614) (lf 882786896194338836) (lf 999912930287337614) (lf 999912930287337614)) (lf 1056863) (lf 981902379597906006))) (node (node (node (lf 1188963496369373188) (lf 864783497632940056) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11476967565) (lf 882810539720867852) (lf 11476967565) (lf 11476967565)) (node (lf 68725718556701) (lf 891820483057057852) (lf 68725718556701) (lf 68725718556701)) (lf 3424567)) (node (node (lf 87970662170764) (lf 981870486714220572) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023607) (lf 122610311200828) (lf 66524816023607) (lf 66524816023607)) (lf 15638257833) (lf 3539325)) (node (node (lf 6107389979) (lf 136355549347960) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 828737105475076104) (lf 47834057990151) (lf 47834057990151)) (lf 13872496543863466164280) (lf 107214061338670)) (node (node (lf 4362346521) (lf 8043744299713359953998) (lf 4362346521) (lf 4362346521)) (node (lf 1089990970954113218) (lf 7231925407792333471780) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2023647) (lf 138554572824700))) (node (node (node (lf 10403029131) (lf 864774696976515096) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 1099000914557960212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778327) (lf 1099005860212703292) (lf 778327) (lf 778327)) (lf 3342661)) (node (node (lf 14161436819) (lf 927837192024866862) (lf 14161436819) (lf 14161436819)) (node (lf 12416524441) (lf 1098986074036666436) (lf 12416524441) (lf 12416524441)) (lf 16175194343) (lf 131954482741264)) (node (node (lf 51131384569869) (lf 1135039059170656302) (lf 51131384569869) (lf 51131384569869)) (node (lf 1908873) (lf 828739302619283468) (lf 1908873) (lf 1908873)) (lf 8389615675) (lf 1135014320695902262)) (node (node (lf 1368227) (lf 131956025802836) (lf 1368227) (lf 1368227)) (node (lf 12544308438262509879316) (lf 882795694166409252) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17249018097) (lf 1080949682139791376))))))
set_option maxRecDepth 524288 in
private def p23675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124a162c33305890b1e19982c684e70cd4139467b865e33321a1c32f068510b623e842c886311f421843b389020eca320c67b0c8119e633d86788cdb19ec33646638cf6198a0dac6bb036918e635d86388d5b1aec35646318d7618c2000c6b10001188e35886228d3b1b2c34e46a38d961a8a360c6d90dad1aae36c86aa8c871b8c32146138dc6184a354c6e30d511a7e371869e8d271b8c34946678dc6199a32ec6e30cb91abe36086ae8d331b0c34c468f8d861a3a32bc6c30cad1a5e36986968c1b1b44306469b8da21a6a2e4c6e90b911b8637285c88c8b1b9c2e446438dc217220dac6430369190632281b48c7b19040da46138c7a06d2000c613000118363068000862b0cc418a431786620c5a18cc331063110be23e842e880711fc201440588fe1012203c47f080d0ed624083b49adf11ec248448d88f61232247c47b091d359e0f38d6697f70ce45fd4567890a159a6a3c22f1a8d0d2619b83489a7307fc69c4d4d84023532605c3391815349e0518d269a830d546a04d6985f634a268ac1f51a290f9e29583e699fb0cc467e4ce5867a3392671c33919c5337e2368cde84fb0cf413e43c589120f12220c48508810e5e1a98396877f12241df43bd89120ef21e1c48907850b4e19d82d285af0cec16b42d986760b621efc35507bd0c9619c8324863f0ce418f431d86720c72114c1ff045108960ff8224845707fc11543e186aa0f82111c1ff0445103e243840e85a30cec16842d586760b5214ec20305390976100825c86e70d441b943e586aa0f921a3c337068d0d1619b834499b7140466d4449890a1122222c4850889110e2428442888f1214223449d890612726a5c3511add0bde17b8d689a6f0d5469b44ad895a352a689c1ed1a2533ce19d8cf2859307fc1644d7f809e089a6bec13b1af71adc317c6cb0c5d35e613d80c3017601d231fc63f03691a9635d86a48cbf1b2c32f4d778a06144a6bac24d063935ce0b281989ae3013c6b682269adf015426883729adb030c05f801a9ad7128c00882269ad30cec2a5812505a9359e23d85f50921306e2fa845b020a354c6828d64973b13fc28843e386aa0f8a5cdcb9b173a0fec60d4b9b87e60fbc5cd4d6583b20c9c6b1c15b030535862f8847f1aba0f4c35486ab0dc61b6435986a10922069c2024d5f8be2116c6a981db0d7a060c31dc67b0c7535760af858107a610ba5fdc589063d2e5e5cb8bf917220fb45fd449588f6125227fc4ff09fa12ba6adc33b024a0b426acc1db08b6355e23d85f10922156c6aac6b70d931b2c3644d5388f6076c22d849090bb354c42f82df10b9354e17182e1121d354638382e30e8527264de89c707a627226a7c4cb09d10f8e29583e29a8b35144354c7582c6026c0cc4b2b8bf216c253fca7f16560fc45814bb9977231d41f88c6a87c703fc1f14d4d86a613cc2574d4b89460044114432186720c826a4c1b70382054a6a3c031009601d26a2c93305ba246a6a1c1bf0396054a6a0c0f507c934fe004801100e900be01781171a7b003403a4d3b890e120c2124d39809608a269bc485090e0f7a69ac4cf099a179a699c24d063d34c60f481529a5f0d5407a83e2981716241904b9798162e541f48b9698170fdc1f88c0a99f717e467d43498bfa0d22696c35507c51876358861c990f321c64683af192934ae0ff84cb044934a619b81f10691349e0f584751a450c8e19c83229a4b0ce42c483229a4705940cf4d2183d6028406f4281867a0a0268fc33703da0d125a1c27d0cdf142c28384ae8cb7035406b8b428497196c03d824a8c531ac4314462b8cde18aa2cac49f0942165266ec4d119b9347619b860903f20d2268dc609093934662fe85b49a2f18240fc834a9a2b02ec06f4d138bfa0d2a688c5ef0685343e0fa834a9a1b0d44244848706e5196603d824881c71b4432c40dd81c606ec06e4d0b9a16130425e8ca49a172ffc25c8c009a13342464984bf1985342625c84bb19290f9e07f83e685870ccc161405186a2014406383728533006c091829905a9195637186549a0f06f40e680da9a0b1ad431ac6d90c69340e2c28583095d089e0ff822699bb07fc66e434d866e0d321e0c489018e0f02680c6770d731aec35c4cff80661a4400d4cfd8b02057c18b4cfb89fa179a0d1c4850672164c2f341a1834206dc0d14cf9808a0d9a67bc05d0c8f191c30cc6d30c3133d6281851699e7155409782d499e3076c0da84910c7a1b8c35946278d82189a677c1b50d561b6431f45658aca15ac2f34ced823a150409e856119d718c435d86cc99d3140428b4ce7837606e414085dd05ad339628182808ae7197437186c48acf161c222451b8ace15cc2f342c9899608cc16480530451145628a85cf0a35338e2c8831e99c312bc287851f0bcd1a4607880ef03a10f0628683c084ff0cf413f45b9891214341e245b78b6e172c2dc468b824a0bac0a9468989120f02341c6b10d111a06368868a8c1f183c34046118c221a0a32dc3890c2b1854329427b867a09ea30ac6150d211936368864c8ca3196c3618650825b04a4096801a824704ac093801a8243048c090801a86970cdc1a54cdf8b0e059c2224cdd80aa08a266dc485071a0f0266cc5d30b9605941904cd78f3a33563b382830dfd334e027805303a133461168268999f12ac254806700da006a666c1e70685) (q (ReplayFast.packedGroup 6 0x8c454f833b14b20cf4695823105522a14544833b14b20cf46958235046228bc5578a8f04662a1c19c85e5039a06f419b834107862a4c07080d7104620a418783af15063a3c5484a95894a0972537c33b067a34ac11a823304622abc5478a2f14de008c09b8e990c36189c752810907e22a5455382b29d4b03a40758a85154e2a52751c07700f22af47478ae895a3035c5684ea1845e3a0a74fce9f096e12d45454e9f95ea130c54b4e9d823a38fc74dcceb02753a66021805e9a5f14846974e8786720cec19e8223044a00347434e9780863a5609b805e9d27020412e4e91893e08aa747c339067a3a36279808d04b93a2e35286449d13008400f8a6e9bc337843304e8789420a72742c481016a06d23f3c7e705be1fa2000c0010c952abe19d833d1503134402a822a94b3296454084bd155d369e03d838a95671984318813a9553148429e4aa786720cec552c0ff0a560a72551c0911b4d29c64e882e1130d29662ed83390ba6082452c825f15462abc5548a71154e0ab414f8ab30b622a942cf830f124d29c652c8aa90412097c5518339066e0d0453882a7154a0c3c48f4a7195520d0455785db0ba60cdc7428ab294b308247438e8915522a9c5388a59037a071419b81790682066445a4e899d0e29c452c81bd038a0ab4554819902f208245598aa90bb6174c55785b10b3e230a743caa905562a9c1a08aa905622acc10485db0ba60cdc5578e858b62167c49a436780860d9a1ebc0ed07ad35062908d409d070cec19e8e818096088a73fc3310afe190a73ec1bb038638ba73dc65d0ce139e610081ff04f90f761ee840e9cef181c6db4e75852e040429082b89c3b006c6b68e1c9ce700a41034e7184fe0a041288219095d37ae05a8dea9cdf17342ee8512810f021c03e83a49cdb028c0f5819e9cd707c41a24e6986ba399e26a83809ccb05c42c984449abb17b46ae40b9816e02e400d4e6383e6367e2fd8d9e9cc3056c72fc57f062d39762378e5c8d9707e43654e5d8bf616d272dc55305b139662a2811f0589393e1838e4e9caf11740c24e55823a15042024e53850e14bc15d4e5188ba251a727c6030699198e33186bc9c9b048c00d828f05a9392e14983209a2b029468a4cff8102080467f4e4988ae11545024d8b9b1635ba71ec2e11c79391e170811b0a860b12722c1db08b614cc6ab41a78a8238fc36686b90d4a12540d384049c8704bc2074859889e2162720c1e1027938fe2a0855c9c7b046c71e40f981fa03e40e84e3d8be2370e0f08dc29c770bec0a94e05818a14047024e3982ce0e4c2234a238b96145a4f9ca2310960f1c4f94e378a1a031c1e14e358b0210c2719c0c3043e0a02718c041042538a62868e289c4338840c14d23815a348a717c0ad033135766b78d5d0b4d38b66b682809c570d541a984429c53031c1404395872a05bc2234e25871a3892713c16b03a138962e585cf088e388e0e186889c2f0bbc1a685cd0b9e385a710c6390cd5387e317863c9b5336a42d34e1d849e09fa70dc15d085d38660e184468ca7085413e827b0bba194a70bc2150502194e0e482d68c5318a43294e15849a35c60638d709c27016410784d5048538462c882550645149e19c85269c1f0da41de4e0d9a3601d26cbc5871b2d382e1b683be827f076c082813f1aa538260b38467033d381e0b883209c0b0db41e14e03820a0602700c6ab0d6937fe31c86769bfb181467a4dfb8bf233d26fcc4d500b20e026fbcdd5049a0d2c0db81bb1ba137d62eb8dae9be7181c6874dcf82b6373a0b1c16102c6006a6e7c32b1b9d37c608d813c827f35ec09f4def8b9a17542da4ded8a9a179a6f5c4fb0765149e2c683210a4e179a6f4c1ed1bcf181c1a54de58b9e0a026f1c6771bc31ae424a4ddf815a099a6eec5910645376e2c384650b6934961268daf038634926ecc15b064e06126dac32b1b69375e22e85ed0925375612685cb0b9e0c8c0e18dae9ba711bc2da4dd19b5e175c1914dcf8afe0c626e6c6051aa1372e360867288e717ec2394dc988e207bc3654dc7815e06bc6c74dc582ce365a6e1c4951af604f26e0c059041e09026dfc5fb08de361a6cac46f0bf636526dec1c902a536161a18d85027936ee09182d6876b02d41da4db98b2611226dbc1f1060a0d32203c545023e101a6dac57f08ba17b435a86c10b5136ce09282d49b6302ec6d7c24d04fd18fe31a863e9b5b139428a4dab872e0e926d4c63b0dbd10c60af84309b4f091c1324da5824a0b5a6d1c4f90a2d3686265822688e707bc239849c9b3f11bc24e4d9d82ce111a6cdc1c301b536660ae84570afa10c26cbc38d088d36560fc849c9b270e341e04d5183de35426c8c1050305363e18c824704fd363605e80de9b1734140c24d899a02124a6c3c1f70939361631886769b0705746c0c57d07a610ba6bac50304fd35c6286827e9ac315f42174d5d8d821ad26a8c4710939351632186b29a6707b41a64d1b808e01240e84d11836a191267dc501078533c6005807499cf17b4666c45d1add2d0e33686bc8b53169c25c85a885330cec14c485d88f633c23a9c5411ac11ba619e8b428dcf07fc6b844918be21242372c3391ae91b8e23e8d5c8db3161467d424b80f6092a36bcd510ea51b4e19e8d328da321746a246cb8906346a361c32f1a211aee30385168d6306f4673449388f6) (ReplayFast.packedGroup 6 0x121452880d901a2203c40883d31019186643d8a5101a2228430c487b8ba2177c11b814b10f5278e41c88a9153a27661588b3e930702440e78487037e121458780df01aa211a454c4b1020d228e2d88476842301041084847907a211c1e988429143121c2448043008222765848d4b156120e608384b114f920de25a81068ff712d453b47f9875e034c41b467f875e27621b2c2a505562b0a085c359021619fa083c365020e2be45538b25039e06fc244837d06ea293458e8b070ff22cbc1cf839914d6036c58980d3075e20dc41a47f9820e2be41b28375160e2c745708aa7164a17642e8844b0ff20e6c59b85b51626168c1d788388ff3112c0838af9163a0d941be8a4d15c22a9c59281cf090e06fc0e3848514d6067c06d80d302fe1fe43fd83d30fed041e08384c31531041e1b2810716762272083c36509862a641568365020e072c2e881bf0bbe2b5c4508ac905aa0ac453d8ae1069a04dc5268341130624ac160822f155922861538364913b0ac453d4839890a12244f6842907362c4a41bc487090a122441b83d31071225e0f085f11ade35542b048918d4618f243dc5791a75041e59b810715a118461d789ea820f041c1b2cb3909722cda083cb1f020e2c4c1be8a4d06ea2c7458383af008621ec346861106c921ee58e810716260dd458383af070a29bc2148a6b073e2cba083c487090a041c592848910f60e5c00983e090f7041c59284a51a6d041e0838a6b166e0e6c56845af890612144728a0108a22812083c1070b5e29ec0888b3711222cbc43d889d090a2b842d1817f11ca0f4c476487b90f6224608385af14f6224444b85d90ba20ac42d8489191222a6244bc483090a2b1a448c4bd166d223e24284891103023427983968b5f2cdc2d784bb15f2040c04881cf037e071c1be8a4d07322cbc0cd8b1d01b60fb4312c0d30fed16be0bc8ae0820f22740838b250bc61744242851111260f4c45041078b5e2abc53d810714d60e7c4478b3b15f1041e2428d37094a122424383e100260e5c58984a1001a34345838aaf14f6148459c80e5090616bc440859708ee05d40128079020e18943068043097e278c526488f8bc617442888892910316bc2f185d10912220453d8b1d0a22224c59d8af907322c4c44583af06ea2c1a440c89d090a2abc592888111460f4c44b48819a7614ec2ec85d10b61214e2bc84248b5f22045978483090a21ec42985af037e071c157819c9103220453d8b39165e21ec5578ae1164a16841f5889691032cbc241848510f6214c0df81c70206067243dc5d90ba216d22d7c5d90ba221ec2d78b2f090622445978483090a223a43dcb2f0906121443d888110a7214c454889f08ba228a454c45108ae22a2440c483090e220243dcb2f0bb217442418487037e071c570834d033a0aa4190887b110314ec212487b890a2b6c440887b0652228a447c89f114611644474adb8906224656d88a908a6224256dc44f089a225a4f1c37d15f1227644e85e30ba214444f14ac7822211da4f1cb1d0906121c4f18ac71425278e2438489162e278c56d83c710852cee1fd83f116722c7e5538b2495b7073c0df8ada962f120c2438a1295b701bc06d4ac7958e2cbc1cf8b3715a312ec57c4ac7958e121c22689fa958f121c2428a0c957f178c2e88518913b178c2e88519090e2272557c487090a18aa553c5211a6d18ae07a83e0821718ac0854a9f91ca237e22788de9537164c0b88322861307c4184834c952f07fc0fe823e90b311ec22c8533092235542ae485390a6216442a42f385e60b5a549c0f91a592a460db8d9a951f01141084a878266109204bc079012d2a160b3844894df01e41c44a598aaa390a129c25302da0c72527c5f3148b0d0c367855c946b28d455e4a419d0a191251fc82914611b3e33c86ce946328c45454a3584da00a2519c4a50a7928c625d8a9a933f0cac4cf4a2d841224d2514ca29097e12e457d4a29905228a425d8b3b09760a9c54d4a2995160a9c57f4829898628ba353c2e105c6260a323c0430c8d192e20b853c849719043538e54805300a425b824a8c8f0ebc1b24029849600a425e8b348c430824323461d8c3a008c00e8a5e8c3b28e40138a288497092c104861c8c33186404b461d953600a42588a968497187419c833d14b20cec112849f0446002c12e8e83005217942e9824b146218840528513157e191e06b88148497092c310ca59067a0cec19c8225093e088c005825d04cd092e52c8e871d0600a455785e50ba602942898621147e28e45198a3707360c3c5228a41075e092a310c621102a035c56346218672188456c830f124518862ed83390ba60e7c2da881501ae2c7c56d8b17061e168c4d846198c42186402e461d86ae00a452c861d1d423a7a30eca5906ae00a455783808053296419d833d1a5608c4119882900522a1c1bd8a6f151500a64148a5906760cf46958235046200a426182070c3a0dec53a461d94b220a419d833d1a56191c25e8231046a00a4265822b007e192c527861d1d29191e19d833d1a5608cc11a8a35150a191c739402980523a245164a898a4234b2542c33b067a34ac1188e89099608ac01f823315a20172414c829098220a452c833b067a34ac11884bf06f62a2a414c37b1052296419d833d1a5608c4541ca8b145f12f457d482989860cec52c833d1a56))) (q (ReplayFast.packedGroup 6 0xd5429584ae85df0bbc70b82150d6136765818e3d1c2629a26cdc2f9068d365e14882d49b1f0b7c5344d8988c611026c2c2911b651fee0f081051afa354a2b1c20103fe1fea2afc5630b7a157a6c1c3290afe35a629985a69a8b01cc1224d438192074269cc1db0fe934de22481c1081d34360f0811b167d3416107823e9a030cb455a4cf987a632e266fc105030d11b62368d9c8d8f1b1c2ae4b7b9d3615725a8c5f109292cfe6be848e96770a346794b39823e101259bcdc11c792cce02c8240965f046c08e8914964f34146b74a8f809a0efa327c64f151d2c962f684591add2c8e17182dd13352c7e22e832d14dd2c76174823e962f046c6e14b15851a302a589c11b05852c46223844102d634b2587c5f51b1219ea363c6c10d8d2c0e0f08b029613046c09d4b0788ca111a581cde11c8d2be6348813095df150c170856095cb387c09d4ae38b46167c62d4ae182e205a41f24adf8be204f609e8ceb0ab92b6e09782d695af076419686c2834b1aac3394189873a0efa0c3c187034a0622568c1ad03052b2622e8a211a0a0622563cd4b00a209ea561ca07137a0b7c4c64ac192620b7c48c4abf8cba396255ac5f315592ac60298228955f21a449882dd12312ab60ef8d84955701541134aa18d9e0d0a53bc5f303be29da4dcc9b9078e272a54fc1df15330d0c36785609527047408d899294ff078453ec54310b129ee2a1811b1a2129e65bd80d116a11a0e2f881e10929193e327868319f129b60f38a6c94ef391c73d834294e735f424a4a6f9ace340433d4a6d8bea378c33d4a6b8b023512179c21505e529a62a1856094cf059419047fb817609ea108c2770a1d0176011804104221fec02e41eb83d60662531caa71525297673c8e1c94af19bc7384a238bae288a14cc4a9053121662f5885894ab076c72b471583b61c52528c4511c9129360f88e3a949711546c1449188f61242524c60706991f8e09587e285e7049417943dd8a9a0f72523c32b1cc1290e2c48e5c947b11ac71c4a2b83de3822510c1db1bad28562348d96940b11ac6e2467b8bea19ea4f6c0bd19f527ae2fe8d6893c7121466f49d9836e070c06f4983889a359a453c4c5098e179a161c543058522861268a9a90a7059c22248478bba175c29684fe906b162c0b383d908d611123fcc4eb072d1f8e10d82d68e2f077c09d471588a235ba33fc7150e2e12ba313c1d903c6077c3f1462588f611fc50a461b8a0a12ba30cc463071a389424e81b70376111c2eb86888c23148c29e4511890a389a184c603061112260fb80de845f1624146832103820b42116c1550386363a111c1db0305066e0ed818482f707646ec40eb85be0b7445340db8be238fa00ec4b5003a12c457e401d89620074111837d01d62a9c591822d020622740e781bf038e08bc06d8489075e14441cc819b14da05ec59845118bc6174426a8a63162214644c14489891220d406984b714ad08be2428489073e0e6c5988b15108e19fa00ec89d154e121424484d5003a2afc2588b2314da0e7c1cd8b31162a211c308422386fa2a9c44e8485091213545248223003a28ac1cf839b157e292c5218a47075e10a44f5422386fa227411684d5157e291c0e78483037e12244ee8a03075e0f1c521883d0736036a075caa7039e120c0df848909aa0d94081822d01d60df41568d43157e224c1118a49148e038430c89dd078e280a111c4d506ca04dc56a8ad3039e06fc07080d70c3103ae26a8365045a040c25a8aa7045e227457780eb044628f400f82ad159e04dc74b861b0c4e0422256ca9f11c10f9e34f86c487c3277450183c7107908be2588ab082f705ec312422d896e1fe426a822f095a08b454683fb154108b60818483090e12141f383e107f629fc1168ab487c3120c243848515562bbc116c22d07c234dc00684a111410f9e08181cb090e177c242851115560f9c57745118206072c24385df090a0fec53f8ab507cf0d541f38d3710a60b542508510895b08bc3fc8aa7096a2bba117c7f9020622741f883f3151a2aac5818e69044707f41e885e30396071c2ef8031009608bc15682a705aa04042568e1d04451fe61be87f8939312c452847f98ff22272429c5d10906121c2ef8d4310a51fe625884b3167e073c0df8aa713922cc41cf839914da29445938b151646036c3fc49c9954e0fb4593489d8962121c244889c914308a4175883985da1092288c22f1a71036606d851101b11fee326861686cb041c1b2883911420e7c3fd48a1856220e41b2819710f717642e88483090a228a41cc01d14aa0aac52d85e30ba206fc1a68513155e299c243848513920d0452e43658bb217442da883906ca0ac443d8b3f1666168c572487b90f616742d08ae290f72cc42cf8ade86cb20e400e85e30bb217440df81c70a26228443d8a6904be0d2c56f8ac10646274c4d88341061e0d92450c485144121ee2418a25089a2822423cb1508522c9a41cca7914fa007452a85e30bb2073c2e881bf04be029453985b504fe144c1a585a31023274c4bf8283109903660698618803b22a400e810714fa2a7425989d8803b007444782050122099200ec107096e0072013c4b7020d007606c801d004e22a457e837d14a118662438485108d036641c88a913c614bc54e8b1500f22abc59380910c3203641be83a481b302440e78487037e) (q (ReplayFast.packedGroup 6 0x1d94141879a82ef0ca419687f280ff210c03f85990b9e36dc0bb841f109101fe05681770b3201fc2e78d9b14d22122282c65d137906260ef81d50fe901fe2e78599157e062403f85cf1b36335c69b809f015625dc16d82e90a09197614189748a0b261c2a18ecd05063b8203fc5cf1b36173c2cc8177157e06244248cd70bba082403f8d370a0a39a4174881f02360b6c104884d19ae3b9470f80590cb9141610482630a0a02ac04f8cd70b9e0804749861b052a2c8c0db8169093a006c667839f06da0e0232ec7ff0cba20ba55fcd9b1db52a5e08b82b2932f079c24a482180e63aea0bbc84302ed1fbe123827282ef16640bb81890fde173c6db88208fdf0bfc0bbc5cf1b3605da03fc7ef00fd25de54b85dd04121f8c03f417782ee16640c488218bba2084104807f848a08fc025807e82ef02b41748abf09f216640c4897702ee0b6c66b8d37132e261e7718986957f0ba427c8599031225dc0bb82db1a6e335c40f89978a86046c10481e11d2a3a3c2978e1f00b22b7a0bbcd3716060ba416d848b0412265c55f80d702ed2c0e16d8ede957f17c459b8b0294e307842478ea5167d25de2e78d9b0b323b6c421c1890a2918c62eb8ec109fd131607f83e48313173c6cd8631083e08240c4863100e608f42cc84e519ae131426a85dd10921fbc1078cd71d9610647038ce11db617c442181e512ee29c446a854113a611746b786b70d92156c29989bc908717c44218541157e20cc4158e450fe9381e0888d30957f207c16f8abf1b1d29fe23b83a094e30a0c0f1896712fe381c4624631831216642ee84e519ae1fbc31848318bae177440ec28d1d620c82318c59909ca34dc76d8cd7041213146708831103a29fc53884c519c2274c2f581dd130e18c446a4a7f85060b8c4b3897f118a3a844ba481d898a08242728cd71062338469b881d14fe139469b82091d8920c62eb88309d8b335c26284d50bae3384426883103be207440f8edd0ffd381e1968dd38a860b7c54c4a698bae173c6e948319d8a29a2410ccd70fdf38ec04f80ab0fc51f9e3f787e7103b0b8c170881c8fdf20c43f782dd10410626272818894ff2074419882b1d421fd2287c1b70939062605682390b320bfc17482f91db6335c1bb82db098a338453f8411098a335c0c48ec50a1d06262e78e070546098c0408b23036e070c0c4849c9dcb17cc4174e078a0a175c2ee826304023a4c30d8e07052a14b431582ba94ff34dc4248edf1d9a0a0c53f4ce18bca175c2f185cf0bba098c2d882010a72186c2768ce09dbf3b7c4174ee38506259a770c96f118a25fc36789749dbf213458f87fe94d3098c1008e9314ce12ba318c11b09aa29a43668631027604144de4edd8a860cb454c49c792ee210a424cedd109125de4bb8283138d3b764e5828312f53b6e42589d1050625f269bc8850fda0a0c4384d01821e066258ec5d70bba34da32ec32d155918f674382df0e1518b63cf82dd0ef916660388eb884df082458e41779d9e265c08d8177139623bc6808a2482ef046c2a1833308f607847208adf0c5a18bc32e86430d6e391c6b7859913a623d44bf8ab504de05dc31e4ed9851a094a76bc20904d136360fb8d8c9d8f022476349cf8be60d0a4d0c8d313420cac4e74ed581ea045a769cb1f1159387e2f285d70bc6173c120826303fe387a4cbc987133a231c58f89969da302f41df4ecf8be217cc4e54ecd93a623544c38ea113792a662f98a989647175c1908ec694e32c8c5384a9f8be62a7a74bc2971d2d33de0108cf7040d3b2e029807e932715042a189929d93079c0ed81e110a11f8e3f18e4c9d8f13b412e4ec589da098a761c9d311aa0cac4d14ec18a722caa75fc88303aa234a75ec20103fa099275dc20905fe091275cc0a501b93ade133832104b92b260ed8ac880ff17942eb85e30b9e3ada03ec07f00fa07421b9c38108320dca75bcd3504553a0e0908e8300353ad608f8ea69d670a346058eb183820b52757c013022d3ab61708ea09c4f041422f85ed1c4d36760dc8d9c9d570dfc28a4ea985c63982738ce710c5929ae23d8a6b0e293a9e228815d10b92c9e1aa8e650fa1295622e8b2714a929fe4bd897f12ea29fc4b34ea58d6a06b431a81809d373a6c2b04ea18bd607540828e9f8a66397274cc37d07413a5e0dc81b70bae177429682af02013a5629c8e8f8bae173c2d84a67852a299a744c5390a59357e0828d5e96a30b845a84e878e1e0b843b742c38586198432e86b90c621b14248813b07f21572742c05902713a0e08681529b0b0bac6c24e7b87b214b2739c1e5078e1252367c1d9065a1b0c3678de29ce305743094e69894212942874ad183aa2b441a14e61820a077c196845f0d862b4633a86770c5e18e45684e5d8236150c5bd4e07852a381a72cc2d505a604ac1134d9d8392037a5a8c1e116a235542f88d9c9caf078442c4e4f820a2dea724c1651c870a341904e3f80e2090a71dc1ff04060b4a71ccd550abd389e0ea8d6f0d6e1ad4317863515a32b4409d4e1f9a6a13b42574e1d9cfe15fc1958e178daa169a370c47f149615f435586e09c271314274461b8a12186a704c2950641378e2f585330ab937862388d8699d707e4727471799d61c5a6e0c2e91b81376617c8d1c9baf085c02b4dc1842a370255fcabf0d89371601981169b830a4416946b18406) (ReplayFast.packedGroup 6 0x5ac00d43b983860ee422446979bfe0d0a1b3c36b0a120f0a1b1c38f095d07e6240847d08fe11ec1b181f906ce282c4f4869708120ef42808a1a8d2f0d8c0fc848108fa11ec1b389e908fe282c34b8465877a0efc2ee83cb8392103a1b3c36314a60d9c34c846507960ef41df85d703861122232c69906c61f541de83630d321f544f3846908c91f5652983cb06cd119634c846503f20d9c23d87d50a0211fc23d8a128fab0d541ec84170c361f5429987d893cf0ef41df85d71c31110e22084430bae388a34cc46503f20d9c240847f08f6278434c89f10a662bda38bc1711b711a660fc846506c6294c234847b090211b446d858708fe278422381b7083211fc23d848113c22224082841713de2b9c16d82e3069226da287c469088111960fc83630a1e11922b9caef0ae62b6a287c48108fa11ec4ed87b513fa1edc1b48371163a0f6430d446583f211fc23d89f883f310742088a5306ce11f423f841f08ca283c4fb88990a66284423985fb11ce041457382db05c6270c0fc834c88cb10441b1836708ca1864240847f0d3111962fd84650a1e2c1a1b8c3bd0d1210241b881c30b1611222c7cb1d0779162e2c5858f095d0d8e240847f08f61c5c1c68af113c20d8c20e89e486c70d8c5298a3b165a1c5c1c6847f15e2120423d89e10d9626d41b389e713ad28ee38b838d08fe2bc4240836308f6278436589b514a60d9c73189e5083e0dec4eb888714762c2a731c47f08f6120420e89e093cf11fc23d848113c214cc1fc89e71cc6221c585c2e315cd2bc65788717071a120423d841115ef105c4f74af18e2e0e341b183670822120423d89db0a6616dc4f84a3b87f60fe4578471786c61c5c2088a3a95cf171c0d581b30b7e3a6a51dc47d08f627f423e847b147628741b183670a6616dc50f4a61817a0f0a51dc363082e1c5e23f847d08f6282c36589c314a60d9c51d8a0f13ee11f423d847f1416171c0d985bf0a66284473184731132239c08282e30e2e158251dc47d08f611fc20e8a0a8d33275c4f2853313cd0f2e1ba8377097e2bda1b1cb0b14a6120423f847b07320e7457b8a6106ee0dfc5738a3b01a6010c1e5869906c52cf61708cf313292c2e25f8366960300147574a5389660d9a4fbc47d08fe27da34cc6990d091a5e240847d08fe11ec505836913d11a3634b868c8793003408b4387890211f41c34385890211f41c24361890211fc1b0438780f20e1a1b3cb3d1602120423f847b06fa0dd41e48a5316161a5430783669dfb0b8c5bd49df8822277a59ec4bb16793bee23a85b69df317f41a34b0f83ce2c3a760c5031d813bde3028501093a06ec1e14cd399a608aa710c15b1c42373a292c5290a4a179a77ac4cb04513bce28f851d0bcd3bc62be84530b493bbe08781151ad915262ff8cf48a8f15242a384ae9ddb082415e4eeb89ce0c0410482449a67180c17e8d3283ef0bec0fb4ee98a8215820fbc1f70c120d32773c4db1a053b961b48e369dc7241c40a828312613b86282883c9dbf39e400d8d6d00960a0273ac4a9095639d400d4d018a420f7a05cc1bb038602840f58d01022a02e276ec2fd068d3b362eb85cb0a253b2e26c8d029d9302b40d04ec7840a09a2762c2ad04c53b0627185ff0a310006000820691670ca44594e4b811a3a34725801a9d4322d449a832b123d268619488f49197232c4d04c0184ee3002744c5ed13a51d4e2268752842313b41084dc189863a225fcc19717f106260ee8188960f161c5834d978bfa366a6c2c54f1b2d2c4e2a78dc095b70b8458943b589f60ed2555c54f1b09299e2c68a6688db161c23645558aaa2b6a1eec4d1155504a609483dc947b163c51e48f786a62cfa2b1ceb906fa23dc75080a504ce27646058b3f06a6158c7464c578f8a1f341e987b896072c0c3374c018096315a5c1c3f317052e6647d88af064e23f25cacb9518022e625cac3ef07f62e52489c2df1225133626682249d7f09341914eb1851a2fea752ce1f12610846266821095a304145684ea18bae173c15385b0922f24bc48b82df12b509b603d838880bb09b402e4ba7974a2eb41f78ba69d2b0af45bf82b4936712dc66545638ac626ca744c4bb096a3052743c4b7097a130c6504c57899a089a606cc0d07f60fc462b4c0d989e0fcc6244c0187e230325fcc0331da92e465fc8b9107e63002722c3d3020a2f3a70fc923064e22fa560cac112bd364649788bd064e2482439c2df10e5131629584c490ef12ec685485590aa21da670c1fd0416006a4c0c2e11301261e1708e5c90ef3b2475f463d83be0b8c2a08a9881d703ac4c382e310ed18b631e862c999f05742288222999b175c2ee8e888c7b18f41718e86858f151432f82c696ff03cc08b4b5b8a7615e25a1c38d077d26be2e083188807150420148559d92077c0ec8854919726bc194832d119526be4d7832711e12cfe05283a4966f09340b283229607093414a8bfa95bf02942444abf849a098a534c0f50a5926ce2eb85cf0b6214e4337499994422d0c6e7498781d6266247bc0a504d118b6316871e919f23dc194832d119d23de47b8327136520ce0bb883292ef17942f184ed04ba3b1c04281d0908714cc22c8d5c904711bc1d5421396fe03445ad4045808a084a3fac45f1b211fce2f58ccc82ef05dc3fa832b104501fe03f8ed68cbb261c40f45998dfa)))) (q (q (ReplayFast.packedGroup 6 0x56c18a484584122afa420c09102f51fae199811b0c811f660e083208fab153c14882d88f6b0bf435043078c060c1c1a346bf8c063b72355c5f11d69188e31188608d43181c1a34699878e2882325c58d1c11188e6cd86071125187617383448b670be41a244358a5e16ca1efc43507bd18265d583f11899176e6068ba68b8f131452c45c587a639522dec0ed0515163e27185148adb137425745598baa0c8227bcaf903a1109e25d84b5097e332a1c5c49f09d10d0619e86050a06179a074c54b05a9026614782d0812f00a419c833b067a025c55e8a3514522b1404c8a8315b20c3c4b288fb058208e4566409994522b1404b8a35157a0ce42f285d3067a144c4b5830f15b1025e57d85db0ba60cf42ac8097145e2a2c56c809905622bfc2d8859f0412242a04cc339037a071419e8337033208245cc409795f6156452f8ea30bb6174c19b80970506034451c84bd15162b6407486bf0c46026453a82b115fe16c42cf8a2c813300940bc809881d32bec2ac8339097a2a2c56c81bd038a0cdc25c84b109ee2bfc57a8597056208ec0cc8ea0812f2bec04b84bd1515025e56c855914be2bec0de81c5066e12e42588aff15ea0a9c562809704760ac41568a7503322b340bc83411169025e19e83391d1a2ba42ac8a5f1d4600a451c861d0082025c30f86810c1a0e2c07680e9084e2bb46a08a748ab3097c541454783be078c3f544798a8e11e4083454796620dec25d8af288f312c4598446d88da2e8c1f78ba088db0fec1f88c3288cf11740ed8d5c888711344c18e010dc50eee0b381ef08ce06721dcc4551c350dc60dc834c83f316f42dd83d3080a10bc35586a0836739c409d41ab83b6362a00bc4810356005c23e837108fe277a05cc0b91a4106ae1b8801703f214bc2e38481035606cc2df847f08c61b2c208841d083e275c4da89e5110e0b8c7278b7b11b2040c0f7816703390dc600b848108f611fc4f0841708fe11ec240801713c20dc446d81f90b8e06ac0d985bf13de276c1dd852f0a46106444483b91c9d05be0b78698877711fc23d848113c214bc2e381ab036616fc20b841913b614f44f78889020a2dec17189391b2e26da1dcc2db05c233cc4c44371802e120423e847b13d211ac0fc8017090211f423d89e908fe27841b885c7035606cc2df8547083222241dc852f082e14f44f78587034234640818efd136d0ee62a3839b08da192a1b8c0ad075504f62ff85f90a79005e09e8371002e07e42b68e250b5a14f20d1c3b9084904f600b81a30c1204f41dd8411083e1f621b4c1f50689068e00b83bb027a11f423d847f14160b6c2e785cd06d210640d1889f098a2cf209ec3bb002e173c0fc852f0b8e11f40d581b30b7e11fc23d844314160da420c83c3113e02f409e80d71089110e23f80170c0a11f42088a0c8777005c1dd847d08fe11ec5058601141d0eee208801703f211f423d856d14390dc600b85cf0b9a07e429785230a420dc41dd86010bf618241dc85cd0b8e11f40d585bf08fe28444e18a0f0886291423f847d13860b6c3ec82df1b662642221c47d08fe0cb419488e719b226aa1e5c5a71b96273a1ddc37103f2148400b85cf0b9a11f423f847b14160ee61b481a286e307e429080170b9e172c1c683bd07721a220d1c3cb0785005e0fc83bb06e2148400b836908c9005e0d1801708fa11ec1c689fc86e30eec0d1801708f6110c23c87b50c360e341b8447986aa0d4c1a8858e8887068c23e801708f627f21ddc1a308fe11ec00b89f88347104400b861913ed005e1dd84430b8a11cc2ac83bb0346110c0fc852f08f2175c3ea849d0d9606dc0f988411c5611142908d2d002e186a420c5c708fa06ac0d985bf08fe1f6472788988fb311f423f89c305c6226223cc5c5088636540fc83bb088611e423f87d5093a361c0dd81bd0d120f0c1b583770a32271c7798d4d1ae11f562e2846f08851f0616f86ce8b8b110c6a884430776156422186190346110c1dd847d08fe28442e289c3083e226475689910c4b0b9c68e45c59d52107c44c455988fa11fc30c88e68a8f147c29088528887068c2ac81f908860eec23f847b08fa282c29e851f0a420e3422481c319b6284a221c47d08f611fc1dd8a0b03f211a423e847b08fe282c2c3838d1622148422141b182e2164c19041a38a8e11fc1dd847b0faa23a40d1889b0c4a07e429d8303142e06c41968d29138906c61dd85470c4a11ec23f87d511d207e429d8a1708be1f0c29b87c10c3611f4505852f0b8a06c40d585bf0b4e1b7431c838d030a1a2405e80d510811f562a3847b077611fc31287c10f8611f450587d503f1068e1dd85470c4a07e423f847b034623a43e087c308fa282c3eac5370c361f043e1838d140a0ef41b5858a834711fc23d87c10f8611f4505852f0b8a06c40d585bf0a7614dc50b861b0fb20cac4d681a31535151e1dd87d4834709542a381a28fab11f423f841d0c32283a1ddc3bb0faa104423e847b082e28723eac47b08fa1f541dd841106d202f4422841903f214bc2e3847d035606cc2df847b113e254c4ca82e101ae04f24a9ca59098a33cc174895287770eec1c68e0e8777105c2ee87d503920eec20781f90a42070c50a853c8fab1f541b48b4293e312ac29e47d988be36a43fa47d588fa11ec208841706d238dc1e1807f12a50d8e1a983628d33) (q (ReplayFast.packedGroup 6 0x143c3cc874302aa057439584751cd90dce354869f05ee1e8400887431562143c3cc82ef0eb61e4c05a8a9b0f360cd41a784a300de0dcc26a84230f2a1e7c57485f107a61d4c22684030f02355c693872b1d4e0d540d6842d075e12e465b4ab186a20d4c768476f86a20d5452c84190edd2a6e3a182f71b7e1e823a1c2ef19ae36b43a142f785ee2b143954a7581461caa523c0a307491bce08881988dc30d3c1a9847115dd0bde1a7835305ee075c59f86f285ef0bbc3ad833505ee1e7c57485eb153629d455e879b15ee1724370815b148e190455e879b15e61e5c08e8ab095ef11f424087990c321e4a370cabd0f362bdc0ea870f0dc210543cb46e185ee1e7c2f58a7505de1d6c19a8ae906aa0d4c3c087170dc21e6257bca9b06aa0d4c3c087170f32057417b879f0bd62ba4177875b066a29d423e85c9157a1e6c523864115e61e5c370c6e10f292bce1a8835514b210543b7c76f02361c3a54dc35306aa15fc54d4abd94ea0bdc3cf85eb15d20bbc3ad833506a60d5423d81db08ba35bc35986b90c8a39fc54d4a7585de1d6c1a8835309f213ec1de8792948f0bbc3ad835106a602c405a86f31da21e4a17bc41d0f3611740ed85ed05de00441a784a306a60d543ca8a750e2e1e040ad832b0afe35bc6ae86b30d6a199c31a8a470fea088c143870f02060fcc1fd82f706063124115876f05822e6a53ac795083a1e6c3cc8a71082e1e5a538c45d03b617b45258e011add275e1a8835314e9098610480a504c123de5798af70e752266038838085df0bbc3cec34f11ed158e2b18db085df1e7417788991bd21c8c3038d9a91331cdc68f82f90e9d1a6617c87068cd70bec68f42ef8f3a2b7c5bd844b14e219ac177877f146a1f7a177c0c70d321dc417787448d331a6468b88990ef20bbc3a6489983ae0f1c51089990d6a091c31a82670f6b024447446999bee1db417787408cd71a646fb8b7b03ae031c00884a306a60d5415f83330236345c3da866b0f061e2c24080b3078e2884359861302aa05743c484490b96175c6cd834b0452275a335c11b0666075c22580c702b60cac33587a90bda21740668a548cd7056c08d833303ae12040598613036a18cc33588e91132373a3dac1d70f5e1e443ed84810166056c1e387eb0d7a1a0c3ef87b50fc11a665bd80c70d3202cc4ed87108d332dec34c89db0e1628d438e4699818e27846fb869902b6276c38649e188f611fc24087a90e2210543d24699818e278435e89db0e221c8468b86990e35278619982bf1bee075c2548011094e128c1a883550cda190408c811f13c208a455e89db0e1a19fc6e7840f048e177413e4abd8e4210643e449e18952129c251835106aa276c33f89e1081d29260f882fb14911c6638c87170e1929c63ce8b070f3a3be416d89eb1bee2b7c2378b7b0896031c55e809117422bfc38e87b9020a29c25d0c1d70f521e2c38d87b7090202cc198815b173a18fe31f8e02973b0d441aa811b023a2e663bc8a590f852dee58386fe96871bc452c86f8967b06dc1a64b318be212320f6c1ed0c392cb63ee85f10fa52c760568268962307b41a445b383da16ca585c4a90d7e14f257bcaf70fb52c1e3038cf495ff0f1c3d54afb8e4e29643984af98b960d2a57bc4510fa12bd66da8a2095e72bcc22b845d0f952bce39a844f0e652bc6578845f08ba1eda578c72f08b21cd2577c0ad07512bb6126826695d30d441aa85430a821dbc52c87968f3b0d3c1a9879d07412b9e14682b4959b02441d2479d958a112c06387930de61e746fe879b078e07943958cf51bf617a43d084930d6a18d4566874295bf0d3c1a983a095b332442618c06959b11741a78353074a024447488450f012b160568abd869e0d4c1d24ab1883e1c3a287c35306aa161c2874a5f88d6297a063c50d018d2a6e3c0857d0e2e1e62063c35106a6031c1e2419d838206e40ce4a8b89c20e02541c35106a614041e24a758a020ef252fc1671c550e8e05683a28b730d441a980b1016616e2529c35106aa046c08e8a3a948b07a4088819c81d30a3407443a3869e0d4c1d14a3b8ee629643d845b98f4616e43af44d78942135c5ce4a398afa292c2f585330d52385a0b0c161021e06721f3c54105c639541f3855c8cc707843f9866315b528d617386a0945f3374714422d865215fc1164a2d83e2181c178834c943b0ca442143e58a4a0f920d5c45b0355286e0458396942f0a741594a15963e1fc2509c07d1a85284649989250652258a507c8e3137a280c58f8a08941b172c2964a0b886611da4d8cec31342233419689b093430c9c4d04a0592760f1c4ac49f98ffe0a0c46249f78376173c13f456788d2159a4f7c25104c527a629083e493cb3a1c6e08bff09622ff24f0c5cd1b35277e23b83aa93b70bec7354991894a26424ebc1bb0501271e30882b2938b00c410480749387026c58049b790120b7c40249b584d20204131487f84120ad2311c62310fd26b61ee8cdd1ae233cc6a5488b878e222a4d5c1251561265621984c4932309443744989845234ac027827e92a731ec1fd8c6692732aac17582f70a7a0ada47dc28d05ed0c161828e6a91d3056c195818491cf0b746f8419f815a067a46dc25f147d236625283e49157121c6f6489f915636b4435489b815a3b5a44cc2470122099a444c6050a2d221e05d8ade862b) (ReplayFast.packedGroup 6 0x422395c5eb0a623872392c32b0afe056c198834f06a613ec2e4863b159a0612380c6330dd7275c3dc46518c6610c4195848f0bd615fc0ad833103aa294c328875f0dd61e8c30c8ab101621bda30cc35106a60d5442e87b70c3211941de847f09f23442375c4811481194652981d5091e031c17787a305c629bc5d384810f6e19dc0da88870f4118fe3d18ab10ded18ce195848f02ea12a4145853d00320d3c00483550a6618cc08b8bb88c6712a4145853d091e18cc1a7832b0a660d545dc46338afe123c2f5832b0a66169c36e8639020635943cc428b8a1e0a2a246c5f305c62b42218c48f06a20d5439c428b85160f561a7835308de0e82145c48d051636b43a5428b891a123c14587bf0b0211f42fc830d06620d3c1a983a1074a112c23a809107aa17cc53a86331b46190a1eac2f7069e0d4c1d2809107421e7c22589d7014a29245d086fc85170c342478015094e0d3c1a9828b0e3e1cbc38a84510d6a18d41d2809102f60bbc17b86bb1d1e1a8412e8ec485170d3c1a9863f089a123c3a985f113ae160423e85f906620d441aa828b15d21cb43988a590e4e0f54177872509f6190c359849103c2106438243d58be2359c35b86b30d92190c6c784f90e550a2e226815f0b02123c38a86b30d6a199c3548635086210bc1ea86eb04d60bbc193817b19fa29bc18c807905be0924328828a8dd7113424787150d6a18d43a989d7069e0d4c38081db091e17c40af858108fa0cc439b8df30dd51cde24787150d7a076c0af847d0e6e1d743b080b30fd627ac3844737891e17c4198835106aa02c475381190e6e2d0c27d8a6b0a7e103c4f584248e6f1c5435e81db0be2057c23e83310a861fac53584fb13d61c42375c6f50dde2cfc4f580b509f629ec375448d891e0d441a98355165a1ee43e987cd0ea611343e28a590ef61e3c3d6848d0d6e1b2439b82ef0ece13ec23287aa8e6f150c16f8a6f0aba0c9c2978efb0e6d1eb61a8835306aa11943d58aff09f61bfc3b38419085a0bbc38e8c1b0e6d1e3e1a883550ea61f1452c877b0a86160423d844d066229ac32187370d6612440f2842d0dfd1da63cf8ade8eb70f4c59c47398a82150c51d471f88ea0e8a387c34f06a22262380c75b074919f627d8766891f1f743e387d70f760d4c1aa848f0e2e143c3c787e10bda2b7c23587391b6a354a247c34f06a60e843e387d70f761f3c22689d70f5a11ec1a88355179e11d439c81db02ba123c35986bd0cfa0bbc17b876913d60cd405a871f0e1e184a33ec79d0e0237ec33e448f8f8e123c3eb4bbb875e2eea247cd67091e0bdc1e38df30e0135061a78353159a06025e7c7c7095214f423b8bcf069e0d4c5234bcf86aa1f1c3eb89d70f5a1c041e38bcf19721f1c3eb89d70f5a1c041e3834f06aa12fc6474bcf93ae1eb43e387d7078e0d3c1a98bcf19b7065c1d24bcf93ae1eb43dd834f06a20d4c5e783f307e2321a5e7c7bb069e2efe5e983ef177d1f1e56f84630f9e10445e787c697770d3c1a88bc907de2eea5e7c7dd1b9a1ce43dd89d70f5a0f4c66d8bc7020a107c38f4bc786a20d4c1aa8bcb179e0ebc5e34cdb8fba373400c80090dad335e20a8116999717e428b4c918bfa36da539c1e114e52c4658882f6817b0d441a980bc8e2b17c438a4c7b85b63be2624cd7b092130ce35b865f0d661bb46198c490c2602cc058872d018e1c92624c15502be1ca46058b15050e2b6c3934c33865e0cd4177872497ff07540ee86ec95df0d441aa854115dd21061a983550c8639fc2be884097fb12a425384a306a20d542a085430cfe29643854b99851a0aca3acc35306aa190c73f857d0eb21c5c3b147bf86a20d542a08543173111fe23f847d0f7d2eae6fc8ab4974f0b8c56b47d9816602c43ec471986a60d5438c4ba385ce0a3415b4b9b85b60b843a5877710ff0a3443f4b7b8656358a5a1c35106aa1dc452c87a4967f0d441aa8b428efb0efc37a470f8fd60474387877c95f7399c2b04af786a20d5408e811b0d3d2bce2f8835106aa157406d8aef8a861a7a1d4c0a507511d861a883550eae29643b04ae986a20d542a0854315f5290627d8a40957b0d441aa8e9d1cba1efc52c877688cf119c6ae81e10e092a6e2fa85ef0fb529d639a817b0f1502f605e83c494ab0cbc19a82ef0ec921063e587170f151f663d480c70ec91e8605986f68f3f11d439a479b8e6a1e2c0f481111ae51e664ed82f68daf107c08b469b93ae1f7a33ec2830ed118363c387170f7d0f5e0e385e687130b6c6ad86d706bf152c169435985de1d7a076c0ed06b219f4340869b0c1a0e241af83d68f2f031c66b47958bda29523c9c603068d1e0611882288edf0a3416982d10baa1f623adc84105ed1d0e2ea85b08e571354289470f94b21f1a34fc77f14b21f2231fc4750741100e19983350ead0dce73b873c85ef2a6c3cd847b0e860bdc3d082ef0eb60cd41a7835315621e4c05a84030d3e10b439581db06e60e943cb809108321dbc3ca863f0e1d10b61a7847501460eaa1b9c69f06e61acc216469f85ee1e843a1850f0f322a6c3cd834f0896114453a83aa885b2a6c3cd842d0e1e047420182f70f42143c3cc8d6f03f21e52216c2f70f42143c3cc8a9b0f36108c3ca879f089a12421b9c7431562100c177875b0f2602d454d879b08f60cd41b98613023a1c3a201c2f70f42))) (q (ReplayFast.packedGroup 6 0x17ac00b835106a605742be872d0e0a2ba439883bd1caa13e4745424b86a210a4254853d06aa32a418883af15be0c4c00a848f06a61e4439d871708ee1f440ae824a88530c4c24785330e760d541a980150f221c5c3e8815d15be11dc08483fb07de0064004824b0dae2f1a125c73b002e0d441a983310f5e1f240638ed1077e1dac38180af066a075c20f872115ee092a1f5c0151a461e0a189c3a30212123c2258471062614cc1f783fb0fb60fac3908111178e06121f5caef06a20d540f08af709221adc31786a302761014170869e86270424254853d06260d5425d8cc4862711ac2388109062212a429e848f07e20c4c23683d308510c4e1a7835106a60ebc66d8bc882130c4c1f5846b07d60c4c18884a90a7a123c1a7835106aa15ec29987d10212320c1d78184821314cc225835106a60d541f983d30f9211940848bbb0f5d15ee254853d069e0d5464d831307d60d4c1a88c8708da0f4c2478471085310a44eb857a8853123c214857b8f5e2d0c3d287a904921064388442986a20d4c1aa842888db0d441a983550f4e275c214c46518ad0fae1d18313862212a429e848f069e0d441a9835506260fac23684290a661cec5938455192e32141e983af0f9211943d74429869e0d5464f8c9b08521ccc22f8b2688db12a429e8015091e0d3c3c887890a66114c64f43eb895214f400a848f069e0d441a983550e2e279c3c887830a66321a189c4a90a7a00542478019069e00241a983550626326c29987910e761c5c23b841f022e1c840828bc0862712a429e8015069e0d441a983550626321c1f5846788ee1c5c3c1844193ae1e321f5c34f095214f4189835306a2321c00a848f00320024231833108820f4c399841f022e0fac38c4441869e12a400c84a709460024398841f022e19fc1f5c10517890cc61a8835306aa1004232841516861ebc3968ead0e210c4e18884a90a7a0054247801900120d441a983550a660fcc3c887170fa211dc1e987c908ca10543d7811717750c46254853d002a123c00c834f00120d4c1aa83131912323429983eb07e61e441888bbd0e2e1f441e987c90212335c23b410986a20d5452c877f08e204443ed87210212078457b82e11af90c4e254853d06a60c64189835519620fa418883f1179a065c1a783a48493150c12443198a6a123a189c4a90a7a0064004835306aa0c4c19883f507de0fec188831917950cc618984a90a7a0064004835306aa32c41f483f106222f3418cc6d708ed0c4e254853d002a123c00c834f00120d441a983550e2e1e44394853308be32cc658846307e21e2c5e681db022e052c20c83810f0e13542a08d5686230d3c1a98355191632bc1f78cb28517162459540e78a860b7c2ae407786a20d543c38a590ed9005600a86e1002a123c07385eb00ee1cbc574828b05ee0ca420f870505c6077c5508de28517006400486d7083e01dc39784a9051614f4247834f06aa1c14312872705c2176c17c8722802b2b1403b848f01ce1cd439781f705de005418684a704ba0bdc29984a9051614f400c834f00120d541888c29184e0fc45cf89db022d0c4603b848f01ce1cd439781f705ee14cc578857f09520a2c29e830d00320d3c004835106aa276c08b842508ce2964187829d08da30c2124c2e11cad07e633e87aa83ef15fc0f38a1c81cf01dc145848f06a20d543de873b01ce29643e486e10fb61d4c52f87d081cf0a2c03b873b01ce060e3ed8dcd0fbd039e145877f00ee1cec073848f15de1ef4198847b0be207dc3e8844d0ea61f2408486b30c8607e43d780c7030507e622687530f92042435b86c909f61dac17782df0a6a2bca0fbc28b00ee297c39d418383ee1daa084c49103c2106439040e786a60d542bd8581150a1f4203bc4a9051614f4186848f00320054253835306aa056c03b87bd01ce04243ed85f103b635bc35986b50d7a18d433c81f90af616043e8844903820c6417782f704ba110414e83110306357c081872104922932188c34f06aa0c4c1888c1d18420fbc60f444180ee0a2c18c82f7091e04243ed81db0be21ef40738d6f0d661af433c81f90af60d4c1aa85810fa211240db861c8633123c145807702121f6c0ed85f10f7a039c6b786b30d7a19e40fc857b06a60d542c087d108921ad431a8327183619ec6b2872105b6040c6a4824980e61d520fcc6670be211ec577815b0662190c0fb876b05de0c9c33d82df06320b6c3bf82470ca61d520fbc4fb030904262478331051601dc3de80e702b60d441aa81f7021216fc2f987df05de0bdc4eb8adf0ed61ebc23180b50fa207e43e48a59082a1dfc39082e115ee07540828ae483f307e408f8af70efe28b439041f786a60d542bd85811b121f42084c28b00ee04240c2c69b0f5d0426247828b00ee1ef40738aef0fbe2b7c23187d1021237f43b541098902056c198835106aa13ec05a85c90c8a1ab437187c914b210543bf872103aa1faa073c35306aa112c22a845b0fa2039c3ed407782ea0d4c1aa807708962bc422b845f0f66039e7158441036e172c24e40778c661944389807703b607640eb87b705ee07dc37b40778ca21c044f086330f4610c4195848f0bd615fc0ad83310e4a1d7c39584f901ce19b403b8dc70c81039e195848f0bd615fc36f85a880ef0cac0ad863b0cda06145bd8dcf00ee009407382490c52) (q (ReplayFast.packedGroup 6 0x5741dc85c103f214bc4f582f70e920bfc43f877505be30346a041f98f62052e364869d0296123a0d9c1f90e35060e35986a90d6e1b2434e86a3008a143c06d848f0a82101408f81830f6e1c6c39a87cb0ef20ee42dd81b30297052c2ad41b3808a162429782eb1d6617342d84185870201cc3a5418383060c641a783550dee12fc64783c70625060e35b848f0a8217c4364855b096a0d3c1aa84b11931052e25a83fc821304140d940db87aa011606d8109008a0d643ed410981b6052c39d80450fb606141258109095214f400c834f001210543908117020a2efc5e3414b808a060c06dc14b01b6092c24785330bd601140c28481021212a429e801506a20d4c1aa878b14aa1efc38b87cb1de2329c36a8841076232b206dc353069e036c22583a081b7036c0a582e486630d4c1aa860c85cb092c24785330bd601140c28481002a0d4c1aa878b14aa1efc38b87cb0afa169c36d86d50d9221046f184fb05b61d9417782df05c61de438d874d051a08546ad40db8496123c29985eb008a06142408109095214f41a883530b36036c0a58a550f7e1de4172871b05c2378c3628cad194e0ec442042e5808a005417282f7065a1cd4056879a85cb01141aa8353002a1e2c38b87cb091e1efc52a85eb030a1204125833f05de1d9427d86450d4a1d6c0fcc4190f85052e208835881b70d441aa8a5906b20d441aa8a590496123c2998045021212a429e801506a61e2c3e1871719f21f2a022c35106aa122c1998a59008a07e41758424808b0114177835106aa123c084824b0752116459886b70d920cc42f884a90a7a00541a7855b1bc6135417180db0afa1c6464a8cb907020fc40a58bd281b7123c1d481090496116459886b70d9217c4198855b0d6a1b0425885a4808b123c2f8810904960ea422c8b310d6e1b2419884a90a7a122c19980db05b607e42ad84d5008a0b8c19f801504e621fc410870c84e735ac3a0828d0711036e1a8835506662964247810904960ea422c8b310d6e1b24198848b1bc6036c0fc82e90e910116199848f0212092c1d4845916621adc364848b05ee01146f182e703f10116199801505b601146b5876f0e810116245833305b607e417b835106aa29640228e77084907e61a8835514b20054247853f0a821e1c1468db3084901161a883550666296415f848b008a2a1c1724045891e17c4084824b075211645988331030a0eb40fc8333057e1acc34986550d721204254853d06a60d54332864d0d020dcc38b83e90eb2191405a8deb076a15f46d3804504e50fa61aa833516521d8c1e9876086e700543c64333891e042412583a908b22cc435b86c9002a0ccc3b685430492378c38682df0f310cce247810904960ea422c8b310d6e1b2435c85f1030a120400a83e90666150c1248de305b60b7c17782f706e619142be8e6b0e310dce27d867d06e61c221f4c35506a61c5c247810904960ea422c8b310d6a1b0419885f10eee15f42d383e905de0cb439383eb815a2bb21f4c331091e17c41d4824b0212116459886b50d823bc42be86b30d261adc34e86b90d7a0614240835106aa100c3ab84fb016a37ac322853f0a821dd420c840f0e1604640f08641085612ec1fe43a98662123c084824b06aa0d4c00a87910e2e1f442268b310d6e1b2457984a90a7a0d441d4877f14b233e43e443a985c20b7c39082f7060a1d52198c48f0a6a092a0c2c33104960424254853d002a0d3c1a98355030a325465c83e907e232fc5df83a90f061c5c66d847687530d441a98355077e0ef423281c30392175c2128449029605347038476830b092c247853303090cc6125848f06a20d4c1aa835908ca0cc40f7847107d50d6620f824b02120054247801900120d4c1aa83590a661e443e487210e2e1b843e881171c8a1cea1acc24b021212a429e8019069e00241aa8c9519720fc41f48bbf197e11c408b424b84960c4e37587a284971ef41aa8353002a1e1438b87b308fa092c189848f0f7a14c408484a90a7a0d4c65643138f6e123c08487bd06aa0d4c00a87850e2e1ecc2278b3108fa17ac359857d08620c4432184a90a7a0d441d88ca70a62123a188c32f066a0d62084c015069e0d4c1aa81090f0a1c5c18887b70dd61e8c1e383130dee11dc1d4431386a60d3c1e38a470ded0c4608487bd002e092e370872f06aa0d4c00a87850e2e1ecc0ae84570afa123c2f58431069e0d4420f871314a6075412587a306221d7c177832d05c62eac54c4311866a2902125c1d514a60d441a980c7077e1d7c05783350c310426254853d091e0c44084831315be10a412583f1085e118c22083af0662107c23385eb0309119e254853d002a123c1a8835308ce1e9c3c487191da22ffc5cd8abc88cf00640048117095214f400a848f094e128c1e987c90f0e1cc433f8ea91d5a0bdc5d1877488830fc400c800906a21b5c5e4442f8212092c1f8842915be0c4c18884a90a7a00542478019069e00241a8835306aa11dc38b87290f1611043c183af1792045c0a5841907021e1c26a85411ab1092e2148adf06260c44254853d002a0d441a9835519520ebc233848f049604241a88429095214f41aa8ca906220ebc1898adf0662107c1aa80190012045c5ea848f0bd60d4465483af1652112c00a846309f215f4236842f0d521b5425d8ef089f31ccc082871888db) (ReplayFast.packedGroup 6 0x4cc69f801505ba067618382f6802334fc00884a30456271411f411f842a09ba074c209047902f608f82dd017a1cfc07486f1033a0a0c3ab419d802a0616760877a81d3047c16e80bd05b61cfc0ce873f002a0044251822b0ef6138c71f40bd830a00542a580bd023e077c16e832f06aa0d4c38b82db06a203a47598119039206cc0f88a9b10620f1437a8d210f4e1ea4753872c83e30b6c0fa8ab103e21e8a0fac01501d207241a883530ef907c600a82db0a96180407481191d660d541a9871706a2296423f832f15621e9c5a187af1bc21cb4525815d19dd06ce00a82db023e02f40c281b3083a00541aa83530e2e07d40f886fa83eb0054146835f042a083c07481c10a963acc0fa87030dde1bf422784fb1ace1acc32a87ef063907d600a854b1d662a6c07481c902320d541a9871706a2296423f81df065e07d43ed857d1a421cd447b815d065a184c36a85a883eb00542a58eb31536077c1aa83530e2e07d46b7844b074623da0fac015051a03a408c81df0d6e18bc1048b99056a15bc0818e85048906ce00a82db051a03a40e0833f061a1b941394185802a0b6c0c280e9051a07043724185830a047c16e833f061a0b6c13981b305061d820d9c015051a152c759835506a61c5c0d98a9b03ea39cc35b869d05061d8c3b5844f04122e6415a81030a5e1d7c1e983fe83eb032c19f85988367107400a4185823e0b6c0c2801506a20d4c07481c903660a0c3ae4185802a031c0fa40bd823e0b7416d8015017a031c0c280b30ee207d63a28215051a0d7a0c2c11f05ba00540c2873f0de207c6273870e833b09341304185823e0b7405e82db002a152400a828d06be08543a740bd85b600540c2854b033a3acc05e419d815e0d441a980b1016606cc3ae40bd802a06141aa81af015e0d4c38b82db017a067454181f103ea07e405a874509c61c3a0fcc7630ec2113c6b386b30d5236043af41f5802a07d42c7873c83eb02bc5418015016a10743d441f18dde02d437a41b390620f1205ec76b0e0602d405e87ae833b061416d8cd50ece02d43d580bd906202f20c2c757016202d43788ab10ee1060e2a582d6829717b46b7411f85b6036e17b80458f260056247811f002a0b8c0d9401586aa0d4c00a87170306047c0c281e1091e17c423d813301b601141a8819d0e5e2ba4399814b09221adc364856109aa109452c8727023630cc3878722833b1c7c022407783c217c42a1811b058500560c1811f030a078424785f10266036c022801506a20d543c2872903e2143c23a8789089a124435b862f0d9207d409d8103084a10040ce8077081e150c2e685d5086a15720fac11f008a123c16d82e31621060e24781850be2047c022801503061e146a9850f0d6e1e2435181f10ff60b842e2807683e3047c00a811b023a01da0c1c35506a61c5c247811f03ea0b8c0f8848f023e0b8c1978175030a17c43d98a5303063a9c35b824b0c5e1bdc72080591d7107d61aa83530e2e123c0c285f1023e0bbc0d981f106221ecc529875f1d4e02c405a863e83e3123c0c285f1023e04cc06d834f06a20d546a986b70d921fec09f811900b21094207853f15f506ce0228c7b05ed061608f80db008a005424787b70f1629545ce850f0f96061437e81dd0fb206cc17b85fd03e2042416d82e1069a1de40db8b1483e3036c3b480448367036c0c286fd0fb2047c0ee80450a1e1f2c5ce848f14aa1edc1718769021311f4084418581b6011428787cb08fa047c5ce8a55002a1e2c3db848f1562349c3d4873503aa04140ae818505c62b9405a85630ec9061606d80450a1e1f2c00a878b1a4e1cd40ae811f0f6e04140ea8ab10f5211f45ce8a5505de0bdc3b285fd03ea02d41a682db15c9047e3ce80450e3e011428780db023e052c3d9872f08a21eda0a5c14b089a116c399414b8e6a11543e5411f808a143c06d848f0296060c0c28a550f7e1c6c37e87350f961f640d9815d03ae11f40f887790eb6047c44841f185d6036c3a680db008a00543c5822f03e208542cc41858be212446a981e50dd9060e06d848f0f661cbc38a87b68297011428780db091e052c0c181f9030a0c443d986f70e5e1c4c3db824b0d561dcc0f882f70e8e0bac117821505061d7a0f8c1f105e20d22125c0af0b7106160fc814b03061adc36480450a1e036c00a848f07a61f2c38c85f1030a14bc4f582f70e9601cc17f887f0eee363c26a8eba830b123c06d80450a1e1f2c2f885410d6e1b242ad84d5008a143c00a8719069e0d440c241f98296060c35b86c9002a092c20c833103f21ec2125c48f01b606cc2f880450952006425384a300120d441aa824a83f3123c06d81b30be2052c0c186b50c6a1adc364804508321be4398815d03f20b9408189eb05ee1d2403982ff1a922c54073877485cb036c0d981e50d6a18d46a041f983ca0fcc6a04183808a143c00a87850f121c341e984190f0d052e35986a90d6e011428780db002a123c0c187850f161ca43c485f10772170429a814a83071adc36480db008a123c2548019094e128c004835106aa060c0d985f103f2092e33f8bfd022e2964125855d05b63be4316424b8e2614bc1258699061636b438e424b808a16241a783550bb618b42fe85b083f3123c06d8183036617c435a86350d661aa435b8045002a0d3c1aa84190df21ec4198873103ca))))) (q (q (q (ReplayFast.packedGroup 6 0xc8a2c7c0f30035162e0238a8e8af70ce4149807d0035037e0de81cd01bd15b62e685dd0a2d159607b81308ac726ec16e898a8ac3168c2d08cc28a8f13f428b45358a523ada298c283120510fe2778396838b10fc0e24529853e09a2293c16d0a4b05a400d451b824e040228cc1bb1b79143e08681130621036e14680da89ff35341d2425984b205b46e8404388be010a27bc053009e017a1fec08900bd0c9617483fc803b00741924487803a3832242c01d14250f9600e83e48907007427b4479803a146a03ec01d00f90ed600e852486cb007477941d1803a334a0e7c01d114d072e00e83b481f3007407c41c7803a149a0dfc01d1a35067e00e86d8832f007469a4137803a1592083c01d0d21036600e85e680bf00740e840438bd635a2020c105130d007e0ec83270d2e359200ec01f003a0dfc41b4027865a2c3a00fc01f004e22a457e402786fe007200fc37d003b007400f8027151a0dec08384b11539007e26184bd003e2bf2013c01d098612ec54e401f86f6009a00ec4ff0396120c24381bf003e00740a98424803b007c00e804308f217642e88483090a34ec08888a2803f007c2e884ff008611e42ef801d0bb215e41bd8483090a16c423b8197074a223c133401f803a17442ec85b1008611e424181bf038e121400f401d803a041c27f82b1033d007e7178476803b13fc26a84b5008611e455385e3039e17440df89c9003a2b54567839f14b60364569401d9392007426a8365026e010400f805f0c2e193471882c109620a9c56544ff855a010c23c85d90ba2120c24284ff0b6202b423b44ff837e0aac0e38199055a010c43d847889f3132c3c0410b99ea089a015c02b0215115e26f83728087176402185d1089616d2021c04309f2115c2d744f98906121405a84f9089a114c47844f9890a120c05a88ed08b223aa22bc0430906121422b88df11c1115e241848508ba115c4fe419f839606fc2b78d3b06fe054a021c44b037e071c0cf40418082010c44e42e583be09c46e9811b041e135459982e486e30ec422140db85ce036c40e82d50b960dc2271c53706e5136e2fc83ff0a2d135e1418904895f18046a841a588ae0692254c4db06e5129e0b885931c85046622d84591172254423a81191d9111ce0f48d490331046677d811908e6252a08cc53b0222253c43182af1a2624b40f385f5020614bc4c3891505c634bc4f189490952157429f84a70c5e04ec08c82a905a9129e689892d0d6e129a254cd13125a1b3435c84a7930624fa251c0c50035123e0f28842890309541b94325864a074413a8d7e88ff2b8460541a582ba35840d28ad688db39941ce871688cf17742e7857887cf0f4c1f3407380e63baa004c0091c95119600484d68887002471644418012264221ac0090ad910c6004858a82df00240b7442f80123b7a0b1c00902c510b60048ee6885700247774429801236ea202c0091d95100e0048ce087ff002431843fd80121f8a1f4c0091d050f7e004861a87af002442343d5801229721e2c00914ad0ee60048e4c876b002467f43b1801219ba1d6c0090dcd0ea600484fe8747002437443898012340a091c009024504860048120825b0024096401b8012006a1b9c009095d0d7e10181ff05da0d7a130c261074907160e283d686b3076c3ca435581022c8a14cc4ab05310d4e2fa899686a314a41ef434f83ce151a1a0c483068102660938098869b17d47444017802e2baa1a4c01716350cd600b8b188667005c5324331802e2c8218cc01716190c4e00b8b04862300240ce8d6c85ef07543fa42f185c62a7a177c5ef1b050b961718ab48587148453141a78be2069a14cc54f053109ce0ea87f284e30b7453b426f9ae22b1a130c3ab08d60e5a117c2e1017a1ada0fac5fb1bb507c600b8adc82bf150c08d833508fa057c0da8a7b0cc209c416241b3815a28aa0cec1fd0402098a0c1c31d036e2be418f4109840608045fd40db8baa173459e8320818f002458140b9801202e205ec543023618bc32f86c902762b6c2ae81031ca502d622a845f08b6287a00cc1db03b2075c4164015928222dc4958b1f128d00462ff8d76801300646d680150846107400c87d30e3a00240ce86ff016a1dec00c8011002a33542fa80c715fe2c5c02c8eea801300640388008803306cc00a400983e21c7400a841d0fa6078405e80b515261ee40088019069e00241a88355070215bc2bb8c0d0bb604ec08b862f085a1adc59287de816b005417680b5045e1d3a05ac22f03ea00541a8834f016a34fc54540b5802a17fc11780db065e07d4008835106a60d544f6854909c235ac28c81830bae04640e081c908921c1c3a2873d0e8e1d2c0ef8d21016a0424391422f802a08bc0388eea845f07d46d6871d06a20d5452c87c5023a036c19f801500221bfc1178059083a1f4c2fa8dc30f2e2bfa125c5450eb508fe0f486f283f3097c122401183f200542118010845f3bac00a4011802a139c00885150e3907e6008870703eb108c00a40118f3a00420f8c015069e0d4454541b38e9e06162708514817b105c00a40458bee2d6a008c011017a0b6c02282f7002a107420b8eeb0e821d243a3874d1836110c3918a5f0e95004600a813305b634fc1bf80110a96047c0c282f70c063be45858578830b36b466a401186fe04cc69f801505b606cc0c280108367) (q (ReplayFast.packedGroup 6 0xa72030c1cd1d560df40ce8269006204c40308069074a1a64557406984d204c403080311d5606741be837f00d2105c20e81cd00b202e442a8045141e1ccc1d583a5069a1c3c22586991ade35ec39544ef8a960ee206fc3a509e6134c1e183cd0dd902ee24f861c816f14d44af40698c82037c030806906fa06740e683ab074a02ec6c68411016e125c24f84a509d613bc06c86990aad02ee1be83a5039a0dfc32089d900c201a4755819d06f21a6413380bb00121bb42ea86de81770e9427983ab1b3a38dc05d8881086610e423484250c16103c2ee86448d33099c04684f30bce0ee2294c52908491906134813186fa3aac1d283ab06f23b8c71b870d033a0734018871f1a8e271421784f308661a04024871b0bba103c098452999e6265452c448990d21c8c49840b78756122405b86988a3735341334351854a17fc13341cd86fa1c94755851b04ce14a417e819d05da107420b81cd026201a403089d91b3a0eac1d28351011a1902098c4ed0bca1c3438c8ee304f214341e6813104c207ea0e6c26706f20bf43988ee3067a38dc0e6473181be29840e6c1cd07560e9421c88808e4b0aac134470f90ae3b4c442468d952604fc55688d486a33af420e841706a202e42dc860c8813059420445ff8e823a3228dc37d0a3514d648c89591c7a21a228dc269055600c4133852906f2067428d83a50a6a018468a89d91a1e172c004453584ce0e94279808d04d20ab4294819d1a8e271402385ff1d1a06c41cb83c30b9e175c1a581b70a6917fe0238e370b521c9421985dd0e61146e1bc830b00620e9404684f30bfe1c3c2f3806113b21a3400d8c010a36298421947418362220239fc70504c910ce1d2843307551cf625084e88e770ca449047399256251c19688b68e6f2fbc2618c628e6b3b8c1d8842f8e1a1c642178ee28dbf175c36f4733939623bc4528e6114491c7e018871f1dc51cc62eb852c8e5f2324472832911a11cb646e87ff078e23ba395ca931c811ca650288148e4f0f7c1e1472587620a02391c2e312bd1c8671983d48e3f351c6bc471d89862e5238dc5e703791c660038d3c8cb30f74268826e8c2b196430a8da68083075402043e78be60f9a03bc2e100ed1be62f5871881cf17cc07340c78212031a221ce7908850f160ce83c4874706741d145818b1a1be212cc1db19cd02fe05f825880db17c46a9406780da019c0ce801a832f083c0cb415f8b02057a38cc2e11d3d1c5e22a8a388e270cac71043b99c760ee2388c19d07fd1c3e0ce830b0bce0c2c386819d0062351c2ff868c8e1b0014678470b81023a4c00d829b82d20a6a384caa504aa1ac233ec19d0cf91c1e3038d288e0b3a341d247018e0224aa381cc7318c60fec5d84701901a0a0c48043cd879a0e92374c5230dd11bfe16a8e3b02451aae35581ff05a110a65f384c3188d0f2e2f583ca837b38ec21440eb81d606f237ec945122624aa14dc19d05360c8a37dc0fb00bd1be614a831e8deb3aac75c46f38dea1bca37bc91f121a0b7c49246f59d420cb419389268de7230c45988b48de30a4c18e46ef92ba219c4a0892f1cc222f214dc25505360c82376ce8d0c96353233ec3a90cf91026044825c87cb04b4204805681f303e41f245518aa20362375c5f90b691ba629081008dcf140c26646e58b0e0362371cb4d09862d8a1f9c3fb07e63192370c113021a006a2decb690b7a2d5236fce8106f2134a0cbc029032d1b6e72888b68db33734212408f8382023c09141bf8616285a098c1bf0261190e14686428daf116c22c88c28dab244416f89288d9b230445882df11691b1622688ec8d1b0b5c14f82d88bff048c090830a8af3128429e43cd872e10ec1d543af811605bc1cb426d875e0f34346826c88cb17fc2328e6f0a2615e427e84e28d5b247449a82df12c51aae2f382d48d4b046c5598e468d3f072416482808d3b077c6e9469b8c1a0eaa34cc4631b551a5e1ec87f88d230e941d5868188c6220233fc5e705b119f627a83728cf717c42f58a248cdf12fc261887718310fa608983e88cdb09dc11e46658b1a164421a439187221a22330c5430f81166e120859b048919562f380d8803b0a3400e465185da138c2bc464d809e08a22d4c00b0b5119160ce833d01b20a042f384cf0451190e1758db28ad315a466446418202006a2d4c0030b511546455855106e518fe0908e748c771fdc415883b163e20fa247c1e5091e170442c41bd930a06f44e6463383c21fa2318c26f070118b62c883728c5310c473d461d894a13fa219c4331101186e1f883fb17110ed61da861981f234b230bcb7516f20fbc5bb46139a9a0e82306ca0b0749180e4de889305ba2632300c60107ee0fe4627460198960fec62d43f587ea2ea22f3c5530a9e0dca223c43102de111a2bac4ef01b1096e12d83728ad30fec1fc8c9c839b15a42ba80d8837b0b84441415383760724287815281c306f40e680e08193021406445e383d2066202ec05d1575177e0a1814900bd17661a28347037637922e8cc430b9312ec61c41eb952207aa2e2c15b06b116fe2df8b80808b16e42ea8044880b06742fc84050b6116fe06a80d116c916ee5528aa9056d16e629d85af8bee16c22d4c00d085d06562ea85cb0af1063e0ca818f00bd169606b8b4e826304c402f429b85360dca2cdc3810b330ba454045939446) (ReplayFast.packedGroup 6 0x15762f8855c8b3307bc2388d2280eb01d41c040c7818e3492026c20f0052080413a8217049e01321eec59907b909be32c83a3094209ba31ec215048106660e181bb0331151613e83a304f617742eb831101e629a2251c67b0bda289a060c0c10945064e4c9899b0a8a28620c6c193031a017a16ccccd0761048e09182d88c372fc42618c668c2f1b6c4a0460192ba1cec49745e192a62eca2e8c8f108a623aa1e4c003079116fe2ea85dd0bc2154218fc28d0c86175418f432388621122023c3230846011a2adc6170c362e0c5c2453588be22f2191c3230a29142e36a893c89eb28f441a837289e72d5c0688b7c87fb17c42ad435586aa0ff226dc3890b610c8e272832288e703445b643e98b7e035406b8b4486a317e438885168647011c19183fd07d20834239810d0caa0d42239c04706460e94511819d07d2352428c8ce508e6099a1a8c267054a067426d8a23074a0eac04684f31d1a0d4475b817119d2181423b4473841a1bb404680090992048402b432387d2011c383819d0122097c26d847314460c8c1aa84f50de61b3435686f702b60d6420f891686ab04441aa432386460c7c1528d4889eb011c38386f30ba111ce2b68da487d309a402384730292067404f83e9008e11cc088823d0286040c37a819d09b61c1c20f84d906ee015c0e184f50d2e18042618b4b01ae2f9a239c269033a02ac023809f024214646a484db06ee015c31f853d05790ff6088847286ab029c04d81211a61021604283fc8107071c28540478a2a138402380830c0a33a4348826685a718f449f404789ca011c16980830c0a067429a86d0808f13941aa82d3010618140ce851709b60ea402385d10106373437945358ada1a6428b43558106181428b8cf51b9a02ac29a8dc516fe03c41aa82628a6b020c6e68605015614d428b46e5931e0b744df42d39a3a020e04182d3033a119227fcae318ba168462c42d790322024194880685a71384041412983ca052a041c51509ca1a84094819d0da21364511856d05a60a441d483730da20b4c148808309fe099a041c6d105ae04ac04180ab077104a609485148d2f20244098a151031180662380d716b10f662a1889682530f64134826709b20ddc2b683ab074a02346a68697084a04a430046978bf2332c2348ce90ff118061d284f3011a0eac0ce86011c0a3b9467d838d003609740dd8477007235ca300c3a5011a0674219840f041a04b21ecc3d9188e12ec62943d987b20fd65ac84bb16bd0f661bb84d901ae1094055809f015a15b451186a10dea0674096840f1daa0f641ce86eb0c762aa43008ba507ea2eb22ddc19d0d2e0ea21ecc0ab0ada027c0de80ad144606741d083d907520dcc33e8ccb04aa16ea1ecc52107b22cac23b408f8392023a36fc8c105c222c2362c36f08491a661698291075118263048c548d1b070c02b465b90122c3c40945318a6224b22c9c5030e4113d638386f50ada369436689170d5a006422e82590d6a18d45bd86f7033a192c240859284af24cc14189088107020c12b84f4807b02ac01e46558a06110a322cc3909862f8a06fc8cf01bd190600684868c3b26dc40b45e79b6a096207cc0f900bd17661e180c51b41084e32d82128b73080409b45a9839e0dca2c5c7e5102e0b8c40445358e22271c74a450b9bba0dca283c4cb131110fe041843e890f002c0b984f688cf179c16941378ad614dc2338137039e13b42714467840213c425444399cb234aa217c4ed09e204da1e9c3df07790d8e05a84590d89037e06f89a5065627520e9ced90a4a0c720e2c3ab074a10e421f41bf837e1cbc4cf89c0834b0f4c0d241bf8e5e0cb419389a882bf167463540f78e3a2e4206fc8cf11ad033e1b5836280eb0f046a5404784be1602016c37f005900c60b78448805f222c3f6402d819e00bc35f802f008e3aac0ce8031005a10bc77184670a16141c2714047806200b403a802f01be107420b85d905da0b6c755804700b2250c2178ee310d2175c13d824d0b721ccc4d8834d0d19037e018802d0096029403a40cf814a00c205bc84d144a0f1c4fa402f80620294017404d8036012607b86fa805f00bc018802d00ea011c0258049009a016468b8eab016e0d1c4af85cd0b9e0b5c1e180de816f00c401680750096011c0178eab1a2e013402c82db05ce02dc156829f04be060c13d895f037e3a640e283c3071a173c1a581d30a6a16dc33d881510d2246448389551246033c0af41c580b2037a0dfc031005a01d47558486816f00c40168075005e0b9c3868719008e3aac68b804d00b2162c1318e99016e06fc0db81c50e51162e018802d00ea121e02c839d0b161ca405b41cd87420f0c50d41c59c6e0f0c28486ec837f0cdc0238049009a017c1a585cf0b520f0c05c85fe805f06fc0188eab1dc60cf4017802d0316064424341bf806200b403a80470096012438c81cd038a0b5c7558ee304f6097c12682bd0566148c0df41cd806200b475581cc8bb302b401841c5806200b42ee8e6f085d03e60e280f88aeb17f437245579cd20d92275c4eb0ae90da646c839686370efc1de8e37037607244bb41cd80ea012c024819d06161f5439a41318676195206fc7290a6901865178e3680630df40e6806106d209a4018837906fe0734030870d1a8e01d4023834704ce17642e685cf01bd02e618d8069952a))) (q (ReplayFast.packedGroup 6 0x9e601982ab054a01ec056805704f2152c58086fe84f3097c15582a500f6015c06181410911094e6a7838b08cd074e67181d30edd030e1298345093e06e4355407b854a0aac02b82b10282097c03d8d1f1a2e1afc77c8183068a0d1c0db85cb012225840618279073a2fe422484768187030c36f80ed8656248a061c6df124617144ac407b854a0aac02b802d0562050412f819d006602b403a80450882337406186f312c22abc011cc2f184609e45ab8c3b073e0e745fc8c39187a30fc1f7802300f603b2129c3470e360a942e68e5880af0aac735814104be015c22084230e19015e24180568187094c06180848907027c0ce80650dc1050628a8dad09060aac152825f006604340a084cb075a35d46d0800b0991050624182ab06f60504023448384120aac152825f0066027c2418515099315b437f85070a0634aa241c02d008e10ae1bd851481c31d6c21584831462038419e8487866e1102241c42b105111061048ee2885717443ad833d066e3b8c21582ab06f600a410786ea88570df4014820f06f6090a1f2c5131dc50ec60238ee2869b1744771427989fe3114620859d188509be748825c828f130c25f8bea81c301c4070410785221c4203ac10700ea3b8c15880390a8a0934127825f008a0aac15281fd0882119c434802d0206250c0a3810f0856110c1b8801b0bba175c296826f1dc638a43948601069a29cc1f28b2e84df3b8c71484f30e761ca432d4147805a1bcc2798696820f3b8c15582a503fa11042338aae80eb3b8c15582a503fa11042338075083a1b4203acee3056200e42a2824d049e097c022802d054a0aac0fe894300ea110c08780f50de60fbc1bd826e80eb17742eb83b104f214b407a8ed5003628ac1f2862a808b0ac42db846f056211d403a85ab1dc607f401c82a5028e041c22180ef1daa09442438373008a132420784a9084901160fe8ee3055611d403a8251056200e415281471daa121c1b985ab0b6e041c02284d308de1b12083c07500720aac1588ee316020f2476a85ab077216dc08b80f101de0cf466e8275081e041c24c848280eb00e415582b11dc607f4152814716020f240168ed50b560ee42db811701de1514133850719ba07ac1ce840f00e9121e2c186190b61051e1d88ed5199902166fa86d280af0aac1588111021a044c2e889db033a107c0a181490846051c1ba85151dc60cf42878723010a1b8402b821f090e07ac1cf8ac10e5214d462844878a2a3b8c19e8267049a121c13786f308d216da137c51507d220520a3c149028610642e889db033a1454771833d0a1e021402f86e107020154137836d0882097c1e64141833a051c0a080650dc202143adc5d30bca145a042c07d010a099a216c53b085a011226ec4dd00890a1613582848eb31d646188c3709620dec61a4759897630da11bc0d70412174440a4151846e0542033c9b500cd1d0e13a826289bb06742fb84dd09b50a7600d821b053916ae2e68742885b067421641cf8b5a16ac29d81cf09d111d658e80ad1df60ac423a45a98b5a16ac1b285a8847708e411d4757881a017a332c06b06210d7e332835e8b5f0784624813a885b10b42d746178982130c627448383f6120a29ac5350c2d1d562998e39164908ee118823b008d11d623a81a08e9b070c3a646198b9a28320f5c39f0b6d028e05181ea8b8317046f145e18a660f9a05fc0bf00351036206861888a3114446043f78bc20fdc1fc8c6a8b8f171c679474f886e0e82337c66f1a150fbe61f8c4507de30e22dfc5bf081d109e213874f194612e4650474f896212cc652458199c61602319c633182a12e460b4633896e12cc2588c188b0316041b9404980be012405c434f869e18ca3a4c34f0e920774416474d83920404060468d88921a34018474b84aa098a3a4c34f0c66220a24ac5ed09291d1e65f84b919791d1610a8e288e8326e4417463383ca18ca39dc81308b2206213ecd750c9a09f2313c62710a11cd6439887c8cb33b8440885331db514d632c853512b90a6e009829b04b91cce29b84a88e630dd402b472f95520402292c57915520c8a129c31d04a61492395c28311f105be0b78476819309d4064471d938e0af2385c36b0e4d12b660384b719750d7e1af84ac8ac71c742b144ef8b1a0c8205cc08901710bb617684ee8ca3031470544a38916128a2bac3370ae911060ce84408ba301c475c458f8406163a2bdc2010e15007619d801c817b0b8405e43e580060f92004c201001112b62a586508903080c2bd4109821212021b1c4ad06c61742228c95708a2256a391c50d0e3f1b6c1c8471d85c6260236dc36d0db51c6e1a389f706891b7e36f884e8cf7353c33d471981de103a2aac2150aa91c46250854f1cb11c3e719821f0bba06f22dfc5cd0b7d1c366a7873d07451c1e42d890905c623f237dc1e51a711bde14e80bf04550b6616c827e82ef20cc0bb8827064e2002284c8ad10ae0cb444243bd86d614241de422184ee36820e9c58103a608841b943df87be1a22375c37d048111ce2398b868c7f085c31f43d5842e0f520a8c151005903e6206840b01f11b6e06083c282df05bc19146d7849e19521c8c01b01820e42038c07100df01bc01646d583761272356c0d701aa2d1a34cc327134d19ee709827d1dc50c6e746831a8cb31b5c30b4655862209ea31fc27707a9) (q (ReplayFast.packedGroup 6 0x199c08088e8833314e41b9418980261b5a0c1c53b1dd905f61ea844281330bcc10a85dd01d20a0404c8664804f1174013417983c23b64370415f89ca2082080caa31b9d028610483010141033e06783de81bb10641f140d38576009415b40c18a0238dc2ec402b976e00ac25e8b8e805703045d7802b06f62ed2015cbb109aa17440698b4901ae082401540d381820df45d740cb833a0dcc12e858d0535030625d8bb6814b08c46a740a1833a152c3b78ae7103a087429b862c810b093418e81c30109025e10b865480e301c4353887505be188a038c6e5112901be2b18735111901760ec81890c4d00a6037809700ba00a410786eb00e1025e10480718bca174c19e83370ba20372037c37b00bb01740808a3e80bb01c451f88db012e032c37a80a1041201bc052805d146d029619c83371d4901c60a080c100e20cf406985e50ba6029426a8513090d05462a1855c8283009413441018412029426a85e50ba60cf419b83e48183029426a8029041e0cf419b8243008e341c77140a5812e040405284bb1669029605288db067a0ce438240a584ce28a451f80a5018104061238263048e099c05285e50ba60cf419b820901bb145c77140c1804a2adc0608ab881a70ce419e873e80d7018c035801a818300a419d833d066e0b0432e823b121e1cac40240a3899610e204ac1ff0752140c38886e6811319bc1bd863280f703041df4023814a008a015c515102900960448141004a0fe401585150412250a012c0890966009203ccc69073e31e2012c02500560ab4213808900560e7c25c8cc6804b0224015802501ba01e425c8c7c80f30504015808902f201e2012c0a3011200ac06e802500f312e45c54025805605440a0802502022dbc6608cc701a60e6465a8079012a0dd430f807b1955040625c808881db0dd418940dd89660222051c2ad0056109a044c02b055a109c076802b055a022428a8237198502260a082ad00560224051817901ba12c45c640dd82820224051817d01da00ac15680dc814703b401582ad0a2a08dc639408980560ab404484b118fd0226076802b055a022405180dd873e145411b8cbe814700ac28a80ed055a054415580dd014604043108b868203136c069847281bb03b4156815101ba1ffc06b847281130ab401582ab0896168c2db80890342145447a4089855a112c2db802b0a2a0222076c2ad02a200ac5b884b116e5022605688f480570ddc11c84d502820a7c15682db011200d412f80ad014a04040cc82fd05ce0bec68b818306f600ac22583cd12bd00ae70981fd0b6e057c015896101cb15843a3402b8b6e258407681a50e5a233438f80e50056167c3ac830f185500ae2b4802b193906960be85a30b422334616830f0eb1057e2db896102be319c25d8c7882bf06940af8c68834b12ac0d241998aee08e40448101014a097c33d41018472022412f815102820a7c15682ab03fa15dc04f80ad080a13641bd858102020bec68b86bb084a0ea41eb80c3090629fa080c0a5015a040416d87011bfa0052080c1010e0606641ce83f6833306641fd81a5897632020cccc2518c22d8c62f80d704d9040605686f281130dec04481fd055a0a7c11c810109c206640d2882304721354208841f1a2e05d4430892b128a1ce416941a582ea0b6c1d583a5080a136423b83d9084a0bec00a419981120aac15681410472040416d819908220eac15582ad028206940ba83510c1906660d281750332101434d41a58ab605e41f98bb883330eac2028105083e118c68b81750349022611c810109c20b6c0448dcd10460eac231841f0822345c45b88c1034a22d445d88c30bc222e2044c1fd05560ab414f8089020206642f1840509b20eac1d2860d08ee0e4c21883730ada14b20ccc1fd05560ab414f810109c2101426c842507560e941ec8477033233ec25143d98726030c1b941018aee04021e6c86912b20f6448c410184720f346a78e130e7a022414f82ab03fa08341d282671d1a38dc1b8869f086604021e6c2390e7a0f34044829f05560e940d8831d0756302c0fe88810e4e39f423b44ab897212fc63443cd9a2e022411c829f03fa15dc1c5873d09d2384c6a783ab1046107c24b8463061619fc09881c90b2a1c2c348831c81130f340448266879b070c11c84ab094212941e683c30a0215dc27444ab87560e9421d81c303fa1c9c251c88104cd124e251849280bb01740144141855612ac2648bd7055a12cc0a044db84122052264c2ab095613241bd8bc289930aac15684bf028112ae15682ab0972050216ac3890b69072e29d82d4801f003c26440c38956030a070c0e10395052e22c814a869f05a437840fb8e92122c1a740c9809e032205cc0fb0171079e0f385d10df507360e181cc85b3067416c44d380161bda041c19d0105132600186da893f0b8435240c38942030a241c5010b75119e0ce84da889311bc2db444186e60e4c33e42d58602137213cca2113321ad412386350f6a09920f0c20905d22e620a5c1e1029507660ea81d703b21fa20d2c86310c22194436884f034a217a0a0cbdb02820dec5ec84b117b5050625d8bc481871534314407b8c1e191a03ac1c905aa193202bc12d0b7d011609582d0804708240a0825f033a00cc1588057005a0aac152807b018602b40e9827900ea01143798441135a008a220c04512c1) (ReplayFast.packedGroup 6 0x6062c384691a31043e4af8de90dea205c12b8503015a0794499818108ea258c5118b37124a28445368495021e1acc333822d047d06060d68817078e257c49e818105a614520d6c6f512bd0606056814082771adc35a862f0c6a04ec0d681808107257c3a8824d1aea070c75f8dd501063b32111c5370789088615e81ff1d29085602e894312c2248c45f845f0e2507fe01c803304d1022e1d585290749021e26c837280f7067403d405f810e022c02f41c592b224c47528a6e812b117404a41478bd61b1c2d341018202096209ac72d020a00ba097c4c508fd049e0f3801911a502560d681350445023e0e183110dd20cf2029c00d09f20dec0a3861717c900be01788a4800b014c00284f906c9001604782c9000a0b2c04a8231057102561b180951a9e014c26584e51b4208a40978dfd08490256047800500a6132c27382290596034a047c37b0592014c047812f09f20c5a047c2c9000a0d8c029808f09f21594159408f811e15bc16582c9024e02546a74127842a01fa047c08f024e0b2c00282c90565049e2b58363014a1814212408f859e036426581ff01da13c414c812700a6071400d809f011d071616780d9099607fc07684f1000a07141108235007908860ff84cb059e036407684f100a6072419b41c580a607241188336800b132c02983851b420d8c164800506ee07240dc8d7501c20dec1148dfd074a152429483aa800b0e141c38033007200141bd80531b42132c1bb8e37059208a40ff82cb04a6099411081c4870f014c1b180ef070a36840ff801b049e270c133438584620d96164831686c70b2426589ab04620c5a140cac3137a281c4a182db05c6224c04cc0991dc1080652c883882a7054c14041c5838a08021b0c3e301a50c6e71b831a869331c42ce8c6e867b0a5c06943358da238cc1dc4163853608a208aced7041226d40538324821f00b428a406f878e01ba016c19d08ea0b6c272802d06f6011c08784e1067a2c741068115043e164c0b18127051e0cd208ac37b05b613842728b1d067a041c6ef84e5005a0b6c02384cb1a9a097c1d2410f89c2139416d802d06f6011c19e856d022a043c27280ad0b26028c1528268867b0b6c68f86d086770dec02340458436011218fc31f10250ce60f18a4e866f09fc6d043358e5e034a199c43d0e9d0126027804886632afc7714319871e0f4a0cbc197044d0c4e0ce83a8802f005c73f41b5802e06d2025c04b0d1608920f8c58f0dfd0746121822882ff140c38884cd008d01d603a827f014503b60e88372802f005c1bb8312802f07c400b817f01d90c4e0bf831283e312d41a4417f82fe07c400b417f82fe0d841cd8685066e0c620bfc17f03e312ec198417f866605fc1ba801682ff0c4c00b83610d0e1a14357868f070e0cc418c8399066a07c423e847b02fe168c23043378d1e0e12032c43700c90c7e26b892e863b15bc274404980a6086c024431786f60bf45f2830f89762fa217ec4c3097a3132179c20904c50b6617e8ef885a70ddc1bd80c106fe011a162c9751b5a2402161caab02120c7a160c53907890a9e1bd84491b7e06742378d950bf6145429c81f505aa0b0415382091b3e06ec208870b1a020b0c12f82d91dc50b0e25183a6858311bc2fd85b50b0a112429c81f50a761454521852f1b2a09a420f849d082206ec1318e93078a250c434895f12aa25341f3893085771b5439342b782b60c5a156c24107ba0912014c0290b51073e01481ce853f00a420640498052012207cc02901f10636014818c831f00a40c7429b8052190214cc02909d509b6014855684bb00a42a8425b8052177a121c02909ed08ee0148484840300a423c407d805201f20e8c02906c9068e01481d0833f00a4288413780520b0a090c029033d036601480d880bf00a402f40e980520ed2032c0290ead01560fc837b00a9018e63c84bd17e1015602a84e7005214f428e851f15521844519857900aa0044040820109ca097c074871d006602b454b83c901de03c4065866d04ea036402f80631a3a00c422283a103462202031c49b0c1501561bd802900c616e412f8011010228cc29e805514ce3a4a031c0ad04a2097c008808100aa080439940558af21c7429e84e900660f2414c8ef5008d004604082010ba2097c73580ad04760044370805500c6093403281210a7a2aac1bd86f30dc6191439b80d70c39048612f80ad0ba20154031824d083e39ac37982430a6a0e7c12d406380aa08ec100808100221b845198e9300ca00cc15486e1024239ac2bc85d100c608941d8853d09de070c39840639b0a14f202ac23b0402020400886e1146602b415480631d7603a429e821700aa3a4c0d884ef06f6107c23b807f0399004612f80111a8a00a4100842f0a6e10d2008c029040204dc00885d11cd608042328ee2802302b411d825f049a00440818e6b0ba20244379825d073a0f042108729117e2564564896084bb107c29a825b98ee12dc5f8423b884608ea018c477073a00c2121c53504be0934379861b08ee364c28a87290e6d08ee12f871c816b0d8c52880b5140211744fe41fd850e14bc0efc10301a5074e0ef88e6838f097c106802503fa0a340e940838a06071c26c825b010508de0ea8b0883b30014009817c831300140c441a5850e2b6a0d0c6750ce2197c33389af0589040635a86350d66)))) (q (q (ReplayFast.packedGroup 6 0x277204ac6750cbe3414723409382b605744d389ff094e06c40d2898c810b0c1c7704071867e0a02035c19d05b60b8c0008a07023e194c58982510869016e16d8d1f137a067402d806b11260b8c0008a070a960452035c2db1a3e067402d847506aa07a40888c7512720a3c035800080b701c4211860280771fc4409845d1031007e2c28583086a065200ecd1706150006066801d10d2250c00088bf00b600ec48c8085010614cc2a18249003e0b844ac8955012615f40a34085803a00ec02d8001117e34cc4988aaf019a007443489430ba220540ee86c30cee1ae40a584af12b100ee02d80cd003a250c042895908b200ec4988a6f05b6122400088bf0ba234cc2a58ee3037a02541348267041a093c1764095814e026c176408580b6000445f801d0c4a02144918093012a10742444095819a189449885d1102a007443481dd12861b0c33986c105de10740414093819a250c22981b312a9016e066805b12620ca44918001117e17441f58ee2810b00042cc88be80b7000445f80cd0ba2205400e886903ba250c6998083007624641708a7d1b92256201dc00103da22fa00fc0cd0ba2205400e886903ba250c37c82e114fa040c1dd89588003033400e886912860004196832b1262248c06d89191d5a1afc0414001819a250c22f801d10d204140ba85d1102a07740ce802b07922c0400f8d1712b2052c71385e70d6e1ad4491862f0c6a036c17b8cdf199e025448c815502b2055c049895502723ab4708864b0362016c04184a90b1e0a94000803b17e612d45f6401f803a21a44a18105005605d42e8801f12463b8c0ff8b7f0109007e066801d10d2250c4988ea9010617bc0ba8b010792117c082801f155e07fc17640cd819a24c44b08475117e007443489430ba2205409289591836034449182db02122aba092c961024a14ec2244125803a21a42e8881512860334498896108ea22fc244808301a22564771821f091a07d422a8954819b25842fe82d901060d1c16d896108ea22fc4a18d1712b2116c00e8869020a16bc08d82e7123100764a1801d117e107c4ac80cd12aa11342e8881503ca07a40888125126204c44b08423010612440fb85330d6e248c3648d7301ce071c48c4131803a0752092c01d0cd622fa066c01d117e059c2358a44803b250c2e8881502ea075c066894d045e020c00e8923083e256422d84910ea61ad44aa86350bce25844f582990b0e24c40e2817b15823b8c0488469072a09a46f78231041a0ee200ec0cd129a08bc04185411286174440a81d70496258400e895914e221644aa82db04a900761258961019a253411780830a82250c0f98d1712621b3c19682db15821c5c0928643026225542ea84cf02e20072125c9eb0ba20a6a117c0cd129a250c210895908b6096418488fb126224646b386b70d46092c117895484b3248c21089590606179c2168960819b105412c896113d6250c4ac845b0ba205d420d80cd15820a6c0e240cd84b2258414c895913d624c44a1845b1ace1ad431a86b30d26199c0ba85d1102a04ec67989231d4a0a1c0bd8283056e0c5467e8ee3019a03542e182470c2a35c41d9893a8537031c771429993d625644a1845b0ba205d416d80250662071212cc95904b21af433c829905b60bec56b8930853325642e8881503ae179c49189431676246420d808314fa39ac56042559cd608be2e8822e8253113c094422f91423b8a10fc175018e387a0eac475117d057e2f581d5045e09ca038c0710dfa057c56141bd8006002c10f81bc847f27e446a41cf92d60a0c41241ad8ade10920cdc1cf04c9037e012806306f619ba031c025033a098c13483510a06152426c82990c0e17a4151869f05b60abc0cd8ec905b60d442a485030d3e0a8c37a819d09b20a642f4860704d2098c157819b010a14bc26a81ad01be018a0d6c35109ca14d20cdc6f5033a094404385210122021429784e509aa112c14d8477073a06b41bb81550b7e037c0cd89411026020c12a895c81bf05dc06f88cb03ca08fa14dc0a7011e063a0cdc1e71ade1adc35a86c90c6a157c06f819b14de235a14cc0ed004a27ba090c121033108fe11f855e84fb12f44d942658ade15e418e421d8ede0a34724821d19b216441af40cf819e1c9a12bcc090986324a0cbc29b032d0956299848f129624bc2a08338838f0bac0e38b9883c30a340f08ed9008a00cc29385590771094e1a48c72847f3554248401b8036085c221423590961fb4417869d103d04ee09d86428463000c38740c189ca03020c1c3010305025e001809681d70724075400f801a003a116c26d06e5080e0ce84408373080c14e41ad93e214920c0c01309a504fe281827c81f306741b840e981f203a2075c1b9053d01be3f3806f01d504c614682d08107020c4ad8d1712be1bd440b808312b637f412b410f86ee3bda041c13112c6020c492810f0bce2302041c083027e257c37a8257102d04fe4af8de7036e1d4435d864b075104267598eb10aa6153c084413192be04c452486f5102e17e467a82568277154c16141318dea205c2fc810f11821d4443581811266251460d89250b120ffc06886d11d62095409840d18bea354c082845b03b604fc068813a830317e4116810f0916060422886a105b606b2116c6f5102e0f1c674893c835b21ac08788c1128a04146868a351235) (q (ReplayFast.packedGroup 6 0x20401480ad01560934128825f047a115c151851d0246066411e82f905fe016c4d8873680b726c437180d7046900a6008837b00960e9401f837f09ca06742b78233014a084402a89ef0051012e01f8011073a3b5a01fc37f00620dec0088377033a01ac1d583a1094a147c29180810bfe0e5c22280ab0382070c6eb83ae80630dec2908011006200fc03582f2807f1484008839d09be146a018c56f155211d42908011041203ac1bb85d1033a0f4c1d283a10b5a11a42378d0108ae10646cd89e913de07ec00680fd0475004600885210ade2aa41bb837b00e2067401883d306360e3409740318ade004455484750a4217440ce83d106ee0dec038852f0866020412f80ab06a2066c7098d4f07160e846f783970126161c21e80a701323afc07c80ff01ea0f6c15982db01061ca44a187371b222b640d3811880230ddc1bd80710ba215bc008819b063a384c39e8d4f0716131c1d083ab011a00c4055803f01320e5c07c816b0acd00fe1d0819d1c6e0e34067831b018a07342c4800880630994008c4d90ba2067403984a506fe0dec291803102fe03b42fc851f0a3a011c0518341160e0b4c038856f00220ac412f83a5011a0e5c13081b1007e084c31d81770b92182201fc03f0de60fa2008c07309b217440ce84a506fe0dec291803102fe03b42fc851f0a3a011c0518341160e0b4c1bb80710ade016c031803f0022324c25e804a80231ab4008842514b201ba031c2fd17c9016e261807309b20674252837f06f6148c018817f01da17e428f851d008e028c1a08b0706ee0dec038837f0ba215bc187851d033a00fc02580d701aa093c5a080110156018a025ca79049e00440558334807f162c555861c8063136403985230a3e0dec1bf856f00b602541a8802504d202b4018848b083e118c24b8dfd093200740cb8227057e0c3401f804b04ae12ec04dc4bd17ed012e025809b0b4a035c25e8b6a8137130c25d80d716a5012e1e7869501c60a2402584c309762f82025c5bd19ee2f7a018c4d9033a12940128269015602b41bb82c90b7e0abc28f81ad01be00c40a7804a812b0ddc02d80c100e6148c1bd80710742026c06f85fe80b701cc252852306ee0dec038837f012a0e8404d805b071a0c6c28081cd09dd016e02d85fe81371474291851f06f601c408783410bfd02560ce8073094a1474291837b00e20dfc2b78351004a09a44da80ad0156048c04a841f0039025602d847708da3a4a039c313027a145a038c09506fe15bc29e861104ca01c40394095812a131c2b6831c81330e5c2ba8ee2812b067404a84d9024102562e8856f0e1a098c0128ef91dc5024e0fa85fb05760e5a042c3c7128101d612d810d02e501ce250804702fe15b403a4071804a098a035c4df0c25018e55484251466015a02dc063008d011628c827e804f132c27289ab005a001200fc001003e26f40138d971411009e0138a07003e26f404280b111c6011444982f91a2e280c5a88af5131a036c4d34045803e0c144de4027803e0c1c4de401f804e007c19f85d1107a224c301806b0a09009e00f807300e1007e0138a07013619dc35c801f0ba220f405888e303ae280c248844b0131007e20f801e804f01cc00fc027140e0c040138a07033a01142fb853b003e16c2022c027015e281a013c893004e27ec19780b111c617442f9809b0cea19dc32f86c900b63ba426a8094804f02c447184191126009c503809b0cee1ae402282730822280a022c027140e026c33a865f0cee1064449832f1412011402dc5d1107a02c447181d701260ba402d40459126174441e80b111c6075c049804500b7263408d805b0369009e01381cb1411009e2cb80270826280a057c027083a280a013ca090162238c0578026813717cc19f85d1107a02c447181d715ae0d0c770809b141102c644d8000810b1744059894319d60f846cb80b1010902ce0598d97000102ce4ed8a09016616cc00040b391c602cc2978d171126281c50185e704e6269c35b80db0c5e263433182e1046e0a1c0ef40b3940e224c68b8a030bce09cc4d386b701b61b244c6854305c21572042c5d1010902c6504841d140638dc1b5835d07820e0c0ce84e7082e27ec18085d1107a07942f68d93071e27fc271844f032a35bc35b86b30d461aa42038d991c6a26344718e49134d02be2e8883d09160f8414182c5128638dc1bc8eea8133280c2e8819d06a60f8404c89ff071a19441de83a1074e00dc22340998ba220f4094871501322822038c5d100e1029e2c38d188137031c34c409988ea238a022c09b008a11d404c4045808a269a04dcef913790266471833f12860ba404d88930ba2026204dc94304120ba419381750266088429d8a0705c62f8c25e8c42808b2c544a1816d02d20a340ce82e9008a100c15981ff0a4d016e41e80b1058a02cc4ee8d71048e38a41078e15134e06bc0d4805b11c6026c4de82f91a3a3be450185e71411026e0d481af107a02c416280b313ba38544d38e29041e35c4123805b11c6082410b850d03b202bc15f819d067e0c9c04d82db00e2180c11186e10572060c143841b1412397c4fd82c70cd1026e0d086c3139e28240e58a0680b7016c23a85b3141226f42f7832903420d0a04ac6750cbe19dc41e81e3065e0cfc1048093012a263404d81b5023a27ec2aa8ee0813702c405982c50e8a) (ReplayFast.packedGroup 6 0x1a84000401780b60dfc02f834d007e033c27d805b06a20194029808301c617cc26a806f0ada288c0028d2b01da041c40e85410626037c09782f10a2e005c06686050d6604cc0b7803b1acd01be1bf833a80bf017c4828053010601bc03a800080fb1a0c35b86c90cbe17c4170811b15b605440fe8a7280eb17c407581e514920d446f486a110b6242c45782730d6e28d401280bd11f101be02f890501d60d34037804680bf03ac02980831a2e0d3447e85f303c6107c28a885b0e0e135403580d719da104402f406f878e00fc47f4065926a242c14180c680bf14c40764053830a0002027c27b07460724047404780d60d32016c515000b0dec1bf804709ca136420c802d009e08a40058225160e1b9c326801100a600142088377007e15b409f840f00be04f41b483a1031e10ca02fc2250c9a03d40e883331b5e058a027c37b06fe011c208837709b200fc67985c714b21ac4295811909fa145c3038393040604f41d080c901ea0192016c37b06fe011c208801106ee106426c84e5082e00fc016804f19e6171c52c81190a56080c219825f01563a52027c06b044a2c1c037403f8a2a36b41698011007e021c1bb8172807f14040078eab085600fc012803d067a051a01fc0270a2900a60088405002a107c0a2837b06ee13641bf802709ca15b451180af004a0bac069826904c602b401e822501ba02e4376815d14fd0056008837b09b215dc16d802709ca13540148025007e1094205840501a61ac426284fd0232036405782630c0e1d2c7468a3d0742112c3798014807f00a4008802708220d82014c025004e00440a080d3005213f41898263052a140c74940298aee1394014837711120802013c03f09c20ddc03a8027055609a427282a10616004405680331daa080407e8888804f0dfc1bd804700fa013c2b68026809f0dec01f807d09ca0dfc023837709b2138404584110102013c02f83aa8117138436c407d89ca0dfc1bd804709b200fc03e86050792042a03ec37b007e01f4272837f008e0ddc26c84e1079202061bd808b045101f601f837709c200cc03e85cd010901f6272837f06f6011c26c8cf5044a36840958d850a8e021a03ac6a106f601d41d580750d960ddc270803f015a00cc2b6808480eb0d4426c803f0e4a02b4019839d1a2e0202013c033099613940c8818b004e074403e824303e1017e013818c807f0534272841f007e0dfc1bd804709960444008810d02260eb412d80e504b605240a18111074a0eac02f843b00e903960b8828b13bd00fe0a684e505a613940a6814906fe0dec02384cb0222065c2e785cd0bd2106420f8a4906a2027c01180330122108c008806b021a059c0728243157e1c840aa803f023e00c448b86f303561b3208fc3f501ae04b408f40e5829213941bf837b029a011c088809f02ce090c0aa841f14920d4404884cb00d6089432180e4825b04b41f740e58de601c406b816f018e0d64072419799ea0894083854701b5065613a83c4818b078c0624183918e235442b827111e502fe2e880be802b174400a408d833a023209ac5d1026902060ce80808097174402540318ba200c201dc5d1007505fe0ce821c80df1744037417b8ba2196200dc19d003505e60ce81e082ef174410a4087833a021a0b9c19d0631049e2e8812682df174418f405d8ba201720b6c19d08ad05ae0ce82d482d3174411f4057833a015a0b3c19d0dc105760ce868c82b317443a04157833a1c7a064c5d10191053e2e88810828f06741c8402f8ba200ba09ec19d09e904e62e8861c826706741aa4131833a0c8a097c5d105ad04b62e88176816f174405b41298ba21cb2092c5d107c1048e0ce825c82431744394411f8ba218ea00cc5d1003104760ce84348233067421841178ba2197208ac5d11dc1043e2e88d36821317444244101833a0c9207fc5d11db503f60ce83d681f717444f940f9833a04b207ac5d103f503b62e8880e81d7174440140e58ba21fc2071c5d11011037e2e8880681b706741b940cf8ba2202a066c5d10fc9031e2e88818818b17443fe40c18ba2206a05fc7ed020a1ffa038c071017e0dec5b140bf89762d9a038c07116cd02ee1d0843f075502ce5fa837b00e312c403840b1812209a2038cc7d00e212f45f94015810603ec3778a6f002a1d5449a40af8682037a035c42b00d61452053c0110a29028e0728252813706740bc409980c60fc463640978176098204ac4c104f9024e104874305810236126834f012e02fa042c1171daa1c6421240718a2a01c2040ced5079205ba039c1ff0b1d01c6104800080c7018c02d806b80223422031c2090136324a02dc515000101560ed81008097073c4d140438b82010a01fcd2f07c60ad2018c80d010a24da014c6bb06150046008803f055e00c40ce83770052012c28f84a51c6e137c1bf837b0ade015401e82690af6098a02ace3700fe003a01fc031033a00441bb8029009614e41bf803f00aa09a2018c19d00220ddc014804b0a4638dc018856f04160ac43a6807f0785012e18c8456805300a401fc2f3002100a6014803f06fe0044272856f009614f413684970c163b5c17c8054809700a401f801109be13942e8819d0ade14bc26a8475071216b42378d9b045a13b406c853f10923b6c11f8d591dc100a600884df06fe0dec27285d1033a15bc26a804b074a))) (q (ReplayFast.packedGroup 6 0x1adc01a802d10dd00d600b82f9068a06dc6cd85cd041226d476b80ab0202172c0f28035017a00b44b24035802e0be41a281b71b3608242e5896d005b1d2c190864b0526019c0b682448057005c4b4820902be09a404180ea804f0f1c063401f812a36d405340158002024400a82f9006200b200ac015000200c4009809104890056009803104d202b400082f3029a007c00a8275042e038400380f4802b00040188014803f05340188269015a0174000830105d2040c013820f002b0054120400780023b5c01a801f1a2e001420e8411083e004c00e8031009e00dc0308071000e2a24021802b049a00ca015c02b008a0262021c013000a00d41c0841d003a013c2bc841100a2010a038c01d1a2e00d4018801f00de02b400980010c7a0904107808480df004c02d406180260abc02d404f800a109c01ac005083a004c00880150cde00d412f80a5009d010e009800500220e0400e841d146610440f78d5108e202a404e81370b960e840b0885300ea0e5a01bc013002215e4318402d80260912014cee501e1008e009808e803b367c0dd846f054e07d42fd85b502d60d9c05d401386fe0df401889e4800b0004009837b006200141cf837d04820074011801f0ae20be417482ff04c600a401b802d095900de5c984bd17a100b61f68cb7097a3012014c5211552065415380eb01b2038c03e80de8047004c17f82e906020be40188005073e02b42db80a3003100761be80290025006607f807b00c20204037884500660b92009c37b0062008a002c031003a098c1bd839b006e0df41ba8013000a02bc00e80ad006e0e6c1318375002603c41be809f06f60e7c084802d03d6022c6f780ef003209040808ebb0126083c0898026805b007405680370736098c1ba801301f603c41cf8357022e02dc196802d00f1007600e841f06fa02b4131839f0d960a9c1bd8023055e0114021807101ca09340df4043854e0e7c365837b06fa010a038c37b015a00741be841f054e0e7c3658023055e011400080c3020e0414086404580e200ac00f80d7017d008e1be805a803b098c1be841f003a011400f8001083e0df41bd80ad073e1b2c15380c300860314086401d815a00dc74a80230039031608280e2818718f4120820f073e1b2c15380ad006e007c042c085008500b61cf84bd005902461bf8014811b11d444d810a80870004120820f003e016c04880ad0156030c31e82db06020bfc046805d0066045408c845f030e18dc31a86390d9219cc36e86c30086031208cc08100c2127c03740c386020bfc174805d004d021618082ff011a00cc08a8105010a227c06186610101045e05a89e701f6117c05b40af85f20002002c005015d04560028182817f001405f4113800a04d2025c00500950446002817a814b0014052410f800a124a086c00502d1042e0028960821300140ac4107800a142207fc005029d03f60028192805f001401740b7800a02da07dc005025103c6002812481df001409040ed800a2682075c005022d0396002811481c7001408740df800a042206ec0051d9d036600280fe819f001407d40cd800a182a065c00512dd03260028870818f00144b940c5800a2742061c00510f10306002897c8167001406040a7800a25aa04bc00512f5025600288c4811300144b34085800a2212040c005115901ee00289d280df00144ce406b800a25fa030c005144d00fe0028978802701ec0408e37077a004a01cc03104c500ce00289b080630824000401f800a007a016c02d1826004460784b1182100b62978088805302b4011c14d055e005408182ab04820c0417c82e904d20e7c107805d0b6e008c013c005021e03fc24f8116804721140118005136202ca011c0150129007604f80ad0066053476a82af00460054081801700a6007455f82630702091c12881eb00ae009c68b842480030014000401d80a6005c1ba80ad0066053476a82a1055e008c0818dc5157e098c07880ef048e094401484d106de396c00e84248053014c00b80db0c32119c0138d1706960b9c212806f1d2e018406180bb0245009e0028176802b00141bd8015004600e41d583a5004e00941bb8029002e014c2748e131a9e1c340c48153098e025c34080848053082400a402786ee38dc1048016802b0dec008866e800b1454014837b000a009c1bf85190022031401683a509b200fc0538cf51aea10cc6a6861900620a4400a4031805a00fc002802706fe14640538d750866004420f806b1b5a176c01840c59492001200ac005083e1384035803f1b5a245c09c83c70a15001600a84e1018e0012016c51506fe00b2053cdad002d00b628a8029005901be1ce806e805b06140164005800a1092022c25f057900b60538045018e00b2022cdad002e140c062825f00460112063cdad1bfa005a062c515004e0af2016c02d084902be122812080b7091402d408f811e00445ae84b116bd023e5af84b916c1022e216830100a5021e17a817e81070ba40bc407f80fe005a009c0130195020625281728093085c0244075876e055a00cc01903ce03140934073837e186a037c13108ed01964da807280bf0044122404786b600f200bc01700b500ee3258e1101b5005e000802900021454000803b0002041c1898016807734ac037401780be005c14180010d4200fc494804711120f1c0b74017802e) (q (ReplayFast.packedGroup 5 0x4c66882408007000c0028ec68007000400b82a3040a000c005823305420be417482ff0602135455f89ef154a001c1bb816d052e226c102801313de26d471480470986006c02b80631d1e042401780cf006603f417840178006004c102823d0432005c29189ef01b5005e10282bd040a000c009823d042e0192006c01500220af2005c001040a004c001824504820a8401c8195052e00f431f4003802e000c18082f905d20bfc10282870016135407280e301b203ac03b857301be17ac00e808d0031002e00982050b35000e00b801300160814122823d0996148c06d801f04560604001800d0e9606e200fc2050026002c154801f0479002e10282bd01e6004c122823d0996008c115800b007202e401d80688047081415e8013047a086c032401f851a004c102803d003e027c39f401f859a0402007c0e301d6036408680ff1d5a0392004c017001e3764004400f812e005c007801f060e002600480ca801f025c0048023001e25c2011c017060e00b404b4009801201ac00e8097001f005c0e58027008500260078009012a00ac06480b303c60b1401180c105c614cc2cc80a70afe0ca41e58453036600fa011c41d001f002404a802b0192165c00b8097001e007c0b28e11058a052c35b862f0412299c0438301023a02240e9805900b5002601580c90012022416e8023163e025a011c02b01920b1475480348013008c01580c9002e00dc004805904123bac12280c106f60b8c214402385d2005a004c009012e00ac0648023002d00de004809700560324059801701ae008e174802305c600d620e80c0801305d42cb80b3002e003c05080088057108c2cb8035083e025a007c02b01fe00ac053800f0166032c076809515ea056c06a8358805700ac01b8017012e0c1c00f40379bb2005a013c027006d010e04580d9006e324400b4037806e005c6cb80ca806f0cfc06c80b3067e038c1718475012a03441624027804e005c17f8036804f00d400b820908ea00b42f8852f058a0254065806d0d6e1b2407380890276029c0588026806f00547764035805a007c07f402d803e00ae0358d97002d009e193815b03560b1200fc0b30012003e44d80168013025422e801700120364104800f05b60bfc0718055163e00aa007c00901b201fc22e81e5002e00b401380d70196008c00782df05c60224071809b003e1242016c0170412036422e8597021e09e435b804b0d9209a404180eb00fa038c0888543002e0ff426a88208013005c17c807f1b363b5c2e580ab00720d140db81bb005a009c34483c306da0022016c01705f20d140db8d9b0412172c4ed845d03ca17b42cb810f04f2) (ReplayFast.packedGroup 4 0x188001001a0012000c0af002a000400283770072137c2738233047200441bd82ff05d2034c3848003008e00ac21284010012005c327800a800b004c0028039000207e476b4005815e00140098eeb00a50016002803100dd001600a8025005200d429781410072001400082e90026090400380ad0156003c0228027004200ac016803d01ba0102007c9b5084a03e407a8039019a003c01780190036010c0cf80e9016a11dc00f8072801f009c0108037005600b41248022800f007400385791466003c01f81ef006500d6012802904d200e44da80d300020ba400980050482011c21280ad015603d407c8049006a120401d4047800e104401583e3000500a64108000801f09ac007400980520022003c007001101160498008808705f4004403f84d6102201ec26b021900ee135826e806f09ac07f4035809a0022001c00301ed00ce13581a2805f2afc004402d84d603aa015c26b01c9009e13580e2804709ac06f402184d6036200fc003172d006e13a8008803309dc004401780062f72005cc030007000400a800b040a004c001805f0571002e26180170022002c102866e802f12f4005801316d6008410386490cae002c00982050702018c15680d70509002e002820506f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23675 : (runProg 6 (evenMask 217) (s23675,get4 s23675 0) p23675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h50 h56 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u51 := (R u50 (R u49 Z2509 49) 50)
  have u53 := (R u50 (R u49 Z2510 49) 50)
  have u57 := (R u50 (R u49 Z2511 49) 50)
  have u33 := (R u50 (R u49 Z2512 49) 50)
  have u17 := (R u50 (R u49 Z2513 49) 50)
  have u114 := (R u50 Z2541 50)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23675 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4767,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2189,Z7256,Z2189,Z2189⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z226 65),Z5007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),Z6170,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7732 u94 94) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3642⟩,⟨⟨Z455,(R (R Z5215 u20 20) u106 106),Z455,Z455⟩,⟨(R u90 Z1435 90),Z6567,(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R u127 Z2840 127),Z4044⟩,⟨⟨Z693,Z5600,Z693,Z693⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6985 u94 94) u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u63 Z3140 63),Z4472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4836,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z963,(R Z5867 u56 56),Z963,Z963⟩,⟨(R u108 Z2287 108),Z7422,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3373⟩,⟨⟨(R u86 Z287 86),(R Z5048 u56 56),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1317 90),Z6232,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2531 113),(R Z7766 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3718⟩,⟨⟨(R u79 Z539 79),(R Z5254 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1496 u94 94),(R (R Z6647 u104 104) u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2946 113),Z4120⟩,⟨⟨(R Z722 u94 94),Z5659,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z7101,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,Z3196,Z4552⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4890,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1019 u88 88),Z5998,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2342,(R Z7639 u94 94),Z2342,Z2342⟩,Z3463⟩,⟨⟨(R u79 Z341 79),(R Z5071 u20 20),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,Z6336,Z1343,Z1343⟩,⟨(R u50 (R u49 Z2550 49) 50),(R (R Z7830 u104 104) u118 118),(R u50 (R u49 Z2550 49) 50),(R u50 (R u49 Z2550 49) 50)⟩,Z3823⟩,⟨⟨Z593,(R (R Z5294 u20 20) u106 106),Z593,Z593⟩,⟨(R u24 Z1617 24),Z6714,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u63 Z3024 63),(R Z4208 u20 20)⟩,⟨⟨(R u79 Z747 79),(R Z5737 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2027 u104 104),Z7131,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3237 63),Z4678⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4930 u20 20) u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),Z6063,(R (R (R u86 Z1123 86) u88 88) u94 94),(R (R (R u86 Z1123 86) u88 88) u94 94)⟩,⟨(R Z2372 u38 38),(R Z7689 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3578⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5174 u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1404,(R Z6524 u94 94),Z1404,Z1404⟩,(R u100 Z2690 100),Z3880⟩,⟨⟨(R u79 Z645 79),(R (R Z5311 u20 20) u56 56),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u51 51),Z6828,(R (R (R Z1786 u33 33) u36 36) u51 51),(R (R (R Z1786 u33 33) u36 36) u51 51)⟩,(R Z3096 u44 44),Z4348⟩,⟨⟨(R u15 Z765 15),Z5824,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2131 u106 106),(R Z7225 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3259 127),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4773 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u86 Z901 86) 90),(R (R Z5851 u56 56) u106 106),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R u108 Z2217 108),(R (R Z7276 u104 104) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z237 65),Z5032,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1257 u17 17) u26 26) u57 57),(R Z6190 u94 94),(R (R (R Z1257 u17 17) u26 26) u57 57),(R (R (R Z1257 u17 17) u26 26) u57 57)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7742,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3649⟩,⟨⟨(R Z483 u26 26),(R Z5220 u20 20),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1439,(R Z6596 u118 118),Z1439,Z1439⟩,(R u127 Z2849 127),Z4064⟩,⟨⟨Z697,Z5628,Z697,Z697⟩,⟨(R (R (R Z1894 u33 33) u38 38) u53 53),Z7026,(R (R (R Z1894 u33 33) u38 38) u53 53),(R (R (R Z1894 u33 33) u38 38) u53 53)⟩,(R u127 Z3154 127),Z4496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4851,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z5954,Z967,Z967⟩,⟨Z2300,Z7478,Z2300,Z2300⟩,Z3418⟩,⟨⟨(R u102 Z291 102),Z5053,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1324 90),(R Z6250 u94 94),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2537 113),Z7786,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3733⟩,⟨⟨(R u79 Z551 79),(R Z5260 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,Z6669,Z1504,Z1504⟩,(R u113 Z2955 113),Z4144⟩,⟨⟨(R u15 Z728 15),(R Z5692 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7114,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3201,Z4636⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4898 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1046 u17 17) u22 22) u53 53),Z6008,(R (R (R Z1046 u17 17) u22 22) u53 53),(R (R (R Z1046 u17 17) u22 22) u53 53)⟩,⟨Z2347,Z7646,Z2347,Z2347⟩,Z3491⟩,⟨⟨Z349,(R Z5131 u106 106),Z349,Z349⟩,⟨Z1375,Z6440,Z1375,Z1375⟩,⟨(R u113 Z2623 113),(R Z7851 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3860⟩,⟨⟨(R u108 Z604 108),(R Z5298 u20 20),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1655 u94 94),(R Z6737 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z3049 127),(R Z4232 u20 20)⟩,⟨⟨(R u79 Z751 79),(R Z5744 u56 56),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z7144,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,(R u63 Z3247 63),Z4692⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4934 u20 20) u56 56),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),Z6088,(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,⟨(R u102 Z2382 102),(R (R Z7695 u94 94) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3593⟩,⟨⟨(R u1 Z414 1),Z5179,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1422 90),Z6538,(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R Z2695 u114 114),Z3886⟩,⟨⟨(R u79 Z656 79),Z5443,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1796 100),Z6842,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u108 Z3107 108),Z4364⟩,⟨⟨(R u79 Z785 79),Z5828,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2141,(R Z7236 u118 118),Z2141,Z2141⟩,Z3264,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4779 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z940 u17 17) u20 20) u51 51),Z5856,(R (R (R Z940 u17 17) u20 20) u51 51),(R (R (R Z940 u17 17) u20 20) u51 51)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7288 u118 118),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3320⟩,⟨⟨Z247,(R Z5038 u106 106),Z247,Z247⟩,⟨(R u90 Z1265 90),Z6202,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2477 u44 44),(R Z7750 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3668⟩,⟨⟨(R u90 Z497 90),(R Z5239 u20 20),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1454,Z6608,Z1454,Z1454⟩,(R (R Z2906 u104 104) u118 118),Z4092⟩,⟨⟨Z708,Z5638,Z708,Z708⟩,⟨(R u102 Z1901 102),Z7043,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3165 127),Z4512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,Z5970,Z1000,Z1000⟩,⟨Z2319,Z7596,Z2319,Z2319⟩,Z3437⟩,⟨⟨(R u15 Z308 15),(R Z5060 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1334 90),(R Z6288 u118 118),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u50 (R u49 Z2542 49) 50),Z7807,(R u50 (R u49 Z2542 49) 50),(R u50 (R u49 Z2542 49) 50)⟩,Z3756⟩,⟨⟨Z562,(R (R Z5265 u20 20) u56 56),Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6696 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u50 Z2976 50),Z4168⟩,⟨⟨(R u15 Z734 15),(R Z5706 u56 56),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1989,(R (R Z7121 u94 94) u104 104),Z1989,Z1989⟩,(R (R Z3225 u94 94) u118 118),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4910,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R Z6024 u118 118),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2352,(R Z7669 u104 104),Z2352,Z2352⟩,Z3521⟩,⟨⟨(R u24 Z365 24),(R Z5141 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1388,(R Z6466 u104 104),Z1388,Z1388⟩,(R u113 Z2636 113),Z3866⟩,⟨⟨(R u108 Z611 108),(R Z5302 u20 20),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6757 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3061 127),(R Z4246 u20 20)⟩,⟨⟨(R u79 Z757 79),(R Z5750 u56 56),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R (R Z7156 u104 104) u118 118),Z2083,Z2083⟩,(R u127 Z3251 127),Z4708⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4963 u56 56),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1136 24),Z6106,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u102 Z2389 102),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3614⟩,⟨⟨(R u65 Z437 65),Z5189,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,Z6555,Z1426,Z1426⟩,(R u113 Z2744 113),Z4000⟩,⟨⟨(R u79 Z660 79),Z5463,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z6882,Z1808,Z1808⟩,(R u108 Z3113 108),Z4440⟩,⟨⟨(R u79 Z790 79),Z5834,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2145,(R Z7244 u94 94),Z2145,Z2145⟩,(R u63 Z3270 63),(R Z4751 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4783 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,(R Z5860 u56 56),Z950,Z950⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7292 u118 118),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3352⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5042,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1277,Z6224,Z1277,Z1277⟩,⟨(R u108 Z2493 108),(R Z7757 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3691⟩,⟨⟨Z512,(R (R Z5244 u20 20) u56 56),Z512,Z512⟩,⟨Z1471,(R Z6639 u104 104),Z1471,Z1471⟩,(R (R Z2910 u88 88) u104 104),Z4104⟩,⟨⟨(R Z718 u94 94),Z5648,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u102 Z1955 102),Z7052,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3183,Z4536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1011,Z5990,Z1011,Z1011⟩,⟨Z2329,(R Z7633 u94 94),Z2329,Z2329⟩,Z3456⟩,⟨⟨(R u79 Z331 79),(R Z5067 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1338 90),Z6302,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u50 (R u49 Z2546 49) 50),(R Z7822 u104 104),(R u50 (R u49 Z2546 49) 50),(R u50 (R u49 Z2546 49) 50)⟩,Z3762⟩,⟨⟨(R Z587 u44 44),(R Z5288 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6708,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u90 Z2998 90),Z4184⟩,⟨⟨(R u79 Z743 79),(R Z5729 u56 56),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,(R Z7127 u94 94),Z2016,Z2016⟩,(R (R Z3229 u94 94) u118 118),(R (R Z4664 u56 56) u106 106)⟩⟩,⟨⟨⟨Z141,Z4920,Z141,Z141⟩,⟨Z1063,Z6038,Z1063,Z1063⟩,⟨Z2360,(R Z7683 u118 118),Z2360,Z2360⟩,Z3553⟩,⟨⟨(R Z400 u88 88),Z5166,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,(R Z6494 u94 94),Z1393,Z1393⟩,(R u100 Z2679 100),Z3875⟩,⟨⟨(R u15 Z620 15),(R (R Z5307 u20 20) u56 56),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6819,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,Z3071,Z4324⟩,⟨⟨(R u15 Z761 15),(R Z5818 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2121,Z7171,Z2121,Z2121⟩,(R u127 Z3255 127),Z4718⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4988 u56 56),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,Z6156,Z1171,Z1171⟩,⟨Z2401,(R (R Z7728 u94 94) u118 118),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u65 Z447 65),(R Z5209 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1431 90),Z6560,(R u90 Z1431 90),(R u90 Z1431 90)⟩,Z2806,Z4028⟩,⟨⟨Z688,(R Z5500 u56 56),Z688,Z688⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6900,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z3119,Z4456⟩,⟨⟨(R u79 Z794 79),(R Z5839 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2155,Z7251,Z2155,Z2155⟩,(R u127 Z3292 127),Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4769 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5847 u56 56) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2210 u44 44),(R Z7258 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z227 65),Z5008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1190 24),Z6174,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7735,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3644⟩,⟨⟨Z459,(R Z5216 u20 20),Z459,Z459⟩,⟨(R u90 Z1436 90),Z6568,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u127 Z2841 127),Z4048⟩,⟨⟨Z694,(R Z5601 u106 106),Z694,Z694⟩,⟨Z1871,Z6995,Z1871,Z1871⟩,(R u127 Z3151 127),Z4484⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4838,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z964,(R Z5869 u56 56),Z964,Z964⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7423 u94 94),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3378⟩,⟨⟨(R u102 Z288 102),Z5050,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1318 90),Z6234,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2532 113),Z7767,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3719⟩,⟨⟨(R u79 Z543 79),(R (R Z5255 u20 20) u56 56),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1497 u94 94),(R (R Z6648 u104 104) u118 118),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2947 113),(R Z4124 u20 20)⟩,⟨⟨(R Z723 u94 94),(R Z5660 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7106,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3197,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4891 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1021 u88 88),Z6000,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2343,(R (R Z7641 u94 94) u118 118),Z2343,Z2343⟩,Z3465⟩,⟨⟨(R u79 Z343 79),(R Z5072 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z6404,Z1364,Z1364⟩,⟨(R u50 (R u49 Z2551 49) 50),(R (R Z7832 u104 104) u118 118),(R u50 (R u49 Z2551 49) 50),(R u50 (R u49 Z2551 49) 50)⟩,Z3854⟩,⟨⟨(R u108 Z595 108),(R (R (R Z5295 u20 20) u56 56) u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1629,Z6719,Z1629,Z1629⟩,(R u63 Z3025 63),(R Z4212 u20 20)⟩,⟨⟨(R u79 Z748 79),Z5738,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2028 u104 104),(R Z7135 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3238 63),Z4680⟩⟩,⟨⟨⟨Z175,(R Z4931 u20 20),Z175,Z175⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),Z6072,(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,⟨(R u102 Z2376 102),(R (R Z7690 u94 94) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3579⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5175 u56 56) u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1413,(R (R Z6528 u94 94) u118 118),Z1413,Z1413⟩,Z2691,Z3881⟩,⟨⟨(R u79 Z646 79),(R Z5312 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6829 u94 94),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z3097 u44 44),Z4352⟩,⟨⟨(R u15 Z766 15),(R Z5825 u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2133 u106 106),(R Z7227 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3260 127),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4776 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z904 90),Z5853,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u108 Z2218 108),Z7279,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3316⟩,⟨⟨(R u65 Z238 65),(R Z5033 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1259 u17 17) u26 26) u57 57),Z6194,(R (R (R Z1259 u17 17) u26 26) u57 57),(R (R (R Z1259 u17 17) u26 26) u57 57)⟩,⟨Z2454,Z7744,Z2454,Z2454⟩,Z3661⟩,⟨⟨(R Z484 u26 26),(R Z5221 u20 20),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1445,Z6599,Z1445,Z1445⟩,(R u127 Z2850 127),Z4072⟩,⟨⟨Z702,Z5630,Z702,Z702⟩,⟨(R (R (R Z1896 u33 33) u38 38) u53 53),(R Z7034 u118 118),(R (R (R Z1896 u33 33) u38 38) u53 53),(R (R (R Z1896 u33 33) u38 38) u53 53)⟩,(R u127 Z3162 127),Z4500⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4852 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5956,Z969,Z969⟩,⟨Z2313,Z7485,Z2313,Z2313⟩,Z3420⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z5054 u56 56),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u90 Z1328 90),Z6256,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2538 113),(R Z7794 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3735⟩,⟨⟨(R u79 Z555 79),(R (R Z5261 u20 20) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6672,Z1510,Z1510⟩,(R u113 Z2958 113),Z4148⟩,⟨⟨(R u15 Z730 15),Z5693,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7116 u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,Z3209,(R Z4640 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4901 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),Z6016,(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨Z2348,Z7648,Z2348,Z2348⟩,Z3495⟩,⟨⟨Z353,Z5134,Z353,Z353⟩,⟨Z1381,(R Z6444 u118 118),Z1381,Z1381⟩,⟨(R u113 Z2624 113),(R Z7852 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3861⟩,⟨⟨(R u108 Z606 108),(R Z5299 u20 20),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6752,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u127 Z3051 127),(R Z4236 u20 20)⟩,⟨⟨(R u79 Z753 79),(R Z5747 u56 56),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z7146,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3248 127),Z4696⟩⟩,⟨⟨⟨Z181,(R Z4935 u20 20),Z181,Z181⟩,⟨Z1129,Z6092,Z1129,Z1129⟩,⟨(R u102 Z2383 102),(R Z7696 u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3595⟩,⟨⟨(R u1 Z415 1),Z5183,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1423 90),(R Z6543 u104 104),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u113 Z2738 113),Z3976⟩,⟨⟨(R u79 Z657 79),(R Z5451 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1797 100),(R Z6846 u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3108,Z4368⟩,⟨⟨(R u79 Z786 79),(R Z5829 u56 56),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2142,Z7237,Z2142,Z2142⟩,(R u63 Z3265 63),Z4747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4780 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z941 u17 17) u20 20) u51 51),(R Z5857 u56 56),(R (R (R Z941 u17 17) u20 20) u51 51),(R (R (R Z941 u17 17) u20 20) u51 51)⟩,⟨(R u108 Z2274 108),Z7289,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3325⟩,⟨⟨Z258,(R (R Z5039 u56 56) u106 106),Z258,Z258⟩,⟨(R u90 Z1267 90),(R Z6206 u104 104),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2478,(R (R Z7752 u104 104) u118 118),Z2478,Z2478⟩,Z3680⟩,⟨⟨(R u90 Z499 90),(R (R Z5240 u20 20) u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1456,Z6620,Z1456,Z1456⟩,(R (R Z2907 u88 88) u118 118),(R Z4096 u106 106)⟩,⟨⟨Z710,(R Z5640 u56 56),Z710,Z710⟩,⟨(R u102 Z1905 102),(R Z7046 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3166 127),Z4524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z5978,Z1005,Z1005⟩,⟨Z2326,Z7622,Z2326,Z2326⟩,Z3451⟩,⟨⟨(R u15 Z309 15),(R Z5061 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 Z1335 90) u94 94),Z6290,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u50 (R u49 Z2543 49) 50),Z7814,(R u50 (R u49 Z2543 49) 50),(R u50 (R u49 Z2543 49) 50)⟩,Z3758⟩,⟨⟨Z565,(R Z5266 u20 20),Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6700,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2977,Z4172⟩,⟨⟨(R u15 Z737 15),Z5707,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2001,(R Z7124 u94 94),Z2001,Z2001⟩,(R Z3226 u94 94),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4916,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),Z6027,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2354,(R (R Z7671 u104 104) u118 118),Z2354,Z2354⟩,Z3524⟩,⟨⟨Z366,Z5144,Z366,Z366⟩,⟨Z1389,(R Z6468 u104 104),Z1389,Z1389⟩,Z2645,Z3868⟩,⟨⟨Z612,(R Z5303 u20 20),Z612,Z612⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6762 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3062 127),(R Z4248 u20 20)⟩,⟨⟨Z758,(R Z5751 u56 56),Z758,Z758⟩,⟨Z2084,(R Z7157 u104 104),Z2084,Z2084⟩,(R u127 Z3252 127),(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4983,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1155,(R Z6128 u94 94),Z1155,Z1155⟩,⟨Z2390,(R (R Z7717 u94 94) u104 104),Z2390,Z2390⟩,Z3615⟩,⟨⟨(R u65 Z440 65),(R Z5190 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,Z6556,Z1428,Z1428⟩,(R u113 Z2745 113),Z4008⟩,⟨⟨Z669,(R Z5485 u56 56),Z669,Z669⟩,⟨Z1817,(R Z6883 u118 118),Z1817,Z1817⟩,(R u108 Z3114 108),(R Z4444 u106 106)⟩,⟨⟨(R u79 Z791 79),(R Z5835 u56 56),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2146,(R Z7245 u94 94),Z2146,Z2146⟩,(R u63 Z3271 63),Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4810 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z951,(R Z5863 u56 56),Z951,Z951⟩,⟨(R u108 Z2278 108),Z7356,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3355⟩,⟨⟨(R u86 Z281 86),Z5043,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1280,(R Z6226 u118 118),Z1280,Z1280⟩,⟨(R u108 Z2499 108),Z7758,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3697⟩,⟨⟨(R u15 Z518 15),(R Z5245 u20 20),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R Z6643 u104 104),Z1490,Z1490⟩,(R (R (R Z2911 u88 88) u104 104) u118 118),Z4108⟩,⟨⟨Z719,(R Z5650 u56 56),Z719,Z719⟩,⟨(R u102 Z1957 102),Z7058,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3186,Z4540⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4885 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1012,Z5991,Z1012,Z1012⟩,⟨Z2330,(R Z7634 u94 94),Z2330,Z2330⟩,Z3458⟩,⟨⟨(R u79 Z334 79),(R Z5068 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z6306 u94 94),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u50 (R u49 Z2547 49) 50),(R Z7827 u104 104),(R u50 (R u49 Z2547 49) 50),(R u50 (R u49 Z2547 49) 50)⟩,Z3763⟩,⟨⟨(R Z588 u44 44),(R (R Z5289 u20 20) u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6710 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u90 Z3004 90),Z4188⟩,⟨⟨(R u79 Z744 79),Z5730,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2022,Z7128,Z2022,Z2022⟩,(R u63 Z3232 63),(R Z4668 u106 106)⟩⟩,⟨⟨⟨Z146,(R Z4922 u20 20),Z146,Z146⟩,⟨Z1064,Z6056,Z1064,Z1064⟩,⟨Z2361,Z7684,Z2361,Z2361⟩,Z3557⟩,⟨⟨(R Z401 u104 104),Z5168,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,(R (R Z6506 u94 94) u104 104),Z1394,Z1394⟩,(R u100 Z2681 100),Z3876⟩,⟨⟨(R u15 Z621 15),(R Z5308 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6822 u104 104),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R Z3092 u44 44),Z4328⟩,⟨⟨(R u15 Z762 15),(R Z5819 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2122,(R Z7172 u118 118),Z2122,Z2122⟩,(R u127 Z3256 127),Z4720⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4997,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z6160,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7729 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3620⟩,⟨⟨(R u65 Z449 65),(R Z5210 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1432 90),(R Z6562 u118 118),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u63 Z2826 63),Z4032⟩,⟨⟨Z689,(R Z5503 u56 56),Z689,Z689⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6910 u104 104),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z3124,(R Z4460 u56 56)⟩,⟨⟨Z810,(R (R Z5840 u56 56) u106 106),Z810,Z810⟩,⟨Z2156,Z7253,Z2156,Z2156⟩,(R u127 Z3293 127),Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4771 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5849 u106 106),Z864,Z864⟩,⟨(R Z2212 u44 44),(R Z7272 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z232 65),(R Z5009 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u24 (R (R Z1205 u20 20) u22 22) 24) u56 56),Z6182,(R (R u24 (R (R Z1205 u20 20) u22 22) 24) u56 56),(R (R u24 (R (R Z1205 u20 20) u22 22) 24) u56 56)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7737,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3645⟩,⟨⟨Z472,(R Z5218 u20 20),Z472,Z472⟩,⟨Z1437,(R Z6575 u104 104),Z1437,Z1437⟩,(R u127 Z2846 127),Z4052⟩,⟨⟨Z695,Z5604,Z695,Z695⟩,⟨(R (R (R Z1892 u33 33) u38 38) u53 53),Z7000,(R (R (R Z1892 u33 33) u38 38) u53 53),(R (R (R Z1892 u33 33) u38 38) u53 53)⟩,(R u127 Z3152 127),(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4846 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z965,(R Z5870 u56 56),Z965,Z965⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z7434 u94 94),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3412⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z5051 u56 56),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u90 Z1322 90),Z6242,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2534 113),(R Z7768 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3722⟩,⟨⟨(R u79 Z544 79),(R Z5256 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,Z6664,Z1499,Z1499⟩,(R u113 Z2952 113),Z4132⟩,⟨⟨(R u15 Z726 15),Z5661,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7108,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z3198,Z4628⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4894,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1022 u88 88),(R Z6002 u104 104),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2344,(R Z7642 u94 94),Z2344,Z2344⟩,Z3467⟩,⟨⟨(R u79 Z344 79),(R Z5099 u56 56),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z6410,Z1366,Z1366⟩,⟨(R u113 Z2621 113),(R Z7842 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3858⟩,⟨⟨(R u108 Z601 108),(R (R Z5296 u20 20) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6720 u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u63 Z3037 63),(R Z4224 u20 20)⟩,⟨⟨(R u79 Z749 79),Z5739,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2029,Z7136,Z2029,Z2029⟩,(R u63 Z3239 63),(R Z4684 u56 56)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4932 u20 20),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z6075 u104 104),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2377,(R Z7691 u94 94),Z2377,Z2377⟩,Z3581⟩,⟨⟨Z406,(R Z5177 u106 106),Z406,Z406⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z6532 u94 94),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,(R u100 Z2692 100),Z3882⟩,⟨⟨(R u79 Z647 79),Z5431,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R Z6832 u94 94) u104 104),(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R (R Z1788 u33 33) u36 36) u51 51)⟩,Z3099,Z4356⟩,⟨⟨(R u15 Z767 15),Z5826,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2134 u106 106),Z7228,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3261 127),(R Z4734 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4777 u20 20) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z5854 u56 56),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R u108 Z2219 108),Z7282,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3317⟩,⟨⟨(R u65 Z239 65),Z5034,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),Z6196,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2475 u44 44),Z7747,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3663⟩,⟨⟨(R u90 Z488 90),(R Z5235 u20 20),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1447,(R Z6603 u104 104),Z1447,Z1447⟩,(R u127 Z2852 127),Z4076⟩,⟨⟨Z704,(R (R Z5635 u56 56) u106 106),Z704,Z704⟩,⟨(R u102 Z1899 102),Z7035,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3163 127),(R Z4504 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,Z5958,Z998,Z998⟩,⟨Z2317,(R Z7488 u118 118),Z2317,Z2317⟩,Z3432⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5055 u56 56),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u90 Z1329 90),Z6284,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2539 113),(R Z7802 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3739⟩,⟨⟨(R u79 Z556 79),(R Z5262 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z6691,Z1516,Z1516⟩,Z2961,Z4160⟩,⟨⟨(R u15 Z731 15),Z5694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,Z7117,Z1977,Z1977⟩,Z3215,Z4644⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4902 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),Z6020,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2349,(R Z7650 u118 118),Z2349,Z2349⟩,Z3498⟩,⟨⟨(R u24 Z356 24),(R Z5135 u56 56),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1382,Z6454,Z1382,Z1382⟩,(R u113 Z2633 113),Z3863⟩,⟨⟨(R u108 Z607 108),(R (R Z5300 u20 20) u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1657 u88 88),(R Z6753 u94 94),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z3056 127),(R Z4240 u20 20)⟩,⟨⟨(R u79 Z754 79),Z5748,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z7151,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,(R u127 Z3249 127),(R Z4700 u56 56)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4936 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z1130 24),(R Z6096 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2384,(R (R Z7712 u94 94) u104 104),Z2384,Z2384⟩,Z3596⟩,⟨⟨(R u1 Z426 1),Z5186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1424 90),Z6546,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2739 113),Z3980⟩,⟨⟨(R u79 Z658 79),Z5452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1798 100),(R Z6868 u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u108 Z3109 108),Z4424⟩,⟨⟨(R u79 Z787 79),Z5831,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2143,(R Z7238 u94 94),Z2143,Z2143⟩,(R u63 Z3267 63),(R Z4748 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4781 u20 20) u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z948,Z5858,Z948,Z948⟩,⟨(R u108 Z2275 108),(R Z7290 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3326⟩,⟨⟨(R Z269 u38 38),(R Z5040 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1268 90),Z6210,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2479 u44 44),(R Z7753 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3689⟩,⟨⟨(R u90 Z502 90),(R Z5241 u20 20),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1468,(R Z6624 u118 118),Z1468,Z1468⟩,(R (R (R Z2908 u88 88) u104 104) u118 118),Z4098⟩,⟨⟨Z712,Z5643,Z712,Z712⟩,⟨(R u102 Z1906 102),Z7047,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3175,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4876 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,Z5982,Z1006,Z1006⟩,⟨Z2327,Z7631,Z2327,Z2327⟩,Z3452⟩,⟨⟨(R u15 Z320 15),(R Z5062 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 Z1336 90) u94 94),Z6292,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u50 (R u49 Z2544 49) 50),(R Z7815 u118 118),(R u50 (R u49 Z2544 49) 50),(R u50 (R u49 Z2544 49) 50)⟩,Z3759⟩,⟨⟨Z568,(R Z5267 u20 20),Z568,Z568⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6702 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u50 Z2979 50),Z4176⟩,⟨⟨(R u15 Z741 15),Z5726,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2002,(R Z7125 u94 94),Z2002,Z2002⟩,(R (R Z3227 u94 94) u118 118),(R Z4658 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4917,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),Z6032,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2355,(R Z7676 u118 118),Z2355,Z2355⟩,Z3536⟩,⟨⟨(R u24 Z369 24),(R Z5145 u56 56),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1390,Z6472,Z1390,Z1390⟩,Z2647,Z3873⟩,⟨⟨Z618,(R (R Z5304 u20 20) u56 56),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6808,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3063 127),(R Z4252 u20 20)⟩,⟨⟨(R u15 Z759 15),Z5752,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2090,Z7162,Z2090,Z2090⟩,(R u127 Z3253 127),Z4714⟩⟩,⟨⟨⟨Z188,(R Z4984 u106 106),Z188,Z188⟩,⟨Z1167,Z6130,Z1167,Z1167⟩,⟨(R u102 Z2394 102),(R Z7722 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3616⟩,⟨⟨(R u65 Z441 65),(R Z5191 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1429,Z6558,Z1429,Z1429⟩,(R Z2750 u118 118),Z4020⟩,⟨⟨Z671,(R (R Z5491 u56 56) u106 106),Z671,Z671⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6891,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u108 Z3116 108),Z4448⟩,⟨⟨(R u79 Z792 79),(R Z5836 u56 56),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2153,(R (R Z7246 u94 94) u118 118),Z2153,Z2153⟩,(R u63 Z3274 63),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,Z5864,Z952,Z952⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7413,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3357⟩,⟨⟨(R u102 Z282 102),(R Z5044 u56 56),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1287,(R Z6228 u118 118),Z1287,Z1287⟩,⟨(R Z2504 u104 104),(R Z7764 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3710⟩,⟨⟨(R u15 Z519 15),(R Z5246 u20 20),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R Z6644 u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2940 113),(R Z4112 u56 56)⟩,⟨⟨(R Z720 u94 94),(R Z5651 u56 56),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1959 102),Z7062,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3194,(R Z4544 u56 56)⟩⟩,⟨⟨⟨Z87,(R (R Z4886 u56 56) u106 106),Z87,Z87⟩,⟨(R Z1017 u88 88),Z5992,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2339,(R Z7635 u94 94),Z2339,Z2339⟩,Z3460⟩,⟨⟨(R u79 Z335 79),(R Z5069 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 Z1340 90) u94 94),Z6310,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u50 (R u49 Z2548 49) 50),(R (R Z7828 u104 104) u118 118),(R u50 (R u49 Z2548 49) 50),(R u50 (R u49 Z2548 49) 50)⟩,Z3764⟩,⟨⟨(R Z590 u44 44),(R Z5290 u20 20),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6711 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z3012 u106 106) u114 114),(R Z4196 u20 20)⟩,⟨⟨(R u79 Z745 79),(R (R Z5735 u56 56) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2024 u104 104),Z7129,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3233 63),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4924 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1075,(R Z6060 u94 94),Z1075,Z1075⟩,⟨Z2364,(R Z7687 u118 118),Z2364,Z2364⟩,Z3572⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5169 u56 56),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1400,(R (R Z6507 u94 94) u104 104),Z1400,Z1400⟩,Z2682,Z3878⟩,⟨⟨(R u15 Z622 15),(R Z5309 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z6826,Z1765,Z1765⟩,(R Z3094 u44 44),Z4340⟩,⟨⟨(R u15 Z763 15),(R (R Z5820 u56 56) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2125,(R Z7181 u104 104),Z2125,Z2125⟩,(R u127 Z3257 127),(R Z4724 u56 56)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5004,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R Z6164 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7730 u94 94) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3632⟩,⟨⟨(R u65 Z450 65),(R Z5211 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1433 90),(R Z6564 u118 118),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u127 Z2834 127),Z4036⟩,⟨⟨Z690,(R Z5506 u56 56),Z690,Z690⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6971 u94 94),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u63 Z3127 63),Z4464⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5843 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2157 u44 44),Z7254,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 Z3294 127),Z4764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4772 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z5850 u56 56) u106 106),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R Z2214 u44 44),(R Z7274 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z233 65),Z5030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z6186,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7740,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3647⟩,⟨⟨(R Z480 u26 26),(R (R Z5219 u20 20) u56 56),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1438,Z6592,Z1438,Z1438⟩,(R u127 Z2847 127),(R Z4056 u20 20)⟩,⟨⟨Z696,(R Z5605 u56 56),Z696,Z696⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7021 u104 104),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u127 Z3153 127),Z4492⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,(R Z5872 u56 56),Z966,Z966⟩,⟨Z2295,Z7452,Z2295,Z2295⟩,Z3417⟩,⟨⟨(R u86 Z290 86),Z5052,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1323 90),Z6246,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2535 113),(R Z7781 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3724⟩,⟨⟨(R u79 Z550 79),(R Z5257 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z6668 u118 118),Z1503,Z1503⟩,(R u113 Z2953 113),Z4140⟩,⟨⟨(R u15 Z727 15),(R (R Z5690 u56 56) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z7112,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,Z3200,Z4632⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4895 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R Z6004 u104 104),Z1023,Z1023⟩,⟨Z2345,(R Z7645 u104 104),Z2345,Z2345⟩,Z3489⟩,⟨⟨(R u79 Z346 79),(R Z5124 u56 56),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1367,(R Z6422 u104 104),Z1367,Z1367⟩,⟨(R u113 Z2622 113),(R Z7849 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3859⟩,⟨⟨Z602,(R (R Z5297 u20 20) u106 106),Z602,Z602⟩,⟨(R (R Z1654 u88 88) u94 94),Z6721,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u127 Z3045 127),(R (R Z4228 u20 20) u106 106)⟩,⟨⟨(R u79 Z750 79),(R Z5740 u56 56),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2039,Z7139,Z2039,Z2039⟩,(R u63 Z3242 63),Z4688⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4933 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z6080,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨Z2378,(R Z7693 u94 94),Z2378,Z2378⟩,Z3589⟩,⟨⟨(R u1 Z408 1),Z5178,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1421 90),Z6535,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u100 Z2693 100),Z3885⟩,⟨⟨(R u79 Z648 79),(R Z5440 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R Z6837 u94 94) u118 118),(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R (R Z1789 u33 33) u36 36) u51 51)⟩,(R u108 Z3105 108),(R Z4360 u56 56)⟩,⟨⟨(R u15 Z768 15),Z5827,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,(R Z7231 u104 104),Z2135,Z2135⟩,(R u127 Z3263 127),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4778 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5855,Z917,Z917⟩,⟨Z2241,Z7287,Z2241,Z2241⟩,Z3318⟩,⟨⟨Z244,(R Z5037 u106 106),Z244,Z244⟩,⟨(R u90 Z1264 90),Z6198,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2476 u44 44),(R Z7748 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3665⟩,⟨⟨(R u90 Z491 90),(R Z5236 u20 20),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1452,(R Z6604 u104 104),Z1452,Z1452⟩,Z2855,Z4080⟩,⟨⟨Z706,(R Z5636 u106 106),Z706,Z706⟩,⟨(R u102 Z1900 102),(R Z7042 u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3164 127),Z4508⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4856 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,Z5962,Z999,Z999⟩,⟨Z2318,(R Z7567 u94 94),Z2318,Z2318⟩,Z3434⟩,⟨⟨Z300,(R Z5058 u20 20),Z300,Z300⟩,⟨(R u90 Z1330 90),(R Z6286 u118 118),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R u113 Z2540 113) u114 114),Z7804,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3746⟩,⟨⟨(R u79 Z557 79),(R Z5264 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6692,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2965,(R Z4164 u106 106)⟩,⟨⟨(R u15 Z732 15),Z5704,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1978,(R Z7118 u94 94),Z1978,Z1978⟩,(R Z3224 u118 118),Z4648⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4904 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),(R Z6022 u118 118),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2351,Z7651,Z2351,Z2351⟩,Z3505⟩,⟨⟨(R u24 Z363 24),Z5136,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1387,Z6456,Z1387,Z1387⟩,(R u113 Z2635 113),Z3864⟩,⟨⟨(R u108 Z610 108),(R Z5301 u20 20),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6754,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3057 127),(R (R Z4244 u20 20) u56 56)⟩,⟨⟨(R u79 Z755 79),Z5749,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R Z7152 u104 104),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,(R u127 Z3250 127),Z4704⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4954,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1135 24),Z6102,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u102 Z2388 102),(R (R Z7714 u94 94) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3613⟩,⟨⟨(R u65 Z434 65),(R Z5187 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,Z6548,Z1425,Z1425⟩,(R u113 Z2743 113),Z3992⟩,⟨⟨(R u79 Z659 79),(R Z5461 u56 56),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1799 100),(R Z6881 u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u108 Z3111 108),Z4428⟩,⟨⟨(R u79 Z788 79),Z5833,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2144,(R (R Z7241 u94 94) u104 104),Z2144,Z2144⟩,(R u63 Z3268 63),Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4782 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z5859,Z949,Z949⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7291,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3351⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5041 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1271 90),Z6222,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2492 108),Z7755,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3690⟩,⟨⟨(R Z507 u106 106),(R Z5243 u20 20),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1470,(R Z6638 u104 104),Z1470,Z1470⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),Z4100⟩,⟨⟨Z715,(R Z5647 u56 56),Z715,Z715⟩,⟨Z1923,Z7049,Z1923,Z1923⟩,Z3177,Z4532⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1010,(R Z5986 u94 94),Z1010,Z1010⟩,⟨Z2328,(R Z7632 u118 118),Z2328,Z2328⟩,Z3454⟩,⟨⟨(R u79 Z328 79),(R (R Z5066 u20 20) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6298,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u50 (R u49 Z2545 49) 50),(R (R Z7821 u104 104) u118 118),(R u50 (R u49 Z2545 49) 50),(R u50 (R u49 Z2545 49) 50)⟩,Z3760⟩,⟨⟨Z579,(R (R Z5285 u20 20) u106 106),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6704 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u90 Z2995 90),(R Z4180 u56 56)⟩,⟨⟨(R u79 Z742 79),Z5728,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,(R (R Z7126 u94 94) u118 118),Z2015,Z2015⟩,(R (R Z3228 u94 94) u118 118),(R Z4660 u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4918 u56 56),Z139,Z139⟩,⟨(R u86 Z1059 86),Z6036,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2358,Z7677,Z2358,Z2358⟩,Z3547⟩,⟨⟨(R u24 Z372 24),Z5146,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1392,Z6484,Z1392,Z1392⟩,Z2678,Z3874⟩,⟨⟨(R u15 Z619 15),(R Z5305 u20 20),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1712,(R Z6818 u94 94),Z1712,Z1712⟩,Z3068,Z4320⟩,⟨⟨(R u15 Z760 15),(R Z5817 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7170 u118 118),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R u127 Z3254 127),Z4716⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4987,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z6132,Z1168,Z1168⟩,⟨(R Z2397 u106 106),(R Z7727 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3618⟩,⟨⟨(R u65 Z446 65),Z5192,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,Z6559,Z1430,Z1430⟩,(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R Z4024 u106 106)⟩,⟨⟨Z681,(R Z5496 u56 56),Z681,Z681⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6895,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u108 Z3117 108),Z4452⟩,⟨⟨(R u79 Z793 79),(R Z5838 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2154,(R Z7250 u104 104),Z2154,Z2154⟩,(R u127 Z3291 127),(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4835 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5865,Z960,Z960⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7417,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3372⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5047,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u90 Z1316 90),Z6230,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u113 Z2530 113),Z7765,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3716⟩,⟨⟨(R u15 Z531 15),(R Z5247 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R (R Z6646 u104 104) u118 118),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2943 113),Z4116⟩,⟨⟨(R Z721 u94 94),(R Z5656 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1968 102),Z7081,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3195,Z4548⟩⟩,⟨⟨⟨Z88,(R Z4888 u106 106),Z88,Z88⟩,⟨(R Z1018 u88 88),Z5994,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2340,(R Z7637 u94 94),Z2340,Z2340⟩,Z3462⟩,⟨⟨(R u79 Z340 79),(R (R Z5070 u20 20) u56 56),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z6322 u104 104),Z1341,Z1341⟩,⟨(R u50 (R u49 Z2549 49) 50),(R Z7829 u104 104),(R u50 (R u49 Z2549 49) 50),(R u50 (R u49 Z2549 49) 50)⟩,Z3816⟩,⟨⟨(R Z591 u44 44),(R (R Z5292 u20 20) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1606,(R Z6712 u118 118),Z1606,Z1606⟩,Z3018,(R Z4204 u20 20)⟩,⟨⟨(R u79 Z746 79),(R Z5736 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2025 u104 104),(R Z7130 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3235 63),Z4676⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4926 u20 20),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1108 86),Z6062,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2367,(R Z7688 u94 94),Z2367,Z2367⟩,Z3575⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5173 u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1401,(R Z6520 u94 94),Z1401,Z1401⟩,(R u100 Z2683 100),Z3879⟩,⟨⟨(R u15 Z634 15),(R (R Z5310 u20 20) u56 56),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z6827 u118 118),Z1783,Z1783⟩,(R Z3095 u44 44),(R Z4344 u106 106)⟩,⟨⟨(R u15 Z764 15),Z5823,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2130 u106 106),Z7217,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3258 127),(R Z4728 u56 56)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5005 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z6168,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7731 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3641⟩,⟨⟨(R u65 Z452 65),(R Z5214 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1434 90),Z6566,(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R u127 Z2837 127),(R Z4040 u56 56)⟩,⟨⟨Z691,(R Z5507 u56 56),Z691,Z691⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6975 u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u63 Z3128 63),Z4468⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5844 u56 56) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2159 u44 44),(R Z7255 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3295 127),(R Z4765 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23675 ok23675)
