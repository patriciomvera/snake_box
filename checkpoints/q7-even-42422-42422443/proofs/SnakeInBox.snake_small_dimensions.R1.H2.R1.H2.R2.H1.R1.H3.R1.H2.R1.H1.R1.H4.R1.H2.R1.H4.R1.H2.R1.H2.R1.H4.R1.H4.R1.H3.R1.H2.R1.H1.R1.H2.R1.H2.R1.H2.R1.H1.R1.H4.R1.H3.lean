import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 8855274904083629555728) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339945998) (lf 81370236190740) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 1099005860212703268) (lf 7584211051) (lf 7584211051))) (node (node (lf 11342520455) (lf 3178857) (lf 11342520455) (lf 11342520455)) (node (lf 11745452171) (lf 7896161310237346398232) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364932) (lf 1004423676739420234) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 12348522552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956877) (lf 954852741401444376) (lf 9731956877) (lf 9731956877)) (node (lf 101167016493206) (lf 1116998272382074926) (lf 101167016493206) (lf 101167016493206)) (node (lf 138553499295956) (lf 8117450172732132589576) (lf 138553499295956) (lf 138553499295956)) (lf 9298289549712696230074)) (node (node (lf 84122774184073) (lf 131954482479180) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369543813) (lf 1135030264285593696) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663)) (lf 9482761497348356702400))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 7896134284241535614992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429406352) (lf 122610311200804) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974385) (lf 120957419880486) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 3309941) (lf 5033385995) (lf 5033385995)) (node (lf 61026184060971) (lf 864793394311282728) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798001593970114710) (lf 15838576703) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 990900775847247932) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 1008898686447255592) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 8855446057362144362542) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 81373255860236) (lf 17248821469) (lf 17248821469)) (lf 141304224719085)) (node (node (lf 3959644179) (lf 1080981571400237142) (lf 3959644179) (lf 3959644179)) (node (lf 127008023109831) (lf 1008926169741606988) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 91262686642212) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3195219) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 8043537104443686584344) (lf 57727112241189) (lf 57727112241189)) (node (lf 133604958691475) (lf 1826864) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 491568) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 42332338626565) (lf 3359103) (lf 42332338626565) (lf 42332338626565)) (node (lf 62125695639569) (lf 954855485617045544) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029609626) (lf 81372987424776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515448) (lf 134153572876356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876933) (lf 927848738104918074) (lf 10268876933) (lf 10268876933)) (node (lf 138001260109995) (lf 8855392020763685584954) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 990868890009862156) (lf 1925351) (lf 1925351)) (lf 1007711)) (node (node (lf 10478164998020239933452) (lf 684626313297985552) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 58829979639883) (lf 9150593980134220103758) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 127550328537124) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3490139) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 7822257240352062128152) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045637) (lf 13154115652) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 1062960569982206000) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 11745239183) (lf 11745239183)) (node (lf 16443138197) (lf 9150666016837537234984) (lf 16443138197) (lf 16443138197)) (node (lf 6510321741) (lf 828737101985349640) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410180968632) (lf 8560280153176907939914) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642899) (lf 123158187999299) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 963886881375436884) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 127552744914956) (lf 7315693637) (lf 7315693637)) (lf 8658067577)) (node (node (lf 1269903) (lf 8264898028930557345808) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 74773166424072) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 990899676335603748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 963875883037933584) (lf 319523) (lf 319523)) (node (lf 13893197967) (lf 990873288258060308) (lf 13893197967) (lf 13893197967)) (node (lf 7449960527) (lf 882796790993518630) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268778629) (lf 3178861) (lf 10268778629) (lf 10268778629)) (node (lf 15771984011) (lf 9298113859841822457880) (lf 15771984011) (lf 15771984011)) (node (lf 1761367) (lf 14966997074) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 108863999754296) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805715081) (lf 1008913529116033048) (lf 10805715081) (lf 10805715081)) (node (lf 135251876954262) (lf 1008901980485681198) (lf 135251876954262) (lf 135251876954262)) (node (lf 778327) (lf 8707773004689676255240) (lf 778327) (lf 778327)) (lf 68727732019261)) (node (node (lf 101715631349909) (lf 963883583041880142) (lf 101715631349909) (lf 101715631349909)) (node (lf 47834057990151) (lf 954876376337989708) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 108861583835156) (lf 15638257831) (lf 15638257831)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 8265105194513416765456) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026216531) (lf 93464864096298) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 107763548586026) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 8855274917277769089064) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 104576584825608357357961290) (lf 16376389748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880279) (lf 14764703804) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 9298239972726016966702) (lf 12416524441) (lf 12416524441)) (node (lf 942181) (lf 76969840771084) (lf 942181) (lf 942181)) (lf 9445872513900345131228)) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 12550627467) (lf 12550627467)) (node (lf 1630345) (lf 1117015860944044108) (lf 1630345) (lf 1630345)) (node (lf 16712016103) (lf 909818389160312868) (lf 16712016103) (lf 16712016103)) (lf 3440913))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 9297915701458217795608) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056162730178) (lf 14966734898) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332435) (lf 909834881834975280) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940491) (lf 3506559) (lf 9731940491) (lf 9731940491)) (node (lf 1378164162030886946) (lf 1080956277062467624) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 53332555817037) (lf 74770817515528) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554793) (lf 9003074065242245660740) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954846693886673028) (lf 12885524515) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 137451504287898) (lf 119859653066828) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990891) (lf 882782497342455820) (lf 1990891) (lf 1990891)) (lf 2105595)) (node (node (lf 778273) (lf 8264825971336519286800) (lf 778273) (lf 778273)) (node (lf 99740291179273090748661770) (lf 9150566961834990714964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 101159096746020) (lf 7315742763) (lf 7315742763)) (lf 3359007))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160329) (lf 954868684320047128) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544200348022960848916) (lf 1062957271447494724) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867093) (lf 15570108464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 1135014318145765392) (lf 13892706439) (lf 13892706439)) (node (lf 134152768077972) (lf 837765193303277614) (lf 134152768077972) (lf 134152768077972)) (node (lf 8389369941) (lf 990866690986606600) (lf 8389369941) (lf 8389369941)) (node (lf 8255332443) (lf 134154512400466) (lf 8255332443) (lf 8255332443))) (node (node (lf 1253401) (lf 136352327729187) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 1117009268706312276) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 9003001976861882023948) (lf 6778560549) (lf 6778560549)) (lf 8658034785)) (node (node (lf 1826959) (lf 6862972500923845558288) (lf 1826959) (lf 1826959)) (node (lf 59928551710733) (lf 945830694914506760) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722662989) (lf 13288128548) (lf 62129722662989) (lf 62129722662989)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1116998270368808976) (lf 1400995) (lf 1400995)) (node (lf 1843407) (lf 122607492284452) (lf 1843407) (lf 1843407)) (node (lf 16175194319) (lf 101166210285606) (lf 16175194319) (lf 16175194319))) (node (node (lf 11342585993) (lf 3408241) (lf 11342585993) (lf 11342585993)) (node (lf 1933482) (lf 6862972514117985091624) (lf 1933482) (lf 1933482)) (node (lf 12618104422856248672278) (lf 1062964968028889170) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 127555697705016) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570207763) (lf 878304193193394216) (lf 5570207763) (lf 5570207763)) (node (lf 1515689) (lf 7822347324439237607470) (lf 1515689) (lf 1515689)) (node (lf 1827031) (lf 129751499767816) (lf 1827031) (lf 1827031)) (lf 68726792364093)) (node (node (lf 720660063086346376) (lf 1117005970372755534) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12027736546106338197510) (lf 981901273039798348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 115458653700116) (lf 16577781927) (lf 16577781927)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 9150666003643397701648) (lf 11745419399) (lf 11745419399)) (node (lf 102157552558725185994768402) (lf 11409285162) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132188991536) (lf 882806686598234160) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 96218677297294) (lf 927847087629516840) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510733439179) (lf 1062977062656868447) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023639) (lf 1062970465587003452) (lf 2023639) (lf 2023639))) (node (node (lf 5704425491) (lf 927848737299611694) (lf 5704425491) (lf 5704425491)) (node (lf 136902151184553) (lf 954868686601748538) (lf 136902151184553) (lf 136902151184553)) (node (lf 942147) (lf 1044912086343516172) (lf 942147) (lf 942147)) (lf 1139548161054703836)) (node (node (lf 4093861901) (lf 1135030264486920288) (lf 4093861901) (lf 4093861901)) (node (lf 1908873) (lf 1135043453861691468) (lf 1908873) (lf 1908873)) (node (lf 16175145189) (lf 93462515236900) (lf 16175145189) (lf 16175145189)) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 7822203197156533583896) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206034056095482002) (lf 107758515421244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 1044942872669356080) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 878297594512916496) (lf 1140973575) (lf 1140973575)) (node (lf 1466515) (lf 8855364989270316662824) (lf 1466515) (lf 1466515)) (node (lf 6241869909) (lf 1044909887320260616) (lf 6241869909) (lf 6241869909)) (node (lf 141303956283577) (lf 127556637229126) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 113262785462350) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 138551351017548) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8117450174931155845132) (lf 1990819) (lf 1990819)) (lf 2056439)) (node (node (lf 188431) (lf 6420223621556246741008) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 9150666041026793046100) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 1044936275599491108) (lf 16846266603) (lf 16846266603)) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 1116998270905679896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 14966898758) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250566740) (lf 1062970465587003440) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 26939175854089) (lf 105563317100568) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416606359) (lf 9297996778346138517550) (lf 12416606359) (lf 12416606359)) (node (lf 139103322218715) (lf 101164197019656) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 134155183489116) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143619751945) (lf 138551351017507) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 1117010368217940054) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 945837291111579668) (lf 16443613413) (lf 16443613413)) (lf 17249050849)) (node (node (lf 270353) (lf 7822203192758487072784) (lf 270353) (lf 270353)) (node (lf 59929625468941) (lf 990866691188293640) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788191944845590604) (lf 1062960569982205988) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1008885487811264528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1974497) (lf 122609103093796) (lf 1974497) (lf 1974497)) (node (lf 16040911055) (lf 990883183661121574) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812045835) (lf 3506545) (lf 1812045835) (lf 1812045835)) (node (lf 1933452) (lf 8264925063722461151272) (lf 1933452) (lf 1933452)) (node (lf 1108007568553951430) (lf 14967079004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147495) (lf 13153894460) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 107215269986344) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 8855392014166615818286) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348640) (lf 8707908112678497615880) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 114852675792886373586534460)) (node (node (lf 1269787) (lf 1080980466318344259) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 1135023662652096588) (lf 13893165191) (lf 13893165191)) (node (lf 62129454243881) (lf 129752305074196) (lf 62129454243881) (lf 62129454243881)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 864783497632743448) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 111057050353712) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 1062950674377408560) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140957195) (lf 3391869) (lf 1140957195) (lf 1140957195)) (node (lf 1071952929991475342) (lf 1008911880922333224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733373595) (lf 76974940848136) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077753) (lf 8560235113882099269700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981044251920580612) (lf 1116999921649516590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 1135012671696896058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 882782497342357516) (lf 1925349) (lf 1925349)) (lf 1056879)) (node (node (lf 6241624085) (lf 6198790635077291409424) (lf 6241624085) (lf 6241624085)) (node (lf 43435877294091) (lf 8265105228598277226574) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712081641) (lf 107756703318052) (lf 16712081641) (lf 16712081641)) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 9150368770466037219352) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995624981) (lf 1004413780731969604) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 13288128560) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 107212048007184) (lf 5301723143) (lf 5301723143)) (node (lf 16308920467) (lf 8265123222106065813544) (lf 16308920467) (lf 16308920467)) (node (lf 53332555767885) (lf 7231871349203642138632) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445854497302812360888) (lf 120959835799626) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893319) (lf 117660831973462) (lf 10268893319) (lf 10268893319)) (node (lf 140750441873568) (lf 1008919579114340430) (lf 140750441873568) (lf 140750441873568)) (node (lf 7852597349) (lf 8117477196528920117260) (lf 7852597349) (lf 7852597349)) (lf 2023647)) (node (node (lf 1319063) (lf 7600815242275805528080) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 1826879) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 120952453562404) (lf 16040943787) (lf 16040943787)) (lf 3260709))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380318601250) (lf 1008889885857775640) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134705007206597) (lf 1004418179181199434) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 107764085456946) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035244958226898321416) (lf 89620398833688) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16577405079) (lf 963875885051199534) (lf 16577405079) (lf 16577405079)) (node (lf 123160135155924) (lf 990866690986704904) (lf 123160135155924) (lf 123160135155924)) (lf 16846315707)) (node (node (lf 10330428900450345598996) (lf 113262784528460) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940565910645915652) (lf 1117012567241195610) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 8560117993903508357140) (lf 1892455) (lf 1892455)) (lf 17249018049)) (node (node (lf 6509830161) (lf 9150368766067990708240) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601103884) (lf 1004410478438940684) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16980517101) (lf 15838576676) (lf 16980517101) (lf 16980517101)) (lf 3162419))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 105562780565520) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339913230) (lf 909808494965243924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 1099008059235991588) (lf 7584211047) (lf 7584211047))) (node (node (lf 92918464454789) (lf 3211625) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772016811) (lf 8265096191712208519192) (lf 15772016811) (lf 15772016811)) (node (lf 990909030104334484) (lf 1062960569982378058) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980582645) (lf 990893079265771576) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956873) (lf 954870333587488792) (lf 9731956873) (lf 9731956873)) (node (lf 135252279705766) (lf 1135012670891589678) (lf 135252279705766) (lf 135252279705766)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 101715094462613) (lf 136352529055820) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276495052932) (lf 1117024661869101168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 8117450179329202356244) (lf 16040927463) (lf 16040927463)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 8265069165716397735952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728595) (lf 134155384815652) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 127554489745446) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169894) (lf 837761894768394280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794139) (lf 15838576735) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 13556596796) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1008913530189774888) (lf 12013756563) (lf 12013756563)) (node (lf 12953526441) (lf 9150593962542034059310) (lf 12953526441) (lf 12953526441)) (node (lf 15101304993) (lf 8707529812508821061644) (lf 15101304993) (lf 15101304993)) (lf 141304224719069)) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 1117012562409111628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 828753594659684388) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 8264898033328603856920) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361377491) (lf 120952655151152) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 120952453562416) (lf 1990771) (lf 1990771))) (node (node (lf 5167521805) (lf 3383707) (lf 5167521805) (lf 5167521805)) (node (lf 1369155862660497448) (lf 963862685006004264) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9224371956382669815962) (lf 747672307484622856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164280) (lf 8707854102468317904964) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117108257235077) (lf 1008913531397734458) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001260044443) (lf 113262583201868) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 1044912086343614476) (lf 1990887) (lf 1990887)) (lf 974959)) (node (node (lf 10478164998020239884300) (lf 7822104113566684741648) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 50033081278475) (lf 9298167932724164952142) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 129749620228132) (lf 1925227) (lf 1925227)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3539291) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 8855274908481676066840) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995510293) (lf 14966882372) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867123) (lf 14093533232) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222795) (lf 1080971122617221136) (lf 11745222795) (lf 11745222795)) (node (lf 16443187349) (lf 9298239969427482083368) (lf 16443187349) (lf 16443187349)) (node (lf 8389402717) (lf 74770817613832) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 120960372670546) (lf 2056315) (lf 2056315))) (node (node (lf 1237127) (lf 123158390112352) (lf 1237127) (lf 1237127)) (node (lf 581699) (lf 981901279884951636) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 129751768203276) (lf 7315693605) (lf 7315693605)) (lf 8658067569)) (node (node (lf 1826971) (lf 8855193839290336739344) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 122604673695752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1044942872669356068) (lf 1941613) (lf 1941613)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 981890281547448336) (lf 352291) (lf 352291)) (node (lf 16040714439) (lf 1062930883168428052) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 11140464678) (lf 7449731119) (lf 7449731119))) (node (node (lf 11342520453) (lf 3244397) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 8855446045267516456984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834326425623) (lf 990907373118521426) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 111063023042616) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 720655664502898824) (lf 1080971123154092056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 1080959575597350958) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 115457848393736) (lf 778319) (lf 778319)) (lf 68727329366109)) (node (node (lf 101715094446217) (lf 1008919577168183374) (lf 101715094446217) (lf 101715094446217)) (node (lf 56630687883271) (lf 963883575726948428) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 111060607123476) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 8265123208911926280208) (lf 11342766215) (lf 11342766215)) (node (lf 50033618214931) (lf 1004410480452206634) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577312605488510992432) (lf 882803388063301680) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 9150422822457658785832) (lf 96218744414351) (lf 96218744414351)) (node (lf 104575551798932480008470554) (lf 1062970465587003455) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023667) (lf 15570108476) (lf 2023667) (lf 2023667))) (node (node (lf 1220629) (lf 105564794544174) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 9298276001523035996206) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 882782497342259212) (lf 876647) (lf 876647)) (lf 1153060609606975724)) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 14698111115) (lf 14698111115)) (node (lf 1908933) (lf 1135030259721961548) (lf 1908933) (lf 1908933)) (node (lf 136904835915945) (lf 11140382756) (lf 136904835915945) (lf 136904835915945)) (lf 3457297))) (node (node (node (lf 1543577607) (lf 3424597) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 864786796167675928) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043744303020015894674) (lf 882806688410271800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 945863679390810160) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 13087801379) (lf 9731940485) (lf 9731940485)) (node (lf 1378164161560985618) (lf 1116985074618302504) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 68725987057755) (lf 882780298319003656) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554745) (lf 111063962566726) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 12886237260) (lf 1237015) (lf 1237015)) (node (lf 137451504222362) (lf 123158187999308) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925315) (lf 9395732492) (lf 1925315) (lf 1925315)) (lf 2105591)) (node (node (lf 221207) (lf 8855121781696298680336) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 8855446078252865290324) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 882806686598234148) (lf 8255266891) (lf 8255266891)) (lf 3440927))) (node (node (node (lf 22541129293831) (lf 3408225) (lf 22541129293831) (lf 22541129293831)) (node (lf 101166412513416) (lf 963875883574804504) (lf 101166412513416) (lf 101166412513416)) (node (lf 12544308438262509879316) (lf 1062972120760156228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306045013) (lf 15838576688) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892968591) (lf 878294296514854936) (lf 13892968591) (lf 13892968591)) (node (lf 16376021140) (lf 7822257252446690033710) (lf 16376021140) (lf 16376021140)) (node (lf 8389369933) (lf 1044909887320358920) (lf 8389369933) (lf 8389369933)) (node (lf 8255332411) (lf 9003056058540317540434) (lf 8255332411) (lf 8255332411))) (node (node (lf 13745439023113) (lf 136352328081528) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 1135023667215827028) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 9932406804) (lf 15906709733) (lf 15906709733)) (lf 8657969249)) (node (node (lf 999887088542466190) (lf 864786795630805008) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59929625468997) (lf 1004418174752014344) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 13556596772) (lf 68727060930637) (lf 68727060930637)) (lf 3244331)))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 1135012668878323728) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 107758515421220) (lf 1974479) (lf 1974479)) (node (lf 16175194287) (lf 8560118003799113007142) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342651529) (lf 3441009) (lf 11342651529) (lf 11342651529)) (node (lf 15839084684) (lf 864786797241417768) (lf 15839084684) (lf 15839084684)) (node (lf 12618104422856248573974) (lf 1099000918718709842) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040563618513108) (lf 129754720993336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570256915) (lf 105564390883363) (lf 5570256915) (lf 5570256915)) (node (lf 1515673) (lf 8265069182209072152622) (lf 1515673) (lf 1515673)) (node (lf 1827023) (lf 134149546344456) (lf 1827023) (lf 1827023)) (lf 114852675792889672658419804)) (node (node (lf 828750302635278484) (lf 1135020368882270286) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12027736550504384708614) (lf 1008922871206674508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 8560235087493820203028) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 9298239956233342550032) (lf 15503581351) (lf 15503581351)) (node (lf 102158438002440724053245970) (lf 14966669354) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 12348489776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 130853629149350) (lf 954868685393788968) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003542139091) (lf 5460866824533992112136) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 108864805060676) (lf 2039929) (lf 2039929))) (node (node (lf 1677893637) (lf 963877534318641198) (lf 1677893637) (lf 1677893637)) (node (lf 136902151184537) (lf 1008911882130292794) (lf 136902151184537) (lf 136902151184537)) (node (lf 942115) (lf 8560036924712169029644) (lf 942115) (lf 942115)) (lf 1153060609204256988)) (node (node (lf 6241394701) (lf 1117024662070427760) (lf 6241394701) (lf 6241394701)) (node (lf 127556637982856) (lf 8265096221399022469198) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016101) (lf 11408850980) (lf 16712016101) (lf 16712016101)) (lf 3293461))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 7895990173451506008088) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 778300) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1062957271447273520) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 878304191582781456) (lf 3154255887) (lf 3154255887)) (node (lf 1990835) (lf 8043735271623384268840) (lf 1990835) (lf 1990835)) (node (lf 68725718605901) (lf 1062924286098178056) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641238713) (lf 129755660517446) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838659603) (lf 116561118134307) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 954876383585796174) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 8707745985290935238668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2056431)) (node (node (lf 778263) (lf 6862945479326081286160) (lf 778263) (lf 778263)) (node (lf 129207314768011) (lf 9298239993616737894484) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726091) (lf 1062950674377408548) (lf 15906726091) (lf 15906726091)) (lf 3178789))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 1135012669415194648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470319301) (lf 1044943972181205062) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 1098999263142838320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175837705) (lf 105563317362712) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577405107) (lf 105564793831470) (lf 16577405107) (lf 16577405107)) (node (lf 139103053766869) (lf 8560117987306438590472) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 129757942218856) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 138551351337084) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940565911115702338) (lf 1135024766727454806) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676933) (lf 9932505108) (lf 15906676933) (lf 15906676933)) (lf 17249050817)) (node (node (lf 794657) (lf 7895990169053459496976) (lf 794657) (lf 794657)) (node (lf 12249124504285601153092) (lf 1044909887320743944) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177963) (lf 14093533220) (lf 16175177963) (lf 16175177963)) (lf 3359023)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 10773348921001831055364) (lf 1080943082922934288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1843345) (lf 122609640030244) (lf 1843345) (lf 1843345)) (node (lf 16040911023) (lf 1044926379994873894) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 8855220874082240544808) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 15570108479) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 990899676335603772) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 92364077334563) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 9150539919346505515054) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695200) (lf 666609713080860684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139105067245805)) (node (node (lf 221203) (lf 1135023667417153620) (lf 221203) (lf 221203)) (node (lf 15503909063) (lf 981902372551442508) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 134150351650836) (lf 66528037642341) (lf 66528037642341)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 756688305382555672) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605092925651) (lf 122609103093808) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177961) (lf 107756703416368) (lf 16175177961) (lf 16175177961))) (node (node (lf 42332338626571) (lf 3416479) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941189333009) (lf 1080969474960392232) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029675210) (lf 8707493781512778776584) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621024313) (lf 120959433146436) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10268876947) (lf 105565599850554) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 1080966172667117626) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 909804095509233676) (lf 1990885) (lf 1990885)) (lf 1056863)) (node (node (lf 6241624077) (lf 6420151563962208682000) (lf 6241624077) (lf 6241624077)) (node (lf 58829979623499) (lf 9298122896727891165262) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803241) (lf 111055640854564) (lf 136905372803241) (lf 136905372803241)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 9297942723055982067736) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327135158341) (lf 945863680263340100) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 13556596784) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 5301985295) (lf 5301985295)) (node (lf 16308920467) (lf 8855446054063609479208) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057749) (lf 91268592222216) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 127556905664586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253527) (lf 119859855229018) (lf 1253527) (lf 1253527)) (node (lf 17181450400) (lf 1080977173152399438) (lf 17181450400) (lf 17181450400)) (node (lf 7047258181) (lf 8707773006888699510796) (lf 7047258181) (lf 7047258181)) (lf 1958111)) (node (node (lf 1319055) (lf 7822176171160722800656) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 666607518017028104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 127550328635428) (lf 16846250187) (lf 16846250187)) (lf 3309861))) (node (node (node (lf 9731907719) (lf 3260771) (lf 9731907719) (lf 9731907719)) (node (lf 10994736874783047434250) (lf 1080947480969445400) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330671253) (lf 13556596799) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549875) (lf 120958225186866) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035244966473436872716) (lf 107212584878104) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12013854871) (lf 981890283560714286) (lf 12013854871) (lf 12013854871)) (node (lf 1135030266232520916) (lf 1044909887320457224) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16846250203)) (node (node (lf 10330428896601853558792) (lf 116561319460940) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115943859833552900) (lf 1135026965750710362) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 9932603412) (lf 7047274567) (lf 7047274567)) (lf 17248952545)) (node (node (lf 10805780625) (lf 9297942718657935556624) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 9395757068) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 16375513124) (lf 16980484325) (lf 16980484325)) (lf 3227955))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 1008911880453030032) (lf 927847086018904080) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893198023) (lf 9932890132) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 828753594659766310) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (node (lf 12550758539) (lf 8855392002071987912728) (lf 12550758539) (lf 12550758539)) (node (lf 1098995421161226388) (lf 1062972121162809418) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205973) (lf 107764488110136) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940489) (lf 963859940656201752) (lf 9731940489) (lf 9731940489)) (node (lf 135252279705750) (lf 927837185985052718) (lf 135252279705750) (lf 135252279705750)) (node (lf 794719) (lf 108860778528776) (lf 794719) (lf 794719)) (lf 68727732084845)) (node (node (lf 101715094462601) (lf 138551552344140) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630279) (lf 1135039060378615920) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8560172037099036901396) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 8265096187314162008080) (lf 11745435815) (lf 11745435815)) (node (lf 50033618231379) (lf 1004410480183771174) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913457) (lf 11408900138) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 7822257249148155150376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 15839518828) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 990902974870536252) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1080971124227833896) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 9298167915131978907694) (lf 12953526425) (lf 12953526425)) (node (lf 17248821409) (lf 747674506507878412) (lf 17248821409) (lf 17248821409)) (lf 141304224653533)) (node (node (lf 12550627475) (lf 1008926176385433690) (lf 12550627475) (lf 12550627475)) (node (lf 1630405) (lf 1135026961187029068) (lf 1630405) (lf 1630405)) (node (lf 136905372803303) (lf 91263491948580) (lf 136905372803303) (lf 136905372803303)) (lf 3375377))) (node (node (node (lf 13221666949) (lf 3293523) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 8855193843688383250456) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410953375891) (lf 129757338239024) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 127550328635440) (lf 7852679251) (lf 7852679251))) (node (node (lf 5167489029) (lf 3408255) (lf 5167489029) (lf 5167489029)) (node (lf 1466419) (lf 981877083783921704) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 74770012209160) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259417144) (lf 8707908145663846449220) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295441557) (lf 1080971125435793466) (lf 14295441557) (lf 14295441557)) (node (lf 102816283967642) (lf 116561118134348) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892547) (lf 1062926485121531916) (lf 1892547) (lf 1892547)) (lf 974943)) (node (node (lf 270359) (lf 7895891089861657165840) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 8855401042256591503444) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 134148203610148) (lf 8255283307) (lf 8255283307)) (lf 3490077))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 105563317436440) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045589) (lf 990899676537126980) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159701) (lf 990907372917112880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892706443) (lf 1116982327450206224) (lf 13892706443) (lf 13892706443)) (node (lf 12349489300) (lf 9298275998224501112872) (lf 12349489300) (lf 12349489300)) (node (lf 68725718556749) (lf 882780298319101960) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615707) (lf 127557442535506) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 131954281570416) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 1008922877649223764) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 134149814779916) (lf 7852564549) (lf 7852564549)) (lf 8658067553)) (node (node (lf 1237135) (lf 9150341744470226436112) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 1004410478170505224) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722712141) (lf 1062957271447273508) (lf 62129722712141) (lf 62129722712141)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 1008911879311720464) (lf 417827) (lf 417827)) (node (lf 13893165199) (lf 6375735332) (lf 13893165199) (lf 13893165199)) (node (lf 16175194347) (lf 990883183661023270) (lf 16175194347) (lf 16175194347))) (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906201741) (lf 9298167903037351002136) (lf 15906201741) (lf 15906201741)) (node (lf 12618104422856248672326) (lf 1004423677276291154) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549861) (lf 115461069619256) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 1204243) (lf 1204243)) (node (lf 66524279021593) (lf 1116988373153185838) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 120955406614536) (lf 1843423) (lf 1843423)) (lf 68727329366077)) (node (node (lf 101715631349897) (lf 1008919579315667022) (lf 101715631349897) (lf 101715631349897)) (node (lf 12027736550504854511682) (lf 981897974504865868) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 8117477200926966628372) (lf 16040911015) (lf 16040911015)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3375437) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 9298140877041540218896) (lf 15503532199) (lf 15503532199)) (node (lf 63227757748243) (lf 945849386612178986) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323242032) (lf 11945787440) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 9297996775047603634216) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 1062970465587028060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 16375513148) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893651) (lf 107215270035502) (lf 1677893651) (lf 1677893651)) (node (lf 16711622809) (lf 105565599137850) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 909804095509135372) (lf 942183) (lf 942183)) (lf 1153060609606975708)) (node (node (lf 14698373275) (lf 1080987068958376032) (lf 14698373275) (lf 14698373275)) (node (lf 1613961) (lf 1117024657037197388) (lf 1613961) (lf 1613961)) (node (lf 15638257833) (lf 990883183660941348) (lf 15638257833) (lf 15638257833)) (lf 3490065))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 783709903146827800) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 12348809272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 13153894448) (lf 16577896691) (lf 16577896691))) (node (node (lf 79174300680324) (lf 13086851107) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357025861650) (lf 1134999473396219944) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321755) (lf 9127100424) (lf 6510321755) (lf 6510321755)) (node (lf 136905775456441) (lf 115462009143366) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910035) (lf 12885524547) (lf 1677910035) (lf 1677910035)) (node (lf 8389107771) (lf 131954281152588) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 7453367388276404027404) (lf 1925283) (lf 1925283)) (lf 2105583)) (node (node (lf 221199) (lf 9150269686876188377104) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 9150593983432754987092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 909828284765110308) (lf 7181262891) (lf 7181262891)) (lf 3473695))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (node (lf 127555698237606) (lf 1008911879848591384) (lf 127555698237606) (lf 127555698237606)) (node (lf 121510330785989) (lf 1099000917779185732) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316500) (lf 16375513136) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7600842263877932630150) (lf 783709901133471768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16376070292) (lf 8264979110216524578862) (lf 16376070292) (lf 16376070292)) (node (lf 105181121531399715726983244) (lf 1062924286098276360) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8255135803) (lf 127558113624156) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759301653) (lf 136352327729219) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 1008923977160851542) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 882786895388868628) (lf 16443580645) (lf 16443580645)) (lf 17249050873)) (node (node (lf 1318945) (lf 783705505100316688) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 9127583752) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408036) (lf 990902974870536228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 1315073083908046852) (lf 954842291477512208) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1695889) (lf 122608700391460) (lf 1695889) (lf 1695889)) (node (lf 16040943823) (lf 882796790993616934) (lf 16040943823) (lf 16040943823))) (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15839084684) (lf 783718699239850024) (lf 15839084684) (lf 15839084684)) (node (lf 135804116164807) (lf 14764703807) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 134152767569976) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 105564391890984) (lf 5570453523) (lf 5570453523)) (node (lf 2039993) (lf 9150512897748741242926) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 8560280116893024223240) (lf 1843297) (lf 1843297)) (lf 114852675792889672658288700)) (node (node (lf 828746454143238280) (lf 963886881576763476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14430101703) (lf 1080980466318344268) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 120956211920916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 6420223625954293252120) (lf 15503515783) (lf 15503515783)) (node (lf 102158438020455122562727954) (lf 122607894986800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194349) (lf 990893079265738800) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 130853629149326) (lf 963875884648546344) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510733439131) (lf 630578717038575624) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440295481) (lf 111063828348996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5704458261) (lf 1008913530592428078) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 1080969476168351802) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 828739301008605196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1056891)) (node (node (lf 4093812749) (lf 1135039060579942512) (lf 4093812749) (lf 4093812749)) (node (lf 1663051) (lf 8855392031758801862734) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 101158828245028) (lf 136904835899561) (lf 136904835899561)) (lf 3326229))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 8264925054926368129048) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 1004411581708681284) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 1098986069003108400) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 105562780491792) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 8265096200508301541416) (lf 12550824083) (lf 12550824083)) (node (lf 6241869901) (lf 6789149491433807593480) (lf 6241869901) (lf 6241869901)) (node (lf 141303956185273) (lf 134153707094086) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838659591) (lf 116561118134339) (lf 5838659591) (lf 5838659591)) (node (lf 12953518240) (lf 963883582840553550) (lf 12953518240) (lf 12953518240)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (lf 2056415)) (node (node (lf 86441664369572614215221262) (lf 864783497095872528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 8855446081551400173658) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726059) (lf 107756703416356) (lf 15906726059) (lf 15906726059)) (lf 3195173))) (node (node (node (lf 9740061028098481635332) (lf 3539297) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127555698237576) (lf 954846689524023320) (lf 127555698237576) (lf 127555698237576)) (node (lf 117112149942421) (lf 1062958370959122502) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 1062977062656868400) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 82208726765350394861289480) (lf 107215269855256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416508055) (lf 927847088032170030) (lf 12416508055) (lf 12416508055)) (node (lf 139103322218709) (lf 882780298319200264) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 134155988795496) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 138551351017539) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11953868503918561476612) (lf 1008926176184107098) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443547845) (lf 990873288056373268) (lf 16443547845) (lf 16443547845)) (lf 17249018097)) (node (node (lf 2214797329) (lf 8264925050528321617936) (lf 2214797329) (lf 2214797329)) (node (lf 12249052438445024641036) (lf 1099000913752653832) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980484331) (lf 14764703780) (lf 16980484331) (lf 16980484331)) (lf 3506479)))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 1315106069256880132) (lf 1116971880478769168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1974417) (lf 778276) (lf 1974417) (lf 1974417)) (node (lf 16040714415) (lf 8560172046994641551398) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 3178869) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 9150368779262130241576) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553951382) (lf 15570108511) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896983) (lf 1044942872669356092) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 107213658619944) (lf 14161191059) (lf 14161191059)) (node (lf 12416524441) (lf 9298113871936450363438) (lf 12416524441) (lf 12416524441)) (node (lf 12987084341976450695200) (lf 7231790286609372577804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139105067245789)) (node (node (lf 483355) (lf 981902379597906006) (lf 483355) (lf 483355)) (node (lf 14430036103) (lf 1008923970718318668) (lf 14430036103) (lf 14430036103)) (node (lf 62129454227497) (lf 8707854076080038838292) (lf 62129454227497) (lf 62129454227497)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3539279) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 7600815246673852039192) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361361107) (lf 516144) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952557) (lf 108856349261872) (lf 17248952557) (lf 17248952557))) (node (node (lf 5167489035) (lf 3506557) (lf 5167489035) (lf 5167489035)) (node (lf 62125695688745) (lf 1116998271979421736) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191345281055680184474) (lf 666607514057605128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 127556503011396) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108257235091) (lf 107215270133818) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124557991190806554) (lf 1116994970222952506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 945832893065068556) (lf 1876163) (lf 1876163)) (lf 1007735)) (node (node (lf 10478164982626674442252) (lf 6862873421732043227152) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 50032947060747) (lf 8265123242996786741326) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175145129) (lf 393252) (lf 16175145129) (lf 16175145129)) (lf 3522841))) (node (node (node (lf 13355835527) (lf 3440987) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 864793393237540888) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734814781461) (lf 1004418178778546244) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 990902974870536240) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 9731956875) (lf 9731956875)) (node (lf 12416606357) (lf 9150593959243499175976) (lf 12416606357) (lf 12416606357)) (node (lf 6510321749) (lf 8117315064743311228936) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 129755928952906) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429659287) (lf 123158187999267) (lf 14429659287) (lf 14429659287)) (node (lf 140750441873568) (lf 1117005970171428942) (lf 140750441873568) (lf 140750441873568)) (node (lf 7047258149) (lf 115458116829196) (lf 7047258149) (lf 7047258149)) (lf 1153058960071049438)) (node (node (lf 1826977) (lf 7895963147455695224848) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 74773166325768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 909834881834975268) (lf 16846250155) (lf 16846250155)) (lf 3326245))) (node (node (node (lf 92919001325703) (lf 3309923) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736881380117200906) (lf 1134990677303197720) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206549) (lf 13556768842) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662549) (lf 127555295051826) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035244966473436872712) (lf 927848735823216664) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16577355943) (lf 1008911881324986414) (lf 16577355943) (lf 16577355943)) (node (lf 138553499295962) (lf 7453367386077380771848) (lf 138553499295962) (lf 138553499295962)) (lf 16846250171)) (node (node (lf 10330428900450345598984) (lf 117660831105100) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15369674949) (lf 1080987068757049440) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 990873288056471572) (lf 7047274535) (lf 7047274535)) (lf 17248952513)) (node (node (lf 12953329817) (lf 864793392700669968) (lf 12953329817) (lf 12953329817)) (node (lf 43435743043599) (lf 9396019212) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 1062970465587003428) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277107))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 954868683783176208) (lf 303139) (lf 303139)) (node (lf 16040714443) (lf 14966489108) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 91263492030502) (lf 7584210991) (lf 7584210991))) (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772115115) (lf 9150539907251877609496) (lf 15772115115) (lf 15772115115)) (node (lf 1098999269653250196) (lf 14093639762) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114405) (lf 8560172056890246201400) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715085) (lf 963877532842246168) (lf 10805715085) (lf 10805715085)) (node (lf 135252279607446) (lf 954858784151928878) (lf 135252279607446) (lf 135252279607446)) (node (lf 778331) (lf 111059801817096) (lf 778331) (lf 778331)) (lf 68727732019293)) (node (node (lf 88520954912905) (lf 954876383787122766) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687948871) (lf 1135043458425127032) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 8707745989688981749780) (lf 15638257863) (lf 15638257863)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 8855391997673941401616) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 14966636582) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722695729) (lf 101166478721066) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 8264979106917989695528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626072694859) (lf 16375513183) (lf 67626072694859) (lf 67626072694859)) (node (lf 2040055) (lf 1062960569982206012) (lf 2040055) (lf 2040055))) (node (node (lf 14161436819) (lf 1116985074618007587) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 9150666020136072118318) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 76969035464716) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 139104664527069)) (node (node (lf 14698111123) (lf 1080983770423492698) (lf 14698111123) (lf 14698111123)) (node (lf 1908935) (lf 1080987063388209228) (lf 1908935) (lf 1908935)) (node (lf 16175145191) (lf 882796790993436708) (lf 16175145191) (lf 16175145191)) (lf 3408145))) (node (node (node (lf 882786900221427845) (lf 3342675) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128487) (lf 9150341748868272947224) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605092909203) (lf 11946156082) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 129749620326448) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 63225878437907) (lf 1008898681950797864) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555817045) (lf 828737101985251336) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710125199416) (lf 9003056050843736145988) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295408773) (lf 1135014320964337722) (lf 14295408773) (lf 14295408773)) (node (lf 137451504287914) (lf 117660629778508) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892515) (lf 101164465455116) (lf 1892515) (lf 1892515)) (lf 115457138689183988937637950)) (node (node (lf 270351) (lf 8043465042451602014224) (lf 270351) (lf 270351)) (node (lf 99739700883462732043010058) (lf 8265123246295321624660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 11945787428) (lf 7315742795) (lf 7315742795)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 927847086555775000) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135043605) (lf 1044942872669577284) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 14764703792) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 1116999919636250640) (lf 11745222791) (lf 11745222791)) (node (lf 16376070322) (lf 864793394713935918) (lf 16376070322) (lf 16376070322)) (node (lf 6241820749) (lf 9127198728) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 129756465823826) (lf 8389615675) (lf 8389615675))) (node (node (lf 1761431) (lf 131954483134576) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 1080980471687282772) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 8707854071681992327180) (lf 7852564517) (lf 7852564517)) (lf 8658034801)) (node (node (lf 1826967) (lf 9297915697060171284496) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 891787499385962504) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930661) (lf 1098986069003108388) (lf 68727060930661) (lf 68727060930661)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1080969473349779472) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 14965669924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1044926379994775590) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268844169) (lf 3375473) (lf 10268844169) (lf 10268844169)) (node (lf 1392780) (lf 9298239960631389061144) (lf 1392780) (lf 1392780)) (node (lf 12617996332616565440534) (lf 1044950569250971730) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549845) (lf 120958627840056) (lf 16980549845) (lf 16980549845))) (node (node (lf 3422724115) (lf 878297596123529256) (lf 3422724115) (lf 3422724115)) (node (lf 1581241) (lf 1135002771931103278) (lf 1581241) (lf 1581241)) (node (lf 1827035) (lf 127552476479496) (lf 1827035) (lf 1827035)) (lf 68727329235005)) (node (node (lf 6789122479188201341064) (lf 1080977173353726030) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12027664488512300269574) (lf 1008919572671742028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 8707773011286746021908) (lf 16577781959) (lf 16577781959)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 9298167898639304491024) (lf 127004935774343) (lf 127004935774343)) (node (lf 102158438020456222141603906) (lf 11409023018) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209264) (lf 101159096746032) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 105564391178280) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 1099000919389798492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023655) (lf 1044956066809086012) (lf 2023655) (lf 2023655))) (node (node (lf 46730922074131) (lf 107214061273134) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288604825) (lf 927847088837476410) (lf 106115288604825) (lf 106115288604825)) (node (lf 942187) (lf 9395535884) (lf 942187) (lf 942187)) (lf 1153060609606910172)) (node (node (lf 981886983751221386) (lf 1117015865977405536) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15637979273) (lf 1135039055815114828) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803301) (lf 1044926379994693668) (lf 136905372803301) (lf 136905372803301)) (lf 3522833))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061861) (lf 7600842268271616311320) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206032956583854226) (lf 14966784056) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 990899676335603760) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 878294295977984016) (lf 1140973579) (lf 1140973579)) (node (lf 1532083) (lf 8265069178910537269288) (lf 1532083) (lf 1532083)) (node (lf 51133398294605) (lf 990866690986508296) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956283625) (lf 120959567364166) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910023) (lf 13087801420) (lf 1677910023) (lf 1677910023)) (node (lf 173731159187514) (lf 136352327729228) (lf 173731159187514) (lf 173731159187514)) (node (lf 1990851) (lf 107761535320076) (lf 1990851) (lf 1990851)) (lf 2105567)) (node (node (lf 778267) (lf 9297843639466133225488) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 9298167936022699835476) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 12348489764) (lf 16040960235) (lf 16040960235)) (lf 3490079))) (node (node (node (lf 22541129293829) (lf 3473761) (lf 22541129293829) (lf 22541129293829)) (node (lf 127554691580040) (lf 1080969473886650392) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206611) (lf 13288333382) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 1044956066809086000) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 878304192119652376) (lf 1187857) (lf 1187857)) (node (lf 12416606375) (lf 8855274920576303972398) (lf 12416606375) (lf 12416606375)) (node (lf 123709890978005) (lf 828737102253850632) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599027) (lf 129757136912476) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759301641) (lf 136352529645688) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 1080981571198910550) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 909808493555744788) (lf 15638241477) (lf 15638241477)) (lf 17249050865)) (node (node (lf 270361) (lf 7600842263873569800208) (lf 270361) (lf 270361)) (node (lf 59928551661581) (lf 14966390792) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 1044946171204288548) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 1315106069458231330) (lf 981863889644388368) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16174932113) (lf 111057050353700) (lf 16174932113) (lf 16174932113)) (node (lf 16040943791) (lf 11140562982) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 15839084684) (lf 7822203205952626606120) (lf 15839084684) (lf 15839084684)) (node (lf 118211661586583) (lf 14764728412) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 909834881834975292) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 105564391104552) (lf 10134659219) (lf 10134659219)) (node (lf 12953526441) (lf 8265096203806836424750) (lf 12953526441) (lf 12953526441)) (node (lf 1585337444088922204) (lf 9003001974662858768392) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 114852675792889672121417788)) (node (node (lf 828750302635278472) (lf 1080980466318344227) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15503843527) (lf 1117009263874179148) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 127553281785876) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 6862945483724127797272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020456222074355730) (lf 122608700391472) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194345) (lf 1044936275599491120) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 130853629116558) (lf 981890283158061096) (lf 130853629116558) (lf 130853629116558)) (node (lf 138003542139083) (lf 7231754255613330292744) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621122665) (lf 115461874925636) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5704425477) (lf 1080971124630487086) (lf 5704425477) (lf 5704425477)) (node (lf 33539064487979) (lf 1116998273187381306) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 76969840869388) (lf 1892581) (lf 1892581)) (lf 1056887)) (node (node (lf 6241296397) (lf 1135043458626453624) (lf 6241296397) (lf 6241296397)) (node (lf 50033081294923) (lf 9150539936938691559502) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241449) (lf 4026925092) (lf 15638241449) (lf 15638241449)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 8855220865286147522584) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045651) (lf 909834883244310596) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 945864778902454320) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 107215269789712) (lf 5301723147) (lf 5301723147)) (node (lf 16308986035) (lf 9298113868637915480104) (lf 16308986035) (lf 16308986035)) (node (lf 8389369947) (lf 747672308961034248) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315284712) (lf 115462277578826) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893331) (lf 116561320345684) (lf 10268893331) (lf 10268893331)) (node (lf 17181450424) (lf 981897981350068302) (lf 17181450424) (lf 17181450424)) (node (lf 7315726437) (lf 111060070252556) (lf 7315726437) (lf 7315726437)) (lf 2023663)) (node (node (lf 1319067) (lf 756683907336044560) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 9298167939321234718810) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 491556) (lf 16040943819) (lf 16040943819)) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3162467) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 981868287690899480) (lf 1400875) (lf 1400875)) (node (lf 134704470319253) (lf 945866978798223434) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114419) (lf 7748515314347014651954) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035172900632860393480) (lf 83567984271384) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16577405095) (lf 954868685796442158) (lf 16577405095) (lf 16577405095)) (node (lf 1135030266232520916) (lf 9127297032) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846315739) (lf 134156257230956) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 138551552901244) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11953940561512599404548) (lf 1080983770222166106) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008067021611204) (lf 101165002326036) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 17249018081)) (node (node (lf 6509830169) (lf 8855220860888101011472) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601153036) (lf 122604942032908) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177957) (lf 15570108452) (lf 16175177957) (lf 16175177957)) (lf 3244337)))) (node (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1134986279256686608) (lf 1368103) (lf 1368103)) (node (lf 16175079569) (lf 1826852) (lf 16175079569) (lf 16175079569)) (node (lf 8855513644349823500462) (lf 8560199068592405823526) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 26941189349391) (lf 9297942731852075089960) (lf 26941189349391) (lf 26941189349391)) (node (lf 1108007568553853078) (lf 15571083368) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798679) (lf 1062957271447273532) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 927848736896958504) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 8265105211006091182126) (lf 16711622825) (lf 16711622825)) (node (lf 1585337444088922144) (lf 7453151215494289850380) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 139105067180253)) (node (node (lf 745499) (lf 1008923977362178134) (lf 745499) (lf 745499)) (node (lf 15503777927) (lf 1135024762163740748) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 9003056024455457079316) (lf 66528037642281) (lf 66528037642281)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3162451) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 778288) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248952553) (lf 111055640952880) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957189) (lf 3539325) (lf 1140957189) (lf 1140957189)) (node (lf 62125695688721) (lf 1135012670488936488) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 7231790284410349322248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 129755526299716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295408787) (lf 107214866579514) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 8265069188806141919290) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 9395634188) (lf 1876131) (lf 1876131)) (lf 1007727)) (node (node (lf 10478164998020239933460) (lf 864774701002719248) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 58829040082955) (lf 8855446074954330406990) (lf 58829040082955) (lf 58829040082955)) (node (lf 16712016041) (lf 120952453464100) (lf 16712016041) (lf 16712016041)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3473755) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 837753098675372056) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158293) (lf 13153894463) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 1044946171204288560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 9298167911833444024360) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057741) (lf 8560036922513145774088) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315186360) (lf 134153975529546) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237139) (lf 123158188548192) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 1135020368680943694) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 120955675049996) (lf 7852630117) (lf 7852630117)) (lf 2105473)) (node (node (lf 1269911) (lf 8043537100045640073232) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 122604673597448) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 13153894436) (lf 15772246187) (lf 15772246187)) (lf 3162407))) (node (node (node (lf 10268778631) (lf 3342691) (lf 10268778631) (lf 10268778631)) (node (lf 12550791339) (lf 8265069170114444247064) (lf 12550791339) (lf 12550791339)) (node (lf 134704470204565) (lf 14966931530) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 882806686598266936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035244966473436856328) (lf 954846689523687448) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16577355927) (lf 1080969475363045422) (lf 16577355927) (lf 16577355927)) (node (lf 138553297944788) (lf 107761266884616) (lf 138553297944788) (lf 138553297944788)) (lf 16846119099)) (node (node (lf 10330428900450345582600) (lf 123158389325900) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14295801989) (lf 1117015865776078944) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 7453367392674450538516) (lf 7449927751) (lf 7449927751)) (lf 17248821441)) (node (node (lf 15100813465) (lf 837748700628860944) (lf 15100813465) (lf 15100813465)) (node (lf 12322848423038629232654) (lf 14966423564) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1957999) (lf 1062977062656868388) (lf 1957999) (lf 1957999)) (lf 3309875))))))
set_option maxRecDepth 524288 in
private def p32114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2c1b28e950aaa1f6c3c9881506ee0de41f183df08a6119c22d88191a8e3a3c6bb8e8d00823dac24b8149032e07fc2fd85009ea714c46788e851eb61e243c28e8b06ca3a542aa853d0a763d4c3ed8793102a0de4229846708b635dc7468f6b08993d4e2988cf11b9e096410387890aaa086a40cc5310dc3165c1d946dd8dc21d2c36e47898056373a3c2c7890a7a14e43c283631d1210141ec47858f1214c467885550a7a14e46e7825907b208643e9878510323d727a6cf6d0fad3d26233846108b635dc7478e8d023a3d523c4c53119e23d6c74a8555003602ac6a380270f123a141b08f4d1e920de47af8f551d1d3d362988cf10156351c0138555102a1e4c3ed8dcf0fbf096410c47898a6233c40558d47004e02d4713820b00363d6c74a85550ae6373c74982590b9208643e987d70f0a1e2c43b888b0f123a3c3ef8e8d06ce191429a857b074a3a223efc53d0a7611b47a947898e160fc42f845319e8a14c474787891ebe0dc47b18f6e8a633d6c74a8f4d0c8a3a343c4801b0a7a14ec3ef8e8b01563d542588d4708a200cc2448f5b1d2a191474684b10a6214b42aa853d0a720f541fd84051d120de41c688259e3620323efcf5b1d2a3d343228e8d0a621e242aa882507c23a4c3ef8dcf1eae1f6c3c9881506f2006c29e853b189e114c22681670d620ea424f48258f123d6c74a8f4d0c8a3a34298852f012e006c2aa853d0a763d2440688150f0a1e4c41287db0796128c22784711aee00dc7b28dce9edf3d6c2cb85769e9b1e247a68e930ae63a147ba8f5f1d1e3ddc71380a9016a3dba7afc3ed07be3d7a7bbc5551e9a3a4c3ef8dcf1c663dcc3ed8793102a15cc74283610f12006c7ad8e951eee3a2c7aa83789eef15547a68e930fbe373c7198f730fa61e1443b85731d0a0d8410385cd0a6a15ec1d48e889eab14f429d845308b63d527bacf4d1ec63a4a7b9c25304313d8e2aa8f5b1d2a1e242b98e851e9220543c987db1b9e081c3ef8f629e930d841bb83730066114c6a380a71e913dc638685f09ed3222445988769e9b165c2f18f5b075a15da3c4c7891e8b0eb47424217840e085a79dc2071e991e267a28f5b1d2a14f429c8f690fa61e1441f8789007600f46a38d7707c60fb42338e8b1d1e3cec1ed47899ed21f6c3c988151b9e00e41b087891eb63a542aa853f0a7a008c7b58d7708ce0de27b7cd4707c63a2a7b5c7db0f2620541b08f5b1d2a155408e8e8d08b60de27b4cf691b9d3d166e7803906c2081c7ad8e950aaa3dac01e8d771ede3d127b5cdcf0072081c3c48f5b1d2a155429f853d00463dac7b7c8150f261f6c7b14f6b86c23d141bd8d7708b6047474647df8ae6373c01c8e848f131f7c02b8e11041215546e7824100723a142b98e930f12085a3efc7df1ed6373a408c8111edb22944454f6b80ae384410485550482086a3efcdcf0092016474487d30f0a1f7c02b8e11041215ec12082211ed6389c14e8e329ed70164744857b0fa61e1402487db0f26205440c83630aaa1e247498573051a3a146a3839106ee0fec1f18f679e5a3a2a3c4c0571c2209042aa878891071c3433747898faa1e2444180591d1215ec7a585a09eb715c47498f671eb6373c2ba8e851ed300e42aa8f649ec73d8c10d4f679b9e15d4742803906c215c474985551ec20ddc6e785751d0a00e42aa88150f261f6c7b2c2191ec7094c7194f6187c20fbc7afce8b0156351a7adc7db0f2620543e987851032373c2ba8e8500720d842b68e910aaa14f429c8f5b1aee0ddc1f083ef1d16351c02080cd020a33c41ec8f5d87f61014744857b009e0e427adc7db0f2620546e785751d0a00e41b085551eb63a2c1f083769eb715d4742853d0a723d747ad83da9ebb373c2ba8e8500720d842aa83789eb711742318e8f09623a327acc6b102ce0c127abc20704393d567468f538962113a7a8c825116620327a7ccf101e638ca7a6c03104393d2e3138e329e930d847a28d770036002c6278377006600b46a38cf1014a05247a3c187030207aa7a2c565006e119c1bd4f438a9e14ec1c14f418ace087279fc6b102ce127279ec1f303aa146c3e488c310d13cee25184b11d1a0d9c322811108691ec63ec888d0f613ce636486cf0eb93cde0a8869b02fa1b143ddc7bb10e622c279ac1db03b20adc3ab83069e67184c15b4f318de612fa796c36d1e593cbe2e383e50be13cb62ef80b507b13cae37e83469e53154c30f864f0eb93c9e08c811703d53c9601580f11b793c5e78b87de8e67144c30e840e8e631cc43a487329e47018401147e782b60c4c0c747978f2e1f9a790c7e51043219c4104f1f9186223a78ec8b310493c6e3c288189e33206478bc8b3110120c644b88309e170da478547e991661fa278ac3e51c9d210e3c788429e2715ec1c84f118b463c3e3c488828ffb1e3c3fe481b8f12206a786c3c9105320a43f747e1916a1f82785c57508fe0e0a414c79310513c2645987de8ff71fec783c8a50fd53c1607f8f0390de3c0644b87aa82cb05840b280229dff058c0af80229dfb05640ab80228107200446188b680f301e404180228433081c10c4efb8e920a141a54d1b92ce235c15f892c997b0c740cac15b032932d60218382996732d465980270056346a659ccb5197a00c46594cb5805200bc01a8cb49df33be46b183ed1ddd3be61f783eb1abd) (ReplayFast.packedGroup 6 0x21164338844912b225c44a4839912e20e2425c8ad1095214e4568852913f22ec45c485b9176216a424c8bb109120be45d882e90f7230c43d479591861e5242cc8c310b1213e461884e906b230c41a480191862002446c88d113d21964468864904f229441347f7914a1fda43bc8b310ed1e0e4598782907f22cc41f4747918a1d1a43fc8c90e8d21f6463874690f723043a3453590f614d243cc8790a6921de43b85348fa321fc29a47cf90fa14d20eac7cf03a91f363e681d48f971f440ea47c98f9607523cac7c903a9001e3ca80068f231e44003478d8f1a001a3c3c787000d1e0e3c18006a057011423d8382867b0d4419e433986a20ce219dc351067512b628384ac891b142424644918a121242247c509091d124e284849287ff142c1ff44038a16100a1e3c365078d0f2e1b283ca878b0d941e2443586ce10d2814c5050a35145e28285168a33141428c501586d24052808c50f20213cc62878f309fab14347ea4cb586d232d27ecc2111fb13f4e1b78fd2a04f07e428e4fa38b9a3e8a7bec36d1ef93e1632e8f849eb70db47ad50258ac63cea7b2c36d1ec920661b188189e87010c7a1440f8a26103a25dc50f09750e0e1b4838287bb0db41ee43d786da0f5a1eac36d07a911261b7844888a30dbc228444b86de112a250c5110941127e288849e893b144424e428b84220a2a1d1c36b07450f661b683d887b70db41ed444f86de113a24cc5110931126e288849a8a4f143429344c38a1e130a25fc50f097d12f628784bc8983143c260500d86d64032803c321200d3f1e1b78fc69e7f144479f4f0b808a3c2a811c179204321b43dbc8ad0f6d407e25a81eaa03b00dc1bc485790e6215a80dc6130c81406613f8344914319b41bc88151141405e0fe835aa02b15cc1c1501383fe065a808c1ab1e61403e02b806307650abe3ae82af03d5403603185930745402e07380e300450de61b08378a013151400c8236a00f1a9c802c15b0609400e27a85269df706a477d5001a002117c22d8d80a00336442338eb6889b0dbc2264fff82ba3f6a7fec19d037d3ae6233845f1d713fee06e81ea9ff31da426e8fe903e621d40df87c790161f1a7fbc1a30dda10942564ff58dea0d1a28fc5050a3d3fce307860d0aa53fc60ad83009fdf07cc26e8fed8a0a1da428d86bd1fd721b4455c8ad11553fa628281f309ba146a7f3cb6716de10945bb4fe58b1217027f1c057007a02527f0c74b0ea21ca27cdc361006e04e47cd8378889b19742264fdf86de0da42424fdd8ede17e43954fdb8a221ab41cd849e889b049c22644ab833e10942554fd986da177c2a94fd78a1a07fc3b885269fab07fc29347f18b92026c29a827b10fe20243f84fd3823a113a7e8c011003202527e7c03d02923f3600a80949f9737cc22a8dde9f9306a41a54fc78a1e14442244fc58b2216343ae4fc384fe0d1a165c20d05953f0622e8cfe9f7f0afc5804fbd86de04742264fbb8dea0d227dccd0d08b2342a7a4c76f1e910d663b983589f6f0dbc2264f1f910a1e7e433879e8fe73c7c3f94fb581a60a9a7d9c6f506953ec62ad85a29f5f0acc7d5c61b0c2e154a1bac36106e9354e105809b04f935461d9840b074535366a68d531aa20f846b34d539a9a3eac1ef8d529f5b156c1bc4fab87ca35366ad8d5907d635327d4c7510e921b7a7d3c7630e293c361b285cd1e1a3e8a761c3e707c63b0a7d2c1d703be06427d1c20b014609f27d0c56106f5205643388149f3f075c0ef81968f67219c3d94f9d861a19b27cdc8170f6b20243da4f998ad616247b44f979dde0f841f48ebb196a357a3f5c77f04060d623f1c7730e5d1eae0fc876b0c0e0d4c069833510d221bc46188970fe61eac44a8f91054e03ec07e862d0c5e15f4026809b0b9209f43f588a50fc6088a7cac77f1f27080c1ad4f918c0e0d4c15f80d305493e3e3b9835a8a3b14143b5851c8593157c0158f5684f3082c323833705921fec13c4f718abe3dc27c6cf690eda1d727c5c6cd0daa1d727c4c0a304f51fe645987f89d930af44f54de79bce159c2b18ec89bcf37942af8de69f0f09441228da69c1336e411f8e089f0b049c2284f838a62203a7c0c02d06ed3dfe1b5805d01d60e8a16dc0231dfe0b6c1824f7d81560f5a7bdc8c30fe53de6282851d037a3dde43587c191761f027bac15d032d3dbe3178f6b9e3e20d27b4c6f10dde154a11bc20f046d3d9605583d89ec7176c1ec83d5003a1bdc2a94f618ada1b4c2e04f5f833e12ba7aec607057a18ba7adc0ab07b521c643988709eab010479380229ea7056c0fe8319032d3d2e37e8f498c1a1d7245ac5a90dad222e29a8f690be1086e2ae821a9033160402883928f3707ec0cb4793847e1e3e10c878b80e61e263ea8531916a1e6a10ec5550a623a442b78dcf1d0a081c01c821d1d021f6c3c988150fb21e3c44f87d70f16222c2988e910ade3a141b08dcf007215b474a856b1d261554386878906f617c47a485c71d151e262988e910ada3a542b78e850ad63a4c2aa853d0a720f847b083eb1d163a3c7a483db110612c43228e8c8f0b041406645318a6233c46e782590f121e147458555103215cc74985c704321f5c3c5888b1ea63d2c2f64f53903215cc7498f5b1d2a1c3474048198a6233c46e78259040e1e242aa821b1ea614c46788e850b2e3d6c2bb87890f0a)) (q (ReplayFast.packedGroup 6 0x33848b08dd104a238da8b0c25f04b236d2670cce119e6094c663515f90da21bc455889522be1b12402c8052051457e3a18628a2bb0484011515b9dfe008c1688304a2b3059424f515784023be27aac0a904223d5277cc32306a9353623784c2919335344648ef91d6945560dc81bb1a41414e2cf9052a2a70d3481d515183ee05f28a7c69b0d810496100830f06a90486092812103d5453676e8d6307c63afa8a5c4390931452627184e114f9451e77c8ebaa28b1da4851c1f7214541ee376907a9e8313ac2f5876303e63d8c7a0903aa1cf07c43b180c321cd45060619140a28703548a0c1f11ec644fe78180faa27b09fc1a5414381ce08c415b413d827a050c01150dda1ba03ea89dc1f9213e03f289cc439093940be2828151205e147a89bc04d0411447e30e911ea26b0ac40f28308a2671dfc293513183e63d8a897c2bf0c5944b688b81bea257138c2758ba8a25320e4437512782ce127a81cd02920721c52892c0d501a62c5281dc7652075448e80582b6a2430dbc1b684bca23f03ac15b511d83a203f241ec7cb1079446e18b835d22131d2c3a69108a23322fc0e051178f8a200a88ac21f118141f60ce86e720fa07027a0c86f0e7e3d0286cc07121b1444e45f8714a2230b040389034a21f0a0415a4f8182ba3e02886c35110021e5419c814b22170b141825105844a0acc1588757220944261129107856e44160f28306a20710e479f41a183420ce2825c0eb20951fbe13e804d0f221fba880cf0f101d43fe0219014a1fb1bf4143834aa1f73ab46bd84671d3140b60c5803d205a025287cd039205143660f9813521b23fa287bc1ad069143d6429886ca1e7225431550f1826a06f2877c85b10d543b618c87eaa1d7035407d50e9a1420de2873c5eb1f414396857827f06b642a60eb81db2151438e3a9907ea1c3213c434851e8ffb09fc7d9478d829e053416587fd0f190cee0ce833aa1bf057424f433b869a0cea7c7c2011f1d437678087cc906f216c41b50db8a3e4366810817ea1af1d2c3a8872ea1ab0a2c14b50d38ee21bd439750d19a8234e41ef8d3aa19f0f8c72950cd8d521d72865c3b72193182c20050c78df20d2432bc6570eb943163be835aa187182c15250c18b4642fe78787d4a17b1d3415b50bba1760fb41f38e48a177393c1f18e5ca173177414550b78dfa0d2a85ac751093942ce37984f10e5d3e8606986071f4142c60f88f63210f0d3484350af84fe1d243a6834b03c241fa856c86f112a3c044348f7b0582034c3038f5d1182093407e50ab84ee3e423d5c2bf0f5542a683f875306950cee373833aa14f416431650a5800e208c11150a38a3e40840be50a18fba205a84fcf030a3d42762788526a1371bb41db84aea1330a0c2f050979dfe0c1a84ac0db0805424e37f84c2a12307f4197835ca11f04d40bc508d8bee154a845c0cb0192008a844c4c3098210e428050878dce0674271876503e621a443588010f82227c19d8339037e070438b87151e7a1724323810f018617bc44487f9059542160fd810aa0bf181482f508380820332840c0e120ff09fc15a48bd8bd61d8c275819f0dca0edc38b88bd095d41f638b88bf8f8e22fa83dc1a3095d41e613b8292a0ef056c183507580ae08da839c589046d41c60a8817ca0df1814200506d833e135c835c6e5095d22f640488bc82eb07440ba5069835a1bfc2605067826a06fa318c757093d18ae31887390c55419607082b48feb21c43fa506381c24132830c15b0325417e06a8400a0bb07047bb9028a0b71bcc2605059a0a2147a82bc19f0dca415621284aca0a71814317505190e22262827c0e104fe413630982b4a097187415a50498c160a9a823c277016e178c149504581fa226c31750439086204a820c6050c5140fe4298490a07b07940cb503ba0521c5c81cc89f10d540de81390359e0603f2819c8150f9d40c60a88178a05f1e54434502d80a601540f550038f221f3a7fbc5871f6b15ac2e04f059e0a409a7d6c1d510fd3e8607d862d11371ebc44d4f9980260252450c56511413e2644685349f0f15ac7f24f81872a127a7bcc6e511493dce06a80fc9b8b36e42b28dc49ec71d947afc4e320513d2607182b09e8322543164805900a21d279ec7150abe1c5a3f8c20b0fe13c4e2828f3c9e1b07cc7bc479380561e4a255c507095538267c38e088a371da428d48838ace220a764c50d20053b0e2838ff691930fa476148c7805a3eb2462c6f11e91230e0518f0c91830d4c7da48bb85823b2245cc20f1f3122d61b08fa091670d847c048ad8b9a3e22452c5071ebd225e1b18f1290e700d47a048678ace3d5a10dc207043521861b68f6290171a8c45a43cd8aba3dca10ac20704290a961a982a484fb082c13e427b841609ea1c9c36507990e361b1838c84470d8c1c942098412088a110c20904410a9e1a982a687930d941e442a986a60aa2151c35305450b3610682cc86ef0d841bb437386c20dca1bdc36106f510ce1b38432871f0d8c1c7439186c60e42217c367085d10de1b3843688630d9c21844af8a0e12ba200c50b080112a628384a88f97202c3e54805901620123dec80b0f791ebe40587ae83ab21cc0ea47c590e61f12419c873106520ee439883a901321cc43047ad90e61eb2003c809000d1f7640487dc8f4720243d147a190121e823c8c8670f21) (ReplayFast.packedGroup 6 0x205c3ee8f3a8ce3499c5cd926915890f3601883cc86f70d943e987db102a0dec62e8c6d0ce2191443b44fb8a1a143c3eb8f6d0be21c0c27d42218afa01341268220973711c49284ac598c631fc6548c8908b60dea35bc47924f106ce0d98c0684371e1c40d92288367320464c821b18fe06cc932874f0eb21b5c1f3850f191212945d141b39932320410d8c7f07ce499464f85110a1e315465486b71912129492981b31736147c28781b3061621b43db8ac5206229da562c50f03162fbc5a4832f246a2b12929c50d0a1e2e8262acca90d72313a41ec83d0801309621583890f052f3606a913a8ce31444289857d0af630948068c548437318c3ac8c810e9e1b5c64c8c9f0ab600cc1f68bcd24c2205c3d187dd195219c435c8c4f24a6307c120821aa4a731fc04e80330a22144c613900d0766062c1318fe301de031a91ac25f188148362888513184e40346384bcd88c232a2338c67119512f26288850f24a519c6019855b0a1a143c230926110262234906848117922f342658670a41b11842ad85110a1e047422886430cd940560229014990348346038f0b193232043aa9283246a4a1293fc50d0a1e134493f5285a49e322291ac45524694a0e1f3924f0eaa14342878c5d094a49fc91a5281a0a218b2640d24f18f2320462c83ed08aa14342878b91099a2e4a93fc4dd174148369068c069e77157479d527d894a482a906c47708fe114c64f920d182a308460d8c190ab600cc9308c11894a203441f920b05c23042906cc9f08a611fc63180310aba48349308c98a41b1574906527b8a1e144c7be487d915621f293cc50d0a1e13e293bc1f724eb1da481492739fd61b12938c15103ee1d948119028a4df0c3479b526d8eaa1d3c286850f0e5613da935c473249d49a6393850d0a1e11f427b52678ae640aa1bdc3e306f5499623a9250a41b428490652638a1e144c05a85df07b91ce6287851307ae0f5400585390705036639c902881af035c06c8782a32f00e48cb837aa4c30fb41bd525f860a0c1c169822d0aa5430e06d90c2a4bb495c814525b8222191480152598ed6409c92bd0510c5d495614e8220a4a7047422852518a22143c926524f8ca23f1a926c11d08953e161b78f84a497143c28992498ba60f5238cc7650e31491e37f81ad069548061a68a5ca1a3171c2b09200a17742ec868524589be1b04921cfeb20510cce0fe833306b94906107826ca47f141426d86690a363fac360523d8eea1b7a91dc31d060d440688085a0a383097c8e0523980a2088291ac423098a48d291bc6f3097548d625d84a507ce2e42919c4a5172148c62e983d890e7081c439522f8a8208da916c5df07b548ae04e83e9018d02661b3811301321e0a8dcc259237148a62bd804f0721489e37a872aa26f15f489b52258af6168a911c207108e1f7443947b5908e1ed409c522187de0dda90fc7510e964876346872aa4371ac424c5219806200ac65b5217850a06a41a25211822a0b349088f56a42b0d3433751ad8ad200e422991aca427159c3238219059648463fc87d2a3cf479c1bd51e98ad247a2905c1152415483e2b4920d80723d5a905c64b086948262f18290a40f14e42a48692a40b129421a47978f2e205a901c00d00360332900c37b102217ba8ffc23f043147f605580cca3f71ae433651f98af616828fbc2bf149547d63288fb69e5f1c4479751c5a38a08628f9c02d06f23e0c03950e9807243a28f8c299051e175414551ef90421f3a8f6c5410bf947ae0048015029147a601c91aca3cf205c3ee8f56a3cb221c8f1c7dd042d47862b886930a9217f28efc151229e05e63dd8178a3bb0afc57b51db8c4216828ecc5d31ec9475e2b887270d2547560278074a3a700d40b982550f11474601c845b21d343a410c51cfa0660de28e6c5e510ed472e027817300e94726054828aa38f026c06351c58fb620541bb51c38bbe02d414551c18c4e16828dfd0bf0b410f262e683c8a37b0afc57951bb801a0e0a860c55d2182086a8dcc02b043546de42287daa36b1e443ed51b38b721b5a7a6c5d31eb53cbe2b18f571e9a3cba8d8c013019946be2028f2ca35b43a47ab438d8af60e328d5c4b11eb50f2e05185cd0795469e2ba91a6a353194434951a788f232d283cc5d30bf93e762b78cb48fff02dc83c45ed9eda17b2087c647021e0b2c3ff87f90f6622747ce81389aa717246a951a58af6013c11151a38126065a3d8c03502721ec410c4fb18af63ec28d0c64b022a10ca8cfc88d0fb14676323866ca33719447e9512f8c0e44ba8ccc3510dce21ea8cbd0a104314656108820f0565464e22384a08cb71dd42dd86408caf196c32b47178dce1c5a887c0232016443a8c8c0c303e207028c7c2b5056e0a0c1148552a31b07fc0ae85270e96127a8c5c69b0d79432606d90c8a31305740c851878e961d5c32051858d360544249518383fa0d528c0c02b04aa159c3c4c0750f120862791c1eb02423c8a8bfc1510ed245f60fb81790f6e21b428f50398eca40e28bdc7770db5037606e80df004545e60ce86e7067145de3578308a2eb1d942659028a2e707e4875517189c607028b7c1510d3612428b6c4eb20f945ae3ee87d0a2d317ac51d4e75858a19841754d199cea34641288dfea2cf08041aa516584aa37028b1c56906f14586193877906b941f61a6907c99c3))) (q (q (ReplayFast.packedGroup 6 0x15da948cd0f0c4e3442684c12303d532ee9488d0907c632ea948c3e11a0d22d61f088b4a51f06b40d2844ea51b00ac8dc804f0f151eee3b4817d0f761b02945c167060d4a2619187eaa50f00e410c52858d1a15da8e2c039238917b62f687d6a5073c0c07b52398b0248e293fc56d05d949f67798d6107de3af290ecd4d09f905fe3a9874d243905ee0bf81c502f5070e27191311eee070a7bfd00d1efe0ac2000c00106ed090e12e82431b5d37f61868a6e9be313bc1014ddd9bba37c46f283df1bf949ee0318236a4f3330c1238cd0a4db33341228daaa49f01347c14f1781c6493a110c57d04423c5c2d0526b8f3201ca934c74d0eae1b7a932cdf7048e36aa02ac05700aa0c22931c4150c3d49863b481f70a3d20861f088b290331f944108818a4a737dc3138df8a4a3047c0f5524f81520ac27a4c4071e5a3d228e0d1c1115d48fe0f2810aa4773c7c039523584020d72919c61d084148660ce8f0c9e0b1d343ab86d69bc308947824ddda43237841f28ddca4330f841f58dec9f0700b47c15211835a130a7c1c0731f0622ca902cfeb0a3d47ee31486c51156224a8f3c0e10561472e43791c1912a18a2696c2ad0c3d34ae6968ddd07d234aa696c3ef07c234b28ddc1d703c2042a7a4c61f1e920f628cdc4071ec9464e0a890a2a20344041bb518f8c964842887d195221d45c67d5918ea1b707dc86d502f83ee40ba7d0c2bf1f410b6e2a782da98ab1aa462a51658ab247ea89fc761247d43461f090d0a26f155c8e0513383e645c25ecc58317b124160f989048dc307e437045cb8ad2172a893c0310431438601a8218a197156c80e509b81b6432a82bc1a3213540c6268905689571344255451b8a0a146a4b9c56912e540963be835c9737058c5cd4fc789ce49fa79dc24d226d3c160ad923a9d4b00e490c4e978d52464a657c34d22f132a63b88ec8918f0d8446348ad841622b2649c477233532363b9901692e700e41bb493b92760d344b94c89801e00447f94c8199c2093c12e8cd084f7026c2e4827a98f312c41ed4c558aa2153c0b28023073a127a5fbc55b00722fda627c6b1224d31262c185850eb9311613f9246987702a405282b4984f40a4894840297eb006c006810701992fae3ab87530cbe3fca5ecc5cf0ad6154a02ec05d03d52e6e1158306958b096c130916494ef03541ff4907841e0dac2c98f68920b13348144885920a241c2a9487d90fa0fac1f08ea490fb3a6c1f28e96908b18542a946e1857e034c89f90268d6f035430284028407080c89946498ca61a4a312c0b309720f6a2e5c03923cd168e3b686d686671de419945298d121b72281c60524b10f760f981c083d31da48a741e78ed207dc870916e8367165c0f481e717fe06cc35b81b71931079e0f480430aea0e0c0f3855d183d079e0f4920d24f631fc9358c8903ce0d8c27d83dd0c92172c3e78207183d0f760f4847f180e48348d38c9924f631fc9358c89094a0eb45f78029009e079c44287db0222114c5ec866109f6140c1ee84351882211c420825f0f42206c2d185a12396088c34d87670d82189443e43dd8a5211fc60383ad17de3104014825f0432307a0f3c1e924d6322423f8c070222114c8d38c9924f631fc613920d108a0f7493e853303ce329493d8c7f06c60eb45f7804f00521e44051828d1865079e624927b18fe12940f381dd0a1e0f941d6819117de29dc0b982ef189d0f76088920483d348341b184fb0a1e144c2cb8c630ab607a40d98c07158a2e6c3708bff183e32946448c49040e00e432583dd10ee20341bb83e10e733df463f43dd8b86171c1ee8c7e8dc307a41708c0686330c640c946718ca211420f4c6e118c61ce40f486710ab600dc1bc880f1e1e32645fa862117d604140db8bfe83d3318c39c855b006e0de44078f0f03d22fd627d85a1183e094c62041e99912318c09581e9090632642878c410c4e32945d1924b18fd07a63708c271882188402b875b03d214342898627194a15c439385fd084215042ea8091056a08da5f5c50d0a2610823efc2c101f91b8690683850dc11ce639c87df18c6119c65447df8fbe114c94247df8e72117463147398e72114c29d8fc70aea31142b9926c8e730eb4229920d0a22143c61d8cb50e7246ec22547398e722fac22f86b717e91ce60958cb308a61ce460f804f06c6157412c8c5523aa14c43ea87de98ab09642ae8207025e08643e9878318fe02745ff4c45988a32bc22f8c8c988b119422c8c929877114c61d924f193211946544c3b993211646444c218052472a60dc5751969306601d80a90f0930468cf8218827300d409c4bf784ae0862562cc070366327c2878b9b158a306c5fb8f4d1e1649a460c8c151842156c1ef845518220dca61ac25304b22f8a5d1c45507be48ca562cac5180e3c2c6314ac5958a327c2ae8c07173606cc287803917fe08647a687db102a0ddc1bc92691746115464c4ba3991a0f7c63c4b9b88ee4942562cc07193e094c12b82e318690f76287851301560f723c9c1f91e0919c6237924e89f715f42bd920c86f701343c941b38366492c0d99263016e0a4a0d9cc9f0a1a143c0d98c07183e1574018837b079a13e43ed8815173611ec23e8ac486f706cc6038c1f0ce200c464f855d040e30ec622902507d2171c5cd84fb08a611ec23e837a8ce300c464f855d0ce2) (ReplayFast.packedGroup 6 0x21b40a582fb0f6e05dc09582e4a7cb173c9f0c5fb0aa544ae44f871292d73ca44b5912581264ba24b5c74d25fe29c49f0874d25fe4e5c7df896f12d64f6c5c387650c2244940fb85151e5202dc895938500ce4a0e9419028a7c34e5c3a692ff14214f6e3a9937b0bf205fc7f953d39dfa065a9a4c76926914e0e093844e9e531d3497f83111e52024c135820f272e16f468d85b70b061d5c97b9382a7034f2c148470590f61c1435e4f298622160c05b93970eae16dc2de8d1b1f7e47dc9f08f2927c64e040fa93df0ec24f6c57f937f166a2d3406986e7033a13ac0e087bf100244346578509058a3d649e953db857e4f6c579916d15cd4e069f18d1b1e5247dc7df80b727b2283c5098a0313fa07bc9c053e38ea61d5c9afc2cf26be0d229f0c7572642173c5ec93bf0bf94f7e5c282bf16054f7616b82e4a7b70afc9eb53838aa62f649c153d98ece283a794c7530eb61d343ab82910e56084433d88450bb23ca29ebcaf30bd62c0a9ead3d314114f369e68a0ca7a72be415f8b6ea7a31da40fb9348a79f0e5462753cda79a2df27dfca111f7e2e0a8fbca6f23ee26fa9e6c2bf15f94f2e05480cca7930474240401d801e007406651b1801246c2154c0db05510f760ce83dca78f1d845c04e238062388a9cbc091272d4f161679216a78708742fe53c18ae217f29ded3bd05d54efe33d82d305cd4ef63ad811f1a113fee3ad93891ff64ed60589388a4a31d4c3ad829124a24e229cbd3970c6a4ed29ddcb33069a2e029dcc11d02914ede347872ca76b4e5c9d9c5cf082a4dd430f53b19a963a8c1f18e98a75f0f8c6c353ad9e123cea21fc43f09854eae2f5903aa7531da45be53a7899a2de221fc4c1087e140206fc0df00c94e5e9cb9384a74b1d4c1a49388a72f0e9c9cb53a39d26189c74853a18af644da9cfc0291ad54e5e3a6875b0ea64e5c1378fc5083a10549b983b306d24ccc10793830aa54e76015878ea737158c8e9539984220a423c5c02b0f1608529cbc74d0eb61d4c624841d272b10549c1861ea72717ac5a753919736456a9c7cb4b0bd62e029c6c50109fa11b4261538b8a124caa9c4c5d9051548fe0ec923ea70f037c0b18064a6e714dc9b94017802e004c004822b1dfe01929c2c31104e94e0e2ec8290a70317ac8b6537f970a0d3459a537d899a2dea9bdc67b1fb945669819158a6f307bc536535d8ca64d729b1d32526c61e6c30f854d1df935466a8858b07654dde14a834905154dd62c1858d04dd070e0f981c2a6e714e430f537189d64dbe26b8ba09f0715847c1515d8eb61d5c03284a106de4572992c54526494db62eb83d8a6d71d6c9b4c0a7014a07aa9b3c009001603b29b2c4e115814d8e2c1858d04e54d861678fbb26bf077c182535d9e6a12129adc01b02914d660418716a59f13749675357884a21429aac4cd033e3c4a9a9d30313414d4626b8b48a69f13d4101534d89c23c327fcd02303963fe29a5c67b0cbd3fe609a8ff8a6934b4c34d9272a26b0844107821322694d1e3ab81672686486c1b58fab041e4d161098308a687185c30d875706de3cd47d5820f06114d0619387eaa67f1d343ab91b2a65b024c996533d841e09aa99dc31325ed4ce6221865ea66f07e428f533584a2336a999c5430a92187a87bc2d721ed4cc6182830302c608da21dc43b09394cbe0eb835aa65b0ca4983532b8d3646628e0d1c10d7d4ca634186daa64f126423983b2a64b152c30f5021a04240a20bcc13502f14c8e1678348a643083c1098302a63f3fac361531d8ea61d343954851a2de11ac424885090b74664373834d116e1c523a3c85b0e8d4c6e2c185c0a63313a498bccaf069a067489648458c32211298ac2d706914c4e26e81350a324c468108176a61f3a4c74283ef1a8d4c161889304a61b089c0325305844a4c12985c04102914c261859307828a0652982c2d306054c0e1b7836b0931446e0b383091e7e3cd6109836f0cba154a18bc3172236089479a53018b7e1b7a97fc32306ad4bf61899004a5f70b4c18252f982b60c843cd52f785a64012811c1f7026a408c7f452f59d22094c6e752f38e9a1d5c33b92f1862a1b6a932c6ed034612b2711c56304311cde108820f23cd1b1e93282530476388a361c6c70e6e1b0a977c69b0d894bb62a992eb88763cfa640cc8104b6338296dd2db16054b8e3b292e2a5d30ca413a52e78cd21c52972c74d202d4b8e26f851687bb0f7428c52e187e2353a96fd05725bb20dc84d52db960219a457b52d984a608ec66f4d15999e094c68a52d784a237da38cc4df03ee1c6296ac25f048a09446d746c186224b320bcc1790d814b4e3b4851ea5a3212c23540158036005407652cfa0461462966c2cf1eb14b2e0b38308a1f30fa46884719a1f21c62964c1350cd2477a963c22504d94b160fb81f513c14b0e3b48ae087bb3ddc1ee5239903248e2960c76509b640a295fc2cf05d54af678080f6a577075c25f52b9884a1242928c1a524a20d2295bc31105d94ad627a8486a56707dc94a51fb8ece47ea958c225255f0c4413652ad859e3eea955c1cb1e194aa61678fbb254f077c18452a58a621e1a951c4c10976069c7db52a18ed6147a267c4cf16e94a7e3b585169f133e24337529d89e2130294dc32324694a66027923ba47647e294bc33f03d54a563b591cb0a3d0df61be92938d22)) (q (ReplayFast.packedGroup 6 0x33ca6d1cda304c2092412a8dae9b47509c6d1824d1ba1509e12c823f1c2550962b0855b1bfd3b162ae85630ad23b12a11c58d046d33561208cd49cab09048604dc59b8a159c2b48e5482ff17ec0bf4d718c8e19ba6b7ce4d1cda119c6b94d6d808211c49dc4ceb99d6095c6624ba39ade35d46b68ba31ae15086322866ea83f339c705823f1b7950766738e69049a382aa0dc2bd149550665be82bd15f9505e16982eaa82b157412c939ca827339c6de82591cd150466788dcf047e3842a07c7530e9a1cac0bf867b1fe54ece3b5925ca72f1a0c2d1515d82ca45729c1c5630aae37da9bac74d0eae4ca29b1cd6b02e6373a98bcd8102e63a1294dcebf1dee116c773524f8cba4e0a65fc035197d0a7e2b08de6811b4ecc3a9874d011a1834308861308320a6406482910e561cbc7b2821105161a3c9ed84f906de4842046d3b3053e07ec0468329082a065c0ca923f02820324148826b055a4d8a14fc74d25364ecc11c80ef0ea64dd430b861d0e6e0a6498b82910e561cbc7b282ad0cc21a0c2628091083609bc9cb93790616493c14f85970d8622c4438851912c5493e1b4924ea6eb4dd49d99395820a0a629bad3b326ea4e52927ce6b1cb6493c1f08e4ca8171d4c3a6872b02fe502aa06c7530e9a1cbaa05c67b10894c9620a9324a8131dac92b43dd83e60f72894d12921912e462668b90a80f04d48ef50a78ed607dc853537983e64de280fc75b1e7e059c80f444b8242112aa01c68f0901493e6de8e0b1c9a339c2b4924ea6971d4c3ab934aa767500c9d9828f055a4f8aa02cd3f1c9a396c6de83e3238b15a48e25403a7660a3411291e6a76717e49d954019cce393472d8ba31cc54ffe94f9051a0a218aa9d9c09127654ff67198e690d7239b29fdc11b02914fe63b590a6a7ef4a0428c53f183de43c292fc3112642497a9f6cead0d723aaa9f4c69b09194c161b5836907652396372819f09ae12b214fc29f083606fc47288e70eae089498292af0b6e3eaa97bc27f052144d630d93170cf64f9214fd2f7037e4fa44738757226a0a7c98b53e9837e08949f1c311012209aa9cbc2ad04d50b663a9875700464f9433d82d905d6047432f53178ea61d34395817f0cf63eaa97bc1bf044a28445bf8b8723ce09dc13f9039166d424689c84fc887f069c21f496b887a14020dfc96b037e18cc98b41bfa72e1d340df909112d61d5c18e93211a364bdc5ec9124a40b137c81441e98ed248140f453d9a7ea284a9dac5d7080e0f529c6c75b0bb20a2c9da80ad03d54e2e0958194a0bb07e482e503983e60cec402c4e30eca201226dc66909b640e298bd125037d25ae4b58298a0bb030c270905c84130844147405180a208228eec4c1271a0eca0dfc1bf12d6443631a8298916f4434434429f8ea61d6c3a68311277e4f945ec8fc5255d06fe3a692ff12d64e5c68d93d9272e47dc45b831127c606fc9ef937f053e2cd2833c4e920cd0a7e9cb8fbf03ea1d8457f829f10061f148ee84eb169947760ce919116993d7e3b08f5e837f0c449f181f5272e3efc2ff8767057e4f7c573931723ba13a409a81bea62f4e5c7df876703ea0c449f182bf15ce17fc9f493ed037f06741a69317037e0b143df8f5927164f529f4c31127c62b9c9cb8d1b12d604ac9fc880327da1f140ce834d27d14fb62758af2a7d3464457948b7a72e346c4b588b727b31d5c1888299051e4c849f185cf0bf60a2c005801b27da4fa45ec48b7a72e47dc5099397141e4e5c18893e313fa4fd40f78fbf27b206744f588b7053e200c3e293f7037d0a7e0ce86e706a217fc3ab8caf06760b1414f8f59060a4f540a585090d363eb245bd39712d63efc18893e327b24fd44fe8d1b025604d450393f9100222dc9f882930bc64fdc38b53f1a72e4fd47df93d904ee4fc29fcc75706224c84657833b058a09dc18182e9052608b4348867d0b9e154a9fac34d13f94fc650185eb13fa4fdc9acd35906754fae0ec8526a6e713d4396536b8b16187a95ec67b05d525ae9f5896a9e5300ec066496b8e9a4bfc9cb93f526e625ac79492bd083229b295ed3850076033403393f10c2207d420c92bca6a34d445a852bd816e08149b5814b16b22bf4599850b01aa0d4c0ce92bd0f994fde2758a02a7eb4fd420c9372a7eb25ac9cb8a0ca7e31d4c9c2803b019a02a4053834aa6e73ca49b993970e9a424468d896b279a07fc3ab832925d2490401d815b26d64e429b9cf29272e4fc49b953f3a3ba2d9a9f8c74d25fe346c00e9203270a00ec06680a90522173c2fd93ed86224abc116855327d30b4c9f95373a6e61d3497f5373a72e3ca44b593cd270a00ec06680a908224dcc14893e78b9e17f24b5c74d25fe25aa969c1f925a525ae79493e70c224fc49f481f912d61da405b851f10de3c049f6806704e94fb60fc80f701aa034c57a53e9865202dc4b593e70c224fc418581f90ed2147c4378f0127d2019c9f653e983f203dc9f480d501a6293a9f9c2e505ce19f40a453f1a7d63ca418893e712d64e5c28a82050c221da49c2803b27c603349b5816713d628144df8a0913fa0d4c06d819d205d4fbe13b8290a7db3ca49c253e7a7ce4fae7949124a7cf1d3497f93e6a7d31da428f914510de074495e53e792d63ca49cb8311248247dc0fb8d1b0a2a1d6c3ab827504da019c01d9391014e029410292d303d6) (q (ReplayFast.packedGroup 6 0x116c1bc90430a0e1424322842ea86302ac01144ed8e1613b21e2c50b0a0e171c1e2438d8a1614241c6542f813a0f1aa16c03708ba0dd4a15d0430863141c2848111086150a6027838e8597192c16554278ee60d5a03bc0770f351e3e01580cd01de1e3aa12c7dd237143d695090f5092549be353875ca11b17cc846522d83ea01c4937510d816a48b2363c6c722195076356849ea8330bdc3ae5117833a0cec88b9190a25b0674896833a9b0f36746c383df1b1d1f5e79687d707b1195632c86550eb91fde354875d0cb212823ebc0e305690b0e1e682530fae1fdc16140838dce0cec04187148c9f193c326875ca093036c824540b83fe1dc47ac8f3f0a4e13c492754098d461a842a953e18bea4f829fdc5bf065609d2316c6050c59401e0ad81ff0d4e401c190819305c245ea9fbc32120ed4fce2dc923ca75316a49d453e58d02168a99bc76b266d4f1e1e8840ea75316cc7b453958eda1ca29c6c767266e21b443788ab112a1af43a1862ea6f719cc2d153758d4a127a6d0d30d157509069f98a0682ff05fc1208257049636829b5c58f0eb94c3654982bf13a939968ca80232016015c15b4e138476093c7094e3780fa4c32338c4870ce2120a6cfcd9f1d8d05fe71b817f1b6935d67278e6508ba35d29a3c5db07a94cee3a987490c814c962d385b11ed14c468e482908b5f16bc2d28f68836706cc64f47b18ad2117408887b0a60b15ac2a085d11f1617028dac207047e01348da8214a477013c313855704be48ea92ec76b03e6497297dc3b70c0a1d8c2f584d30dca18a444c8809107612bc0e68400a5e315cc2fe4b2f965e0d345af52eb957e0d3455052d9855a3baa72fc76b0eca2e12728d4191571350e7288d4307c6397a873c2bf21cd3f261428fc89a5b176469652d58ad2509214fc5e3053d4a763b493c688771aa421d528b8ece4ea293dc6f325394946377937aa48b1dcc97f519b8d564bea87bc6ff21ed3b260ff8ec8a12b182c84a50a78d564cea808c6b125153e6e2c9927a9e47175c8cd4e9782c23a5a707c36b1e4520f6285883c984b0d8c6124e058ec249126a8d3051aa1202ea0492a08483383c11e8dc082ff0904702408d82fe02349ca42d9955e2d3c1868a64811b05fc2fc808d05b24dd42fd931b010a40443478383020a105440587270cf633cc1478f2d1f361b1c55790a7214b3aec6af83e31db1404620a817f020a0a3c796874d0836202c3a9872d05b20bb4933812b098a17e404693750bf64c6c0478cf300ce1d5c183814b20221b1c55d8ab914724a7c0fb9310a0234434a02480b811a05fc03d9423055a404216cc08d02fe0b643098eeb0ea61d5c2fc8fdd05220a6492880a903be202a16cc17f05b24e52808c105051d0cfe058833f024606ba70bce991c2e47146eb42d99f1e05fc1d882d892330a0414742d9861642943ab939702fe021403d841b011e173c033808d020a042420a8209051e34b495486c7123228e4808861b05020b62808d38d1572052c80850a5811a05fc2e785e30836023c2ff8105082a42947348dbd051e09046968e0aa023451455e4f9b810a17ec1c185cf0ea60ea4627810302123e6c80883d52801385e7558e170482375a886cdbd1cd209047054eeb80ae508a703c1df097d2f1e26a84e1178d367e775845d1b3d160e7228db70482381a0bfc17f221a160a808d2a32462006c7db90108b07106c2c152818ed64a0494f52cf81c2042a8e5ce91048e38422c1c17f0532160c18a93748b0702342fd931b0b9e160c0bf91caa4f31dac9fb51cb851e10546968cdf99be5072853caaf09ce2aca2c1c17f0532173c2c1817f0eae105491f828f1a5a0c1a852cab91472429c55d4cb3859e3fd22c1c08d0ea61d3465985831ec21cac18a8fb49ff71dac8e59028996705fc14c85cf02fe0a3c20a8d2d041248fc2fd8f8f0ea61d343ab927905be0b743968cb3098a4b3c7fd861f0af234b404685ff0eae07b40fd92a90516025c5498a391576245c4898aa115722ac41a9819d0ed6036c6138f13205e05340a790a49ff74aa47fd52cf85a64c147d5527982fe48fc3ab83089a5b1634696525185be0c22908cced1a31370e0f98135259d33b667682591b85457691f879aa143162c205861e8793028c1e4501fa02248c27cdc75b02423eda13cc5cd04f133ce100835899bf4b5496c92788f1709443c54cc7857a24aa0bfc41d02fd202e16f93a5052105fe6638cdf011a05fc405868326361a3c33d930519e53746088845d1f35368e90790a112e533ce14885d904221d343a9872f019603247d5940b0aa60a2c9b6858b0202041c20d925122ba13e47db9210998f1d343a98cdf0e5e02340bf880b0d064c6c065868f0706331a66fc08d02fe202c341931b01961a3c1c185cf051a337c8f38da299bf0234341931b0cf6083c2c6930527c9202e0bf87530e9a1cac2e7828d19be479c679880b24c536be17693fb05cd33ce3a9874d0e560a348f393250b9e1cb4046931b1b46499c175821319e5368e1d9841526d533ce16982d127ca422c2c5938699bf1d4c3a6872b0e5a337c9338cd48fdb22343f64cdf8e9a1d5c97887530e9a1cb40bf808d2636331a66ac2ed19a30bbc1754cc788364c148078d510202041ca11901f268e4bac27c4cc39b4633546688cc30496331a66accd504ae08f466f4cd599aa) (ReplayFast.packedGroup 6 0x150c2d29458a9e3196422454ef8bd649e2a76c30f291953ae1868a72a9d30c5496654e78e4a1c7c3ae5091a1221402a66c57129994d661a69358a9cb1a1c36e54df95e60aec50154bb8caa113a8e5d4df15b5384e16783089b530b3c8f84d3389c607cc81d4d258eee1b7a121ce130486472a123c2471b520f8c692823b2975349669982531a49538e26f84d915ad538654990951561537e4f082bf153153762e785d10eb9536e3be9016a9b328d415f89b8a9af194417551ed8a6e47b2a6ac39b22371ac488d54d394720b044df54d18cf64782a67c27f051d53367d585530baa0ad294bc2fb252d532e3b686dea993173c2ea9064a973280ca5c8aaea5ab0a0c1484ec59bbe37cc22e8d6a9bcb033414c4de39d8a4b546f285571bc5531e339867f0aa553166fb86b91bf5530e6e790e91d09530655e8b83058228420c9c1db032552fe88f8f2ca97b0b0455940e381c602cc0f55227953a0afc4f24e1f8ee6489a70ecd5d08b635922c7c58f0d4a0e8a192c325230537be57b82bd16cd369e57b82bb140d10fe21f84fc848f37bc6d382471bc537be129823b1c3936a66d482530476387a6d4cdef048e36a28d2c549234952ee1238d30a5db0dac1cd92eca96b22eca5a8afea9730b045a654b783b60adaa5ac2bb141d52ce1688f588c93192417254b19c220a74713416186d60e6c0b0849d088e154aa57cc3b019952b616982e49c27094c70954aba38a373aa54c29901520a42a53c03b053129a647f8a68a94b093c874c56921d1528e12791c4a9431c9c83c549f8e4e4f02a4ec25d049e37daa4dc76d0e561d442d1549981c20ada877c19f21dd525e1609258a92b138493c5493843a170474854918ede406a965c6b1259546961418fae885b013c1b38f1b0f0610b48d2548f9e7e4032a1ec46f287948be1ed948b245d444e0139112896f176c25b83daa917443482583d6a90b02bc20483d6967f12dc9a347b58f6a2cfaa1ec65127ef12c422751a383fe056c18e91a2a51b1a9c9fb432f865e460a7d0c1f101863e820e0c19d069a0702877c1f3099a147487784aca4e7096494651e3a3c62afa904ceed0c4e3bba8f1c2c11425228e8f188a2a2c315ac31d85fc992712c464950cd8366193a288c51121993c561879426838f14ec2fe41a3876e1bb40d19057147e217c0e3883908012a2605b8298950f121c63c8484950711e407fc575070503e607c81c701fd2a0633385e70e2529d60ef834894c31aac1698308947f40a487784ae92070f8478a43318ef20cc41ab48ff91fe2a1c480c779064e0d5a47fca6115121dcc53a8a851f2a2a0ca428769291a0c2c86281dd03b617e447f8a3f024a270c0f88901120640a44378f012412294480d8597269245845405209824a270c0f882bb01a6482407d51618bf2184c80d82b505064c942d8943c94eb2984544877311fe28fc09289c303e21d9c2cf82c11f2a2a0c1ab830b290a4974814874324e529868b088ff147e04944e1948b14c2294415d8a7494c304944e190e521622982a45c4e311fe28fc09289c30582167ca459050a91b1df41ab4a7581a6450453a53158df24c52904c0c314e923fe1918239024a270c3f58a830ed2509c54484e325fe1df4542902710d6227c47f8a61069a40e438b8277241123fe09289c311fe43943d58a50a2c33e54541420184024582a45c5eb14e9522602694878ab647ca828d051204d52162708a74a9071d4c3ad874d18923d82a40c6830db951fe35386dea8fb0afc30392578ed6495c99b48fb929e252c01148f991f623e401142cb822a0b2a775c7571dd60c1aa3dc5d307b551e63a88348a8ef2abc57982bd169951d69278c9305cd51ce2b5946b0bf951c62ad85651de951be7428e8d08ba35daa36d10d052951ae2a085390b8151a62a2853d0b8114fe2a3853f0b81519e2a6853f0bf951962a5853d0bf9518e6278f9b202151863bd86130eb934260af8d0928bf1a9c182545d85a20c02a2dc093032951667f98640a8af0d345964ee79b323afc22e8ee6a8ab0c4c83b5421a7c21caa2f8c5c90be146fe5cc84e31725444e079923aa17f46fc8dc4c118ace3044a104e95843a3a54746845b08be3a148158d769787044422f8b3f8c8a10d23a2c57320f11d0602180cc8e77157412c91b9217e4892342c77d0c8119d60ec835c83a71a1433a8552839f186c3ae41c989e23cc20bcc50b0a0a2ecc4c6898b0a0e2ef43308741039e072439d81790e8a19442a981d30d062f0a3a2c5090a0a142c79f8bb883a7444c1a68b3f050e491a0bcc50b0a0a2ecc5e08509177219843a281c903a61cec09a8179061630141708f58a88b06aca225431807650c2a29c0af07b1446637b943309811c5688c8714a8a31dd43b78692a89f3d64a26d24f1e7d512e0d686ff069131a6648845d18d1444e274911320cd51262b68692a8670db42b89432a88f01141c15445834e008aa21c32d032951060f084c2a87f1bcc2615093835a424a37bc6f70df6154a217c565085d50f6a1d875ca6b7002c9ad543b8b0a1aa42a954398cd22f0a8fec04323f9000e2858507000550de1c68be6a86b17442e984baa867174c2a9542f806650bc7a883768147142c28380a30b9a0e4a1e3c38d18dd000e40e8f1b104e20341e3800306ed50be2858507285d410e2308c9689db141c28284ec885f))))) (q (q (q (ReplayFast.packedGroup 6 0x404a028c58100a10d7e8008ec11b36117477442438ea21caa0d1c22504d505fe121817e81b303640108019003e004420a88fb06be258c28280d9034625dc060892d06a6254430580db082e256c41b84f311be13144ab819903ae07cc28c886d10d221ac42588350f2a1f042018401097625640a8848b11ea023c3f3812b037a0f8c23444bb86d60dbc90d441786be25444b180d9018224b4264909b106a21a420e929f12cd0d7e20d80d98976235c06c81a312ee0d7c4b188b712b603042bf8d1b06da0dbc20b8d3b094a34f220bc35f12c6105c060857f1a36350220bc1a312ee22dc4ad8507018215fc68d8967125a235c0698353098a13d44ab81f1033e03ec86e87a5082e3dec42c89591f223b0c13b8cb312790d7e2bf896711ae030449687df098a0d7c37047df91ae07e4060892d0afe259c3038d1b0fbe178c9fc457f8042006400f801111f615fc45e48df86da0dbca1f457f91ae10644b181f911be131425d81a312ee1dbc060892d0bf215fc4ad909b25be20d449e88690dea40a439587690d0625ba2bfc1a312ee17e4060801f0a960db41b7857e91bf12ec0d189770bf21f7a469c68f0e6122f620989508aff424c86a441f83f249e220bc14b1ab1068e38181a328ca106438181a328ca104c45e41a3834615fc45e841f082e259a45ec96303e61d944a784eb018224b41b6836f12a240a4434886b106a1f0444f909b2192256c849893d03820fa438b457f8346258c0f98765129e13ac381801f06d200441b6836f11ae0334464902909fa21ac84987c10afe24f220fc94f018224b4873841511ad068e4a781a30832259a0d1c0c1125a439c20d88d6818303040d1812512ee107c4b388d3117a24f4373894f0bd634cc20d8962917b234c0d180c1024a25dc20f896729f625440108019003e00441b6836f212622f44ad48d3883e03040d1812512ee14f41a6893d21024f9c97b441f8182068c092841f12c6418c13b89772072413c49e48bd917a23ea0d1c0c1024a030420d81a2916f13c441b41a38042006400f801111f6258ca7d895109c2030445b893d033a07cc1b5836d06de10744b386050ed6147443587c10346256c41b86f309e6130c4ab81d72436256446992cf00ce023c47a81512625234e0f980b7020a3c34878812b0fce23d245bc08d21011f7e1b4836d1192253a0eec76703b90c5e780886f2051077606a86050582167c82240c18182077446984c5133e22dc87294fb06d60dbc7ca83171326251c4d880d506a2067490d94ed134626d43b5902e862f05a4a7d88ef069a1f7c18b94ed1fa2247c4c780710582338a3efc8ef033a0d447ca81f10a16035448488df062e53b43ca8923135a1e9403887de92130d3437381f11a6644c447ed0390bc621ac13b87c1052a02dc0e048ef9f2a43940f894fb1282250c06a831729da24444a29111226122de46994fb116e035419288fc916f53ec4c490e511a607c42628325121a23bc373834d033a3e54a76830f06ae2424485874b116e409a4c4c36b06de142428588fd29e626226acc36b06de126a4cfcf150181237e1b5836f02a2486c4cf48d391a63e5447048d3898a0dac1b781f31ab2238c3be90e511a6237c6ad901b0b2e35a447494270616486c18d88dd2692239a6b4d0e511a640e413b904d03b643126adc1f30bc617e48a988e89ab3356448088e69ab31dac26281f329f6236c81488710c0a142c1b5836f21ca234c1a888df10fe1a6c90d88dc91bf0db41b786e30dce1bb447488df0ee64cbc2614d1783ae0d7253bc7690a2d26be53b89af0ed626ca53bc7670ed226b20eec0c1003e004406681dc91971d9c2cf922c83bb0a64a7d81dd0bf23e54210483786da0dbc91b41dda8ca1df430990e50a9e152c862948d03ae076c0ee91211e661c04a0c46098dce0d3469944a99ad2345c0798e72818303043098d5a858741bc41b88a4818303044b184191ab5030646b894f06da0dbc0fc82c3098a03044ad9093127a12a44bb8765205221ac3e0857f81860702254c36f06da03044ad9093127a143c16184c511ae07e4a7d8951129e356c06a876f0de613cc2618957018606740eb81df24de25bc3b492831e1a019c0958135032223d21f9c0cd1aad0d7e46b80d98186253a060c2c3098a235c0fc851529f625444a78d5b01aa232c1af84a3076e35642f180d907ee0fcc06085f912ee13dc3b291750dca114c434886b106a216444f8a77080212a4389857f0c1219142b291ce81b320b4418883510de03642004d59929e0b0c26288d703f2356c25d8ded205235644344ded8ebe1da480d85b912dd3566a7d895110b2415c49e827f052912ee00f801101990b0e4a78d5b003e004406694fb12a2188414d836906da232431d90bb0976256c26483b71ab23b841618dec89770db41b79093224212ec49e81e10de641344bb8277207141f616782e69ab753ec21088d712a20db41b781f11ab654044ad86f309e212ea6adc94f12a2259c4bb94650ec617ac4a788d7003e00441b6836f019a13ac061907d1ab624f41db94fc8e2f0d3438b550191ae007c008836d129e03341db80c31aad53fe0618792a9f71874a7d54fda126256aa7dc36b06da03ac20754f986d20dbca7bcee31d76116c77854f586d60dbca79c15d0935261e1b5836d0bfe181420789868e6703ac39945a58a6e) (ReplayFast.packedGroup 6 0x15fe1b4857f1d0a0c8c06c457f80320244185801f0022036497f94270efa51946f245459bd60f8c697453d87be0fb46ab4531811a419225dcdd704a233da0f6c3ef1aad05be3bc835681830b3c18183010ea229d2010c3e31a7d00661b4836b076605bc00c802119ce07b40608dbc8917158441040c186d23934016823904aa08fc7198e0b01820bbc71641ed883a18ec46c88b71cd503061b78e630c960da4726854528d23d843598e6d08b62282010c01902de08e41b5836907660084a3480c101b208040f64417a4da08ec99a41ed91c60af4468409999fe341c1f08d108043165c20c841d082616e431d88e711c2236c3b485050afe236400f836900220db406088d106a6182c066914d03e6147c4368869115621ec38286bd0dc623a43308fdc803305bc0f6801905760304497401982de339c03883691c9a00b41b58e59009e0db472d836f1cc630fc61e81ed0766008400c801f0022233447c94f512fa122c20b8419082616e431d897f12f2260c73581f925a603542b0886910de20843ca8f01101a026407d4417803200440f6802102de339c038801f11f208e420b41ed81de05bc1b583690766007c008836d119e03bc00f836900220db416082bb018224dc31d80cd229a030c6a783e11aad05be1b58369076605bc0f6853d0c46030406c84bb057e3e5449a44bb81b203041b58369076612ec2de816f03da14f42df85970a6222f4208841b0fd6239c2bf88db061618148fd48bd86d20db41b789af11c224d420a8607131a18a406d889911223e3c41d889f28ca26c4200909b1d7e0f7c4d290930e2e250a298c36b06d205bc0f6853d0bd214c47598cff009e4e746ef453186d60db41f08d071d96013c01680730a621f5410c8dea910b37ec2b291f2906f0db41b783df08aa3b5a3cdce1d07c622f476f46238a960da41b6836f1c9a398c72d88b707be39ac73391610e4e36f47368dc523a114f64bf841b11b20da4060892f057e0fce72691c51b7907b60b7836b06d20ecc25d85bf0b2e1dac0f689830a7a1e6c1f9886d1156188c362479b82de07b43cd836b06d20ecc25d85bf13061dac28a85050b2e261489889850a7a0da41b6836f10da21a445586bd0cc219a44bd848109fa424c8cc893e8f37181c302892f29f625e229ec6950d364c0c4be41ed82de1dac1b58369076612ec2df859703da14f494f886f112a1e6c31488370bd626da41bc4bb248a03623cdc6070c0a2644a7d89388a7b131426f84c9136e20dc4d441ed82de07b4458887107e707cc95041ed82de1dac25d836b06d20ecc2cb81ed0d2a1d0c34d930307e6265426c929f10de225431485eb134614f4311c30b0f3514f61b786c30cc253e41888e9487e707b434a93030d361cf40b7876b06d60da41d9859706de0fcc36186611fbe120409584c5253e21a48af88590bd6268c279899d033e22941f48f0c87e71a54981869b0e8605bc1b583690766165c2a7853d0a96151418580c101b224cc7a9947d110a15fc95992350bd61dcc4d141ed82de1dac1b583690766165c1b786c50d7a0c2c33083f325c64a8494f80d903da131426c835d09021dcc4cd43f386d60da41d9859702de1dac35e86610d8a14541b783f308a61364a7c9001117a13e4229830b06d60da41d980210a9600441b786232536458446f8f9f029122f61b4836d06de3ad422d8ed6916f0da41b683fd9c9a0f8472d43f390de22540b7876b06d60da41d985970d7a0fcc1fe862302de0dac1b483b3097616f42cb86290c0a180c45b94651a223b4c75f804f005a15941c8882506f122de46f883709e607844c3462382de0dac1b4801f002217a41f083e91d6633fc6a7804f0f1e377a1fec36b06d20ecc2cb816f0ed61af4362830b07e621bc44a88690a0a0dbc1fe85eb07c2317c75b8e4d0c4621ec25389ab0f37509c06c43fd86d60da41d9859702de1dac362830b097618a42ff86070c0a0ff43cd841512621f9e11294988f37030446843fd8a2a0dac1b483b3097616f41b680ef0842036420781db06a90fce1b58369003e00441b68d071d6a3b2c72d804f0aca47cc07780f307e505be1b58369076612ec2de85bf0b2e0db41b78981136622f43f388e3082a106c4c789af135a05bc4d384c9076e145c6838eb51dae3b2c436804f11560ff435e416f86d60da41d984bb0b7a0db41b79093128a0dac1b483b3097616f42cb85bf0fce238c20d89ad135e10544c789b3117a26041b6836f03e6147c436886b1156227c36286bd02de341c75a8ed71d96013c1fec56508b647ca0b7c30b033a13841a8836906d622dc7598cff07fa3c4c0a5816f0f36242a45bc3e10e2e26d47c780d88fcf260400f836900220db407787e7135a22dc467ce4d1cb60f8c0668d3e916f22dc0608936917b1a5434d9352916f03bc14d8f951a351f9e07789b313020dac1b6836f0a2a07e4969842110de53ec780893701a603643f381bf081e076c0f2835509360c2c9a489a08fcf0da41b68e4d1cb60f8c07d457f8d2a1a6c98188dc89770dac1b483b30b2e15fc25d47df8eda4ca220bc36b06d20ecca3492f9082e4a3421094fb201115fe1b583690766007c008841d0c76379225dd469124a036419980c111d6243c303857f08363e3c49184bb256515fe48e801f0022233c06682bf018634fa25dc91d0bd624a220bc15b0642)) (q (ReplayFast.packedGroup 6 0x308e1ef8c23186731c41d28c62984718ec00e854d070a0ecc2b98553051a190c64f84fb06ca30cc10585cd183e2fbc2ae916b237124262ac855d1845153648485410a9215344c249098e9e1a8c4848c59190a0f7c6354c5987d60f9462c49098a7215342a483ab13291a8e28785131efa32941f88bfe8d4314342878fc7123a2e4a32dc6a30d421d5c4c2865a905b14343b886f50b1512be0cf83b707ea20b441a885908021cfc2574675861e24249af83050e9219d23bcc7790cea517a70dc98f272d38160a294429bdb1a1c33b85529bcb3e6c6274db1822211742194da188ea40526b4c607135d35763b185eb225d356e0fc80fa9ab31dac317443789c210da6abc439093535060a888189a7b4b741e44945928a064202ec06100b934ee2d985a90aa5346e0d686ff264510f633c843d0901345e26f851c99af1dcc9db4cc78d4e1f7a1bac76d06e906ce10f8fc50b1206ca62fc0e9004530f61899060984b26a4143921f0aa52fae9478fba947f067c0f98a3e97b307e481b48a38ace095c4519164978f47bc1c84435822210d24dbc5470b12161c0328022936b1bcc39542a98c160aa24d9c4711f7926c6277852703b244e24d7c4df29dd206640c8050935b1624107856d0d9e3ce432785dd0aa5162e2c5936a90931b0c23588491151004600894cc93570044a6349a980224f822d2c0110b49269e0089122934b004489a49a3802246920e9c01103a526860089118933f0044a18499d8022508237bc0110ded266e008943a932b0044a2c4993802251124c8c0111cc9263e00893a88b5f00442d7498d802250224c4c011212d261e0089324930b0044846498380224f4a4c0c011281d25fe008925e92fb00449ed40178022005a4bdc01127212116008884492f300445f5497780222f624b9c011221d037600880dc92df00448b849678022456a09ec011027925960088f5492c700447d5495f8022422a4adc0111fe525660088fae92af00447cb48b9802222e24a8c0111f19253e0088f68928f004477f494580223bf20b2c01102c901e600880788047004401145538022154a4a1c5b90d4a48f2497c53b125d0f2626983c892830f8ca17493f81ce38da49ec705281522ee45d930c927702a49d242db8aa20b6a03bc15900ed24e62869460926f057ca2e49358d424dea499c01105361cdc805493183f24a0a497c54326b924b60f793128e331d9438c478d83ee3812106c20d0f1924ae0f7906692531da47fc42db8d560b6a48ec4e7178d24560f78f5e8413412c7bf401d803a106c10447bb8ee242ca104c7bb04123e3c00e420984121eec39b829b04220a442f185f9122a257c4b2894b03e6331c30394948413257c00e87bb0e6e083c10882090522178c2fc8965129607cc30384e11ff6165c082826e921b00ac8da47bb8f760c4492085bd12391eee48687bb1276243448a820f125224ac6d2825104a6335c1d88e1a92571cdc108829d047636c2494c2110522243448a854d041e45842c14925883213f23ddc213041e08441a383450ea24a9a387c1510eca0c3434d87bb22a21c3c8104249849236aa491c59f0c5d247e0ae9374915f43cc457491183ca0ae239bc9110e6e0072161c3b705852476a33939892232434495490f80e205ea486c30f0426083c18183010e9619d2485c21304223fd2402c1ef100a32ba484c7510e96345c1a448fba97e479a2d1c12b1ce905d600886810ea24ea42d140f583ea05d407a48f98156420a47ac6350c7a193a477c0cd210600ec8c448eb83e607c450648e983e613840619282803b007410448e7a96a3682471c4c3097a1bcc28048e19a7639241f78e6091bf2d9ca5e8a0691bb05cc67348dba9a629ba46cc56b0bf9235e2df832b11a3024413a48cf8aca0de2466d07f03c2406245ec775236522de3a9872c90fb1ddc98048378b2e1a547f7482b8dea3f72410ce71120639723fdc7510e591fe643e8ea71d3e0f7c758479ba54a01d23a3c69b0e8e3b0a3c2c08d293110ae1c3842b20050d660fe83588e0b1dc4764466d83f240d2311c2cf05c915fe1a68ffc8a9f44ac43542cd8c960b322a5c55d231d14f63028ffa886f030c37043c9876e3de21bac6a70db50dbe353917a83c7078c3ae436d8ad24a1a19bc6a706050b3608a8337059a1fec7d1436b8a12141c21b4369800e20ac1c942cb840e158c2e3916b1ead07b62b4919681b345340f68eb507d2353a063d0a50a7a3ad41f38d4e803f1d949aa4019a15a1eaa008c019003e031c0088d2e818f007c0638d6b036a375a063c36d003e37ac04e80d907c600cc1658375102e1e8c06381f106d237d40dd8dd686d300cc1b68deb07c60dd4409888d101a04ac04e836b1bd20dbc6f98019098a0da46fd85650c8a19b41e48dc705ba373c1d894c487931914337883f1e3a1fe4106811524160b348d08c25242a0f24896436988fa25ea165c36d003e37ac06c83e300660dbc6f9854b06d23f2c22d8df51bf60b846e3854f06ee20343fc82ca8a9f15842ad8df91bee1c9c8b0401f81b20da41b6836f23d2483c22987db102a25cc41b801f214a15fc3cd836906da07b48a6854f0a960b8c39391d722c251943ba947e8aff0dbc2bf83e31aba1174690401f8032004600f80110f0915fe1b6836f1dae11746c541ed87c207b206cc0190afe036419281251fa1) (ReplayFast.packedGroup 6 0x251c01181eb02460c228b2cc351bd9458616792fc853b0a745d084d117250a76270829ca2b713749b2515389aa2b62670c6a119c145463278692958728ec5658ac722fe2b0a3fbc7f7283a154a8a6c6ad0b290e6e356839aa26b3824672512d803a26ac395406180c205741d1512b8eba048424251298a6e150c34950c9a192260a891c5531fea195c9984e4583d60d0c38a4e3d9a223bcc6fc92731da5338e6db8e4519c6096471e51219b7a339c73492731cb144660b386b11c2538f66db8e4519c638f42ae802b2531444632b82e69e0b26ac782510f94ca2d3c8c28b46a2033fd418250059fea40120c9c1e5032543ce0f282f5056d43c601d81949d2f3fd41844dad8bc2154a62ac251048a36b20b0cc5502c23a5a4b5c96b09f943765fc8f60a19301040ca50c78ece1b1214fc5650ad20a7c70150198156103a3d8c1730f613b761ef8edc8db71d5c3a686da958b1c545629018a17f04fc01150bd8ea242f236bc98d0dad42f62f08ff4a1671dbc32048bd931a22f2852c5950aa5427630681d3267d426e02e83a2a12f19547db508da0ce30540d7508b85e61c52833c107020207aa224d2a30891418e88f8420a0c337b478250578eda301a827c29b0e6e41167fa8714a06f138c9385035a0722a8a816c1f303e2278280ec20505ea07aa5b1cb63168a13245b244af89aa12ba80cc6f90aa5144628886ad0aa535962338d6487370e6c2ca500b8766104c806500983ee26fa801d0650e9a48d26c7c3950765348e37b93389a3f4ebc6c74d1d9a3a348c1f08d1e9ff3119c2328eba9feb1abc35585529fe71bdc7efc99309813f4614d87370c36185c0e98f048bb7176c38a4fcb8d961b4438a4fc78baa154a7e2d0e91a9d063612f818c831f076c0f28ca5031d3ebe05680ec9ed33da46884fab86aa0d5c0ed90bc9d034fb47404fa38b2a253a7cbcf691d253e36789875129953e2e79680d89eff00743b789870e553de600e89818ede26043204f6982e636627afce811eab3ce467b4f538cae0bf461a85529e9740341d94f4791c613e279cc1731af53c9e4a381ea9e271a0c3b6872a9dff00a491d4efd84ca3f92770c64f0cae0baa67dc25304a233ea76bc98d12a13b2616b82e69d631c843274ea7881e10820c6c55b220106160c6818503d53a7e99989769d2b48f436e8571131939d616a80229ce7046c011448d90da21a44298859091a123c39e81cb095939c64a78728897f264c25f4e65931a02344a84e5786c60d9c72b4e5d83a6143a72ac2bd160538de37b84c09c3b0d0c14541a9835206940114e0f8302061c64f4d718ad641e2684d129226133ae3ba85bb2035329609d81411265266e4cd91588df70f3c37d9441081d19d61678674993f30548414c998ee2427234ec4e90d39321602f805b03d531fe12c90e898e311c49264c6da2ee057c2284c6b8aca4072631c6f50e59004633e801098bb02c40f54c5986561b724bdc31112f531261ec83d70bb612fa45cc8b911b131061569388986f0ea424f41b3a6c6333202ec1b300b926b60d989ac8b1706cc2c548f5836623d2071c1b301c530d60d994dc986706cca5d4c2b8366539a611c1b3252d073e0d981ce983f06cc684444b8366112a3fbc1b30fed30560d993688cab06cc32a464f8366193a607c1b32609301e0d9926e97ff06cc7a34bf98366312232bc1b30cad2fbe0d98e0e92cb06cc4b24121836604825f2c1b320592f8e0d990c6855f06cc15748c5836623125efc1b31f892f260d98f8a92a306cc4a84ba583663ce2562c1b31e951d760d98f268e2b06cc3ae41eb836607aa350c30b158a3204675469d8ec24b9a2e6c19d0dce1c52289c2bb1411143e4c686da8a1b138435041b38366307a1bdc4290d3a12420d9c37b03663264286850f235a13e227dc05704ce41ca1bdcc63075a2fbc60f850d0a260dec5d284fb193e108431d8c41194a094448491c517fe0f842e644fb8ad2143428984fb04b246e43ea8f0f23b610825d2c50d0a26318c61983ab193e108412c91b90aba18845c8c7d51e1e47e21bdcbef183e03bc1bd8c6318660eac9398c9e86f703bc5f78c1f0ad20dec906804f273a09446204a178a761702486cfe5061124261f791c48eb700cc1bc4759822a24323aac5671ae11d3e01a8e548a9b21bc7808d5a8367153426281b30eaa1d3c9db4739943e132c50b46a382a245f20d9c1b30a1a143c350936f17551a8626684e31749173628785130e7115360d9850f0d420a7626e8b90836706cc14e8c7e83670f7c63183ab053a31fc1ef8c6303660e9463841b383660eb45f741b3993e06cc289850d084203bc9398c1e853b492c35141b38366144c287854d07aa31fa0d9c1b307be0f943ad874f18d60eac32041b387be0f9c1b286210eb61d543a787590c76327c27d8c230a860a741d683a917f230dc2ca81b3182a0a344848c6d040e094c61585a10b9a220444388770fba19144398c5d1792301a14ecc9f17fe0a7461a8c0f04be2f7a14ecc9f09f60a745f18c0f0aba42fa14ecc9f0eb61d6462c920d043e16541d2828d17ca3054615855d053a088262ccc9f09f61d6c3aa874f0eb20e142ca81b31212168444387dd18b2085c5ef4c59993e13ec48485a1110e1f7464f91b9183d308e1f38bff0c76327c27d83df0c42308c1d68c37182a157412991e50b41))) (q (q (ReplayFast.packedGroup 6 0x2e0aa20c41b297150fe1608a0c9bdf37bc559543ba21a512c8e1543180aa239a2e5c5cb053101567e68f99012a26443ab8054942f150c50b4ee988aa3ba2a05cab91472397c86d53b7890a121c22884f311b14dee16e8486a6cf17549e045cba6ce172ca05816f00ae0ec436e94e50d064dec9e085d5276d4dee2e5940b00ae05bc9bd542f803a50cc3998420a84339b472684611ccd507e7cc8fcd1322239aa0ecda308c237eaa0cce991b46375aa05c3150b954f6e04693e68daf1db436b4be58d064592029c03d012a014c7cc8421040a103c5f281ad28f53ec614786d18baa2362365c6d10d953c6678c8fb08b97172ca0593db22cd503e75d8da31be9489e5189226a817172c14785d527b6509c02b940b27820bb2a05c5cb27b60d5c3a58f99007a3f8c4c452f5a93a4bd2519ca33057a0b044fd4a3394660aec594540995c62b6c3048aa8a7db2b745729039155528c651882bd058227e2518cb27057628c2913d22715c14f964b182b6a7c300cc69353db861e172a9e9c2bb05822c2a9dbd477275f5324832808d0bf94ea60a189728a970b3c1a487511c2500c669c8db90062152a9d2cdb71b4638ea9cbcb971582167c5ca45cb87620eb42e548298466154a2e5c5cb05b220a22e5c3b10b954deea5c9367875a4d72978c6ab0a8641d48f89397061145969e0909d8baa0a3a0e3c549038d3f360068fcc9c97121c24284ef08a1172e02b801d0b9615c414785d51fea17549e087210e361c5496c91648b97007472585f50bf63fd402b828f213a023461583ad0b954a9e5a78b4d0b3e2aba2e5c01d0b9651dc0708281056e0bd49788cd48b9739b47338e4d08c2172a84ec343254d392e84e801d00ae0a3c725947705024a9c01e894725e300f403d8023023247ea953ccd522cb1b1c557509d80ae52e4725c28f26ba17549784e2b9f36164c1044cdb88a64592414cdcf1d0a38cc97a91c48683007466d405785320ec41478057003a175418a8e9480af0a3c20e8f990c6a17dc31e85f91052454447a80570baa0ec41d4801d1fea1c541a192f926f60d026ddc2ed06873f8c84e4057851e10747cc86350bee18f4414801d11ea26142ea8413076210641d4830f1fea015c38a92f904660a2c9b38343203915168f48544915b350c2a591e9254e36ea2a5cdb91c56152c7254829851e17dc2ea86350c7a0ec41d4801d1fea015c01e8cd51dc24be21e5c8ad10520f2a953d1e907c6349a010ce5b004239328ffc453254d46561678346a13b3e6401e809513120b7402a4e9f805647fa51fc4cd147d183e307909c981f18cc74f48b98ba222e221ec4f30879269e8ca89a6934b00744d249a38a72268a4b7c4eb181d24be2a4892e92b300744b746fb803a256237cc6f924dd185630a86fa98c71dcc63147798ed23fa218dc31b0ef1458e01c9162927f056449f5399896211b429c83db003614ec2275321811602048afc01d004505e62b6817886d30d941b445338ece457a216c5330859414e3b39052a4bb53546274a818ece2a0288bc4e124b9303e1a69116849b173c6074221849a08824b3d32112cd1d3e2be874ea5f317dc00e898512b6165202bc41d1f32007404a894700a6015c79992f8a72f077c98a5391969e2d443348b44a6f73354155823300214dbe9168bcea6d7537c5575369861a28427ccc00b1f314d9607681eaa6bb36f46d18e4c88cb3aec76084651b014d5660a80cc9b5b00746d64193994a064a9a9c03b2362025299fc291053200ec9e54da79b4e2aca81ad035158d4ce618a945e99c7338c67dccfb1992097c6ed533597022d2c2728b64a65f2be49a48b00a653138c5a843dd87ba2aba992c3052642251a980d30115710f761ee8abea5af4b5c6875101a202083c1805323898613042368500a627470c148530d849e339a1eec4eb15720f745505305802608da981c2331e654c06536830d16fd4bf66868e6704be3bb297cce1323e14b9e28084fd096a121296ed38712bd2626990898887cf399c69f83e71cb54b3e261846d1c6d4ace2de8274a54f373c8f48e8499df3724717825119dd4a9609181eaa06b40d4566529b94f2297c81c8a7c86830a3c1a091f0a5333cb414952979f160a4a943c7750db10d061a082e4a507002c8f84bcf89ce13ac5e7527185aa0d12937c2d7068d49b669783e91bd5497e39889b509f1493637b865e8e771cec67c524b9dda37d476792731a1936b64ad8daca48307dc5324e0d803a16bc3698fdc8b4b1dbc2d286410c1a3c1211fcc5519d2383411f8dbea46b0d34573522d8a2a13849164ea18cfa261239dceaf1bb21cec7504cdb8eea336a916c4dd237d48561478f2d018d336e66d86408a9f1d942a7902892af255c76c520d858a32ba905d4ab1d0947ee084810303d514462888714a3f31dd42d251ef931a4f928f2c76f0e5d1b5e4c686d70e361c52059c0b307ad476e8d98e3299bb16c42a94c5598aa337411d8ccea3a3105ca0f45cb9c9a172c6de51cf84be094c66651b59ade36f48f48e4ca36733c41288dce9d0f094c8f48e86a35b1bcc38a508f83de423a1cfc39f22d541860a0813b0045336e306860f20c108f612a823d19b50b2e1b282ca9bcb379496551a58ace4e728d0c9930979465e6ec8cf904b23aba8c7d185156945fe1759165889a0d7a365c6cb22c945c62b88692a2d7) (ReplayFast.packedGroup 6 0x36ac79d8ccca97b08149aa547f803a253c7ee42478832091a9b4cab314d20c345b453138c9e51228add369137d448e9e1830d240142f69fa8a1ea12f184c9d45001803a20a48264957850e154a123c247032a050420e93810531091e2dc824685133a14749824928fd091ea4694d308260eac1d386370c7e313c16c824712ae4a5c2d385b1083a007480087511fea52f41449082a003007438a94c7224617741484957a91a0b6494b948d05b24c047518041001241cc00685a70b62007480089570e294006355882921790ff61fe8e6a848f534ca4682d90c7e18dc1d58413048e4a5c2d385b1003a24dc84b9123200252a44c45001883a1d44a6a4ea39e5a0a42123d4d3291a0b641d58413252e002ca4694d3126e0b641d38c4f0c7e18dc1d5841304924c042d385b10b2e00740208ea30e2a091c4abc9870dee138427e8d4512ad3a8e020948d126e4c0420e89d503f2007434a86ab1fea268c7518ab31f6e456c8008fed15793a8ea4680410c46114c9898ea31bf243468748ebe9d47114c0208623004a1884176868f25d63a8c8688e98a9ab0334144c0ab05121782a69c41d0492104c1d58e851d2651fe6e7947f292a43a41f083eb1d163a3c7be88f9096251baa63c6130286531aa68c0631311533602094aea98f259c00d8972a12f184c4d348e389f2425c47154bd85fa0b922f6c5ed043103b6076875ca403480453954bb91ba28e2a55c56f070539861ef8e609cff43a473f549d9fea08cc83b406180c20ecaa4dc605135d4c3610885d91bd9476e1d38ea6a07b076c81e4ce5a3d2339246ece3311ba35ca124d1db261a476c12d8248a92b4c3ca3fcdcf1b463a12a08cbf90aa508f611e9410a8f73fd4183546982e633faa32cf5920153b661f08ed8a8c342dc2a9545d890a121c24a9090a863075c1aa542f9fea0c0aa0fc7230e2917062b685c08bb317642ee8ba4a8373c4c3a887dea81701c40fa81dca17f051c85f53f986fe008a124cce704aa36f211ec23d04914c369868ccca7ef181c9fc4249849233329f0d2eb26fe167c9e1cb37069a2e1a999d4d126654d66341949a9b2336046c884551b294d4e5b5834d16614cce2b889630d2617d48ff50a592c60ae41418ff521494cae61a88d8a5e3264c05952d99cf23adc75a82cd1c51385e9d88e16a54b0b4c95e51ff8e421c6c82251fba7821e0461a4a75859e29d470951ad9d7647a46fa4da9890e36a42424fcd9326130a010c021020a3f32867c01d12bd42763ae895ea09f28e4a0d8a6ea043008c08fc11f254905ee271817a9f9f0e6c4a74fcda6a600827ccc68f05d9347e3bb947e9a3b347468f83e907de35fa02ccad7154a01645604e4b84a643a26ddcc790a924fda6d4c4b508a1351627e867087b7176c1ed48e1913618b2084c10911c1345e6db90e91c752f96a6c8a44953b1dcc8d64a47a666193a2edc5d70bb5091e9b68246934b00fc541417b82f607dc810499185ea0aba4a8d2d9180d24d634086dc924f24d44b186d6915b031c14e940e8fef00744a847ab92d61212318c6310fed172e7358e5b07d234fa010c3ad0041021684e85fc80f713ac55f40598ec617ac9ac4057986a17f2018c76d0e59008614c80310042509c02b835722ce1d2c02c85d3278236ea02cc3a9004200c402b835503b60d5c3a691670fd63a9a029c3a91d4d008614c803100ae0ec43d58021082a2184010841b0762014c02b801d075201ec04280310b960a3c2ea8059288a4c0462789a50ed6141417382d1059e008c14080b123f64bd406382ff098a350c28b8abd15262a8455f8ab510d2181c99540598042015c04280310b9622b402c91ff1b5d22b614785d52785014e029802090c33cb414747ab97ca1b7202cc727018d0086010803100b100861d880310b96015c01087ab29ca1b7434190788f57172c01883b100423e649188411080e51ec2e987ab0bf61bcc4308d1b23e1218688f8fe3209e1c8417647ab9f9a3e642e5805722ca0bb49fe803d1fc626440bf91f1124e2a745708ae513ca291c56e87ab03ea345a287c68306871db42874059851e175402b88e7003a0d0c02c82ec868700f41a18757283d00c61878030821304248678d4485f324d44d4424790c21c52084c3e128c100c618a80308207357c0da8d9480ab17d47fa8d42806300c42e58055010a01ec20a841b252e040c08480570762007418585cb00ce0a3c2ea8f2d134a22b4095875d004602c48fd80c705ea0be4123940b1a87023461549a58ae24594390871b1fea023438a48ad820604241758cd505e20bcc8fd80b122d5015602b803107523f344568055053122b601e82dd286101564738c4f00aa108488f823319aa50bc33d916480ab239c00e828f0506015402cc57122ca1c8438d89a52089015617582d319b6392c46f40318062014e14785cb082a3cb401040318b96517c7cc85cb00ae014c02c803d05ba0d0c7e7805525e21abc358845323e251747da83351a3626cca3d8d43115a4f840184059882248c485d91b50e4e4592029cfcd1f32007402b8da9007a0b741a1802300aa1d5c02c805323e136a614785d51f32007402b84211b5215c48b2867b0e421c6c42290449b533354175911f1b5151861f48d38a8bf393469f83ef1cd5517685d8411246120a61418828a8b31a9c4b353e180724f82a22cabb1bfa)) (q (ReplayFast.packedGroup 6 0x164c15590bf00220baa205c05d0766102c83185d5051a0c543c093c1084210341ca8fbd0a02115ca6a443d8422078405691f11f760b5416e804718bd102e210843d00ba0a3410883b328ba46bc20589a90d963ac41888bee8a8b46542a287551d812fbe210840b05ee30aca6b80c729725082365c26f19be447c47394048cb3084415582270502408221ec05d042217542fd8e770842178c1d991ef28ba0e6420589a9125e0bac0a3813f12e653941378cdf11ce10f21eec1c723da15c4a1993e7081d0e7e7a6840e85f347b436591e080bb0e7c84e91e7051e337c13780cb01920be400e80b707660404083805d07ba0bac32c90850a023ba46f743dd85be4f0479592eb07b91966243848525ce2fba02ec01d05c6017484285011bde3ab422b865925d50176171812b01de02dc229813f12be012402e819927fe37146728cc51b72521c6e0509d851e0e7c84e801d0766403c9d78101020e53944af8571277a419284ec28f073e007484e4ce5a73a339284ed00f0202041c84e439fa5020e7c66f826f05f200748f6936511ce46d436591e108a6538e72690e91b794a06171828f073e337c13782f926ca239c84284531a2e420c9e292ea881b0bdc8fd8cd4873f0ecc210904b29c90be614782f901960324a7785f50bf600741d98101020e10349528ff5073e26a2206c0cb0192007420652498eba4c2a206c2dd128e3a5a17cc28f29de337c137801d0bc651749b294e3084226a417c840d2492480c47380412106029c21e81490312060c0f5443d887a2abc55d8ab91e424a02a77c5fb275d539e38d87210cf6537a9d7c3b329ca412c9d78420a9cb0c447cd53ff9ca251dc72f934ca6cb412c8f38420a65313849945281a5024ffc3038b010b3e2a4a727d0e91c9d321664282f526c94fd69bf92eb23c60b049fa53ad94aa01c454c4d399352253c32f4d279a4e43a469c52eda42e531a95ac22504dd103620683b2a493239c8da50858a0250845594ec79fa23a9649982b49d3b36fc8e28e4e9cdf36fc737825919d1037606e90849bb739046b981b51a7d33d667a83b2915f1d9c2cf88af0d7d3756a47847119a936963028b2e9a53226441d841108360ecc59793d919930e1435b47979bb647a474e475b9a523a946ed8da51baa332479d87970eb53a967528ec704313d2e2088f4aa33f4bb48064e1598be103a1d0c3a1189d317e0728c5e99eb30d485087148433086487487d31d3a38549d68cf49cef517433c48b78e9a22da228c4f50ee232a495a848126e6534c0ec813f0de61bbc7ed8450925f0b7449747559d4a304473b8ea50ace3d5c8cf8754a2a7337c5574d939b263aea790c4e122a5352679d8f21245134a669490e91a911fee3a587faa03f407c92454e38cf651744d4514d87424532a6fcbdf135109ce3128272a9bb1c7c615858b0c3d446e00e92a52236537202ac5fb00a912d68f6907909850abe8f684ff046e12d425982aea9bb47ac6a89044a9b32fe47da54d788421014a6ac0c716893ab67568ea8a9a700742fd894f0e593e8e00e85fb1f45133e26784d9098e2d22a63c94706113e8e39687531f453b1ea3885670aba3b1aa59d353237e465a7e7c7531f9d080e1018ea916d613ac5a24fbd8caa3ef28cbd19722ff37648748e9a9fef13a42738acc88af115ca7b4ee985ba0b3c8bf8315123a3fdc627491d9dd23ab49f0891c9dd33aa49f08eec923b3bd42308ebc921b3fd44864457923a118422b491d9dd23b0214ec91d05393ab675684611d314a3e0ae849d1d731d2c75c4659a48e493c1a383450cb24a3a267c4cf169551962cf862aa8c3167c7ae536f8b3e14ca8dfd36f237d436e03890daa8bb0ecc1cb8420a73720bc1fc52c993ce0d344e94dc7818603e26d9cdf31b6637ac1668dc6a32b15146ef475ba8e21d6a126c24d11b13b7e6fd8da31d813ae63a887570a213ade6978ddf07c637aa6cfc3130041115e22b8eb69b2747a469783ed1be935966b283e31b16119c76f4d85a49e535c22745ef8dfa46521bbc3770bdd2a966cf8eb91b26116c6c249db883a18844ed8ad515ae42c455244c38dee130a949c0c313a936d62718a1297c748b42748baa92af1da435e45db97c6255c2ed4d359c7238c46da89091a69456ea5490829eb7253c3954f4f9fea41da62ec04f273520460568c5c831f063c15c45db97c651822d0cf4f1a8d156e3b092c88813456c4ea4303883a4daa139c40903d5091e2ed8f5a842f091c00e881104e652342f985f71fea0c0c16989850af20b3c2fc862119864bac7558e990ab6085c2d0522fa5d61fe280cc0a520313c2666084671a2535966b28d209a9f33fc0798d4e9ceb27844f3860913a5204631d824784d6091a1bbc81106ed36b65638acd0c122a8a4a1d0c30fea4982345cfc91cea0d1a144d1b1046d091e345824708320ecc209900b201e51947cd8593291e250c17e865d2036184ca59877d0ede25cc0058f0905124c0416c92cd19c236b4a718167212240969758ea89b5b4cec00e9103252648bc4148dac9e1305040ca468b8d16091c8c390768d1710641239187247a10741d98413070a330c1449011060e07640f28163204a3ccc6a889d5260219040fc875f0a3e21a441a94e08513104c20e82888cf319e434585529b57121424b945c910313d446942179102221c78487dd042e) (q (ReplayFast.packedGroup 6 0xe8606e80b50ee6017438f8bf9064e3ed206ec323016b121c05a801d01ba0e8402e85450da6263c0184545803a032c0648f871f6a251c2c3858501be041c080916a890f0e84243805c897712ec7204487811a1c9438f801d0bea15ac82240b581ba0e842fa805d0ad648fc8dd80b512161bd47d98fbb04fe15143a586d50e4a1c847da8587082a3cb424f905b1f0a120422b84868a8b2fe493185da816b0e8406e805d0ad602d436685a9011a1fda05ac56b1f0e3ed498d8585293230ac05a44879bde112e85d8b44816b47c414780b523a2031c55740dd8742017413280dd0896242c1468fb303be06944af83a701bd112e06e805d074246ec48585ad262a26a2220d3c9090d03762a2805d0b5a037400e89a90ad6253c13283a1051a479c06580c9047203bc2fa8415020e04041d3861f1336112c2298679090211044af80490cbe3b046ef91a519fd197e87488851999112e8ec865f01be077c2608eb108960a7422b8ebb21d237d232fc01d12be3ac4090811f0ff6197a2a2c72500ba16b406e801d0ad6253c13283a1051a479c2fa84150c3e411206ec05d074210542d685bf04ca165c2f1830b003a0a3c4d488ad0a8a1e148f88c0f0016006c75880dd29a61d7c9bc80c7169e2d2c5a685330a3d18c66c9940e8a8b0174132828f115a16b400e89a90ad60e841d38415237648fc2df82390bea1c0c2cb85e30616131439387250c621e148f88c0f0036195c32a88e308a615145a78b4b0eaa2d3221ed11f051e47c445686a887430e8402e86f9003a17d469d843d0dea0a34937443d87421bd402e86f91792108430e83a7003a17d421e8d3a8df31be41d0805d1f6a16147c392a88df3017413283a1003a10841d385ad13521d6c14686f88eb726a488f843da62a43dc16b867b087a077c95e934b0eae22dc24f8c70887b0a3c21e90f70eb50e86188801d0bea01742b58313062a3e1c7da931b142e47fc457828d0566239c9018587003a10841d08927276e051c48348af80ba3ed42c388af0841249e98591b4920f23e470a48af851e15ac7c3931b115a447c21e840e915b52fc8e1475ba21a103a3aac533253d1aa6056840e8aab3e6c66f454d8e7e49e2158c9330561145e0f9851e892b097c1298cce85f30b0482842af81620a3a02ec30f00b908660618a94835f153428b41839a0247a4667411d85820aec59040e78306327a02ec31300ba106c073811d035e519c02e8219051a09bc2b881c70df6239c9e085d10ae24f9c66f826f0cc2178c18582df1e563f2c17c8453092a345a10cc2af01cf017420d811d0d5209bc07388e7035e01748f68cdf04de46c472092eb0766104488c83a281cf0474354828d035e519c78b82b1056607840f280e70ea60d2c53086fb0aaa1d5c66f826f06120b741688023004a4bac87d82191bad1aa602e841b0eaa1d6c0d7811d051e337c47386a9115a114c69389d501862aba456c8e7156650846b784ff05ba512a354d1c325d61aa23adc1af0eaa0474147911f1e5a09fc66f92eb1c2d1aa635493a48eab047413746a99a6e38ec1f18e3e855f06bc8b24289a3da0a22101cf9b076504763aa8203023a15c43308225035e519c02e85e306163d2c20d86b105f2015c18a86a908a60abc7208495a7864dfc24a92eb0e8622ba157d3f50d95080e08e81af26cd015e2908056823b0c54112805d19aa08c415781af0bc60ecc208948f023a080c14786a9008224744b985ff092a1b2e6eb91e91d3112569f093c326fe1d9c69486288407017420d841105de0abc0d79467051a09fc14084950d964d4c10142af844a01740d782f705ea08c41d98f4b082214842918f3f1baa0aba354d0af2152149a24ad4211d5a485485e940f283a353a223c44721d24b6474c44479b66375a206cd6b21d23602205d203261509e6825910d0e6506be02e801d076610342fa85fb035e09e485091ff076617d413c90a10ee2106c4738411003a17ec228925d1fea4114a6e86f329e24d1ca004279803a17d42fd892704f21a3c99942798bf617d43b8801d08a209e429388b7296d09e67fa83b30e3e30ac2c5911b12c506be02e84110ee2106c00e83b3081a17d42fd8f9b233e0bbca478f4b0816164c48394e705363f0c24b84952686111c69182ad116e4ed42918991035e029c9ad8ddb2882237c87d8d651d8238a475a82791cf1152e2a18f8518d9115673184551c99103602e92b5003a17d42fd83b3214209bc205c3b30ee23d2c483851080bb2fbc206805d051a102c3548453115a48fc8dd85d507664f047cd8cdf0a961d6a5f7c40d00ba0844146840b0d5222b491f85d50bf60ecc8508f9b1fea47fc02a937b0611103602e840b115a1aa45f7828104fe0a342ea93c108a6103466f875ba5d61d6a206c40d07652fbe2fd85d5042210541d9919f0f091aa635488ad00ba0a3420585d5042210541d98f2d1f36337c5f793c10a024214063947697df015490a8aae8d53017413f88ad0baa1aa49e0850129660c5448e46a98816017414684151e5a0ecc07091bb042217ec04682b70286164c3548828915b4ad41378755a9ca0eca354c3b307461aa46a18e3711591b2e1758231217d102e20587570e9a1d4c67a92330817017420591af0765102e02e828d0622102c47383b31f36337ca02440b80ba0a041d9840b20c6103610882ef201e) (ReplayFast.packedGroup 6 0x40d425480590cd22ab456f80c32431115e01e8323007a0d5c00e82ed284e0b9c1aa82ff059e1d340ed80610f2e115c14791c300a51e5e47c8797123b014c13a479791f2476a207c3a7081d00f6042803d05d9163627094fe85af19a4a60425799c23f9411e403d84ae00f4042897700c200f412b858d010a0b5c030808505ce0b4c00e89a90466418a2c6c08505ce0b3c169801d028a40542c6897f12ed1636a398501123a46fc9a98e8284af0184042803d0b1a4c04a2282d90812095c47387970042267a3cbc5e30b2e13848284257810a0b9c169811b003a095c2b980450f2d095e01e858d010a0b9c169811b003a095c0a3898305af51cc01082d6930717ec3cbc9632751095e030808505ce0b3c01e801d131e095a2c6c061010a0b9c16782d3007a00740a2901504ae17d42fd89a912fe3fd47a7858d11ce30ac7f2942127fa2da212bd4730a02247455991bf26a6376412b879692ff17d42fd949d135125de4738e32920f39fc6e442ff920e441496391090ea21d5c2ea85b7208900f6030897f0f02021417682e7023600744bb8205007a051c17f94bd08ae0a3c408932085ff0bfc17d932b04d925de0e391ed01264ba413585b712ee3d4a4bfc5fb0bea0214173801d277e3fd44bf82fb135216b4136492782b6238e7fa897e80c33e54030403d85da36bc020803d08af3ec413a406180c2021417641598e964faa09dc3b308220e8a030c13b00c200840ac813b08ad1c169f0937f1a5218aa22bd473010a0b5e1738ce1059e4bac74094c11c8104ee0ac813b0762021417392c7059e0b5c7408fbf1c810b5e9ec93c326fe4ff415f923500b904ee042827508ae0b5c3a5808500c205648f685b711b241e42ea83ab17360b9c2db811b003a0e9c627813b028e12047f98f8488af148416bc08504ea056400e81c712ee02142db82e723da3d4c135413ba6160a3a030d0ed010a0bb400e815923da071c8d19473010a0b5c030808900fe1d240a2813b202a008c77d845713262ffc05785210981115e7e984ff08ae4d4c7408b6880c306540309307202901860ff841100c10b5e7ea841102b2468ca3981ff010a47b400e82ed24ce05040a2813b09fe018403f8e0f13262ffc4998faf051d0186030819682b31dc47c98771010a0b5c3828fd70e3e13c42fa85fb124e468c042801d05da51d40ac818f03023bac822418f83fe056c0cb4159827605040ff801d194a4a3ca6c82af13063d2c0ac8281031d0abe00e807f1c1e2ffc157802282b3065c0ac8d50887b1d9c31442d7803a17d42fd808505ae00843b88ff5132213d421e83ab074a238c473899fa7fa338455e4991803a263e2fd85f51fea4d8417693bf1b5e4d6c4d4804123e2186c119910685af1dc44c782e705da046c6d7935b261600f4147826b04ea16b42a982d71882195a4c7cca926e607643a8897e924f0eb48158194923308b41364907a20a0894140826b060e022c4a342718b5a08b413848e3a9a608cc7d148afa4ba0bbc6f24885861e021206ed37101b91fde0618b508eb70bcc61a45858086480c2c240858626021233cc3ad075609ba042c085090f0eac01840858cf20214243803106fe15cc2fe85d527ce1d14175828f05a20bc417985850a4a30d23aac4d509d62dea33cc487010a0c4401080310eaa15cc00e85f51fea335433c475580620c4400e8085090e239c2b9837f19aa4a9417586f992c60b444d34679803a0e9433c86f909ea22dc2ca4679874a10841fd86788a4b14949aa46f98ee2253c9b9419183fe064230fc1ff2311021601890ff0ae6121c30f80848dab478c5c2461fa57e15cc1c1800b21fe00742fa92a51fea33548f889a912c60e942ca45db874a313a2c2c01d074a38542104487862200c436a847505ba161414691fd2362121c2c3c8e70bb5161601886d506220b7414783ab0ae6007493384750baa17f430f8543116e0e942c2882911ce161a36ad01500611aa611389728cf3339c7348e0b1a92396232fc3a51d4d187e3fd8d388bb738947208e5b1c5a0b3473145879c8234fc0dd8e668b0b1fec2ca8d38890f00c40229267003a15cc1c18487299a22dc9f345838b06345a018c3130061151600e83a124063852018c03106220082158c08b26420a041584487923242fa228d35b01160332225c28f1c8a47c221ec68f08a10e8600e9203133d0e7e886828e86b70244159c08f004108fe33d89a88373178c6998ab8816b28cc54f8ae3057e279a02ed3df1425011e9bf87671b4a4702018c05d008e16fc01880b4808f01741ad80318062106c02e85f50622011c00e856b290647fa023c315008e480c146831100623e5402e856b1f6a3e1c98d8a170b0a0e7c1598f4d11ce39041d08c2b1fae11442278ab326162e8c0dc823e874330aca10439f8ee21bcc5fc4047862a00c402e83111f6a10442c2856b26363e1c00e8f950bea0a3c796839f008e47fc473942108a2112a1cfc585185500c6018805d0ad623649f385d1179200c402e835b862251ca126ce4f1b7d03765d584d517ad02d6126805c808f43cc18482dd05a2011c4d34031816a1dcc1ad80311f1e076c02e8323064e15ac7da931b0b0e161454e839f084100c605a877300ba0374018871b21b900c602e80b501ba0e843b994d30b0e22dc0188c631f1e10f421040318ad63f9445c86d30061)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19609480650be600f42b8801d1d2a0212102c09308a106263b08712825300f400e818900ca00f400e867d130a246401e806502523c2c10283ad0329081601e812900ca11e420c8f0b291a178c0108ce10c4606d20edc23512cd06d639c9024825304a42de801d007a019433e8919130904a600e803d025206262d38ea08253007401e80650252008433e89851ffe05142f98e9500fe022420c806708a6523433085e308260b9402c81db09063e148348fdf0dc606244d086ca831306d40c48e9b1bb2529472141db8be6016400e8e9508a6523433085e3098a11bc27e90931f9a1b8c3658189a7764f6447581890a9e1fda0dac1db27764f649e181f90a9e07a40da80c3173d06269dd93d903124f0a0dac1b503b737247178e87120d06d69dd93d92786153c94e81e9126203545dd4189965e4a7406a89308253085c09488f5130904a62d380978b260eca032c03d05c60192040c5bd201609ba032c0650656020401e8571010b23d4349408180ca16f400e803d0ae219f44ad8419130a114c2f9841300b20214137867907360ea4040808b25f21d4404b8fdf0ce203749018630812f00742378fcd09f9021600e803d0cfa26142c8806504c616f42c99327045e17cc209805908320b7c805847308f20dfc8d08ccf01ba485c066809680cb00f4171803d003a01942d386390c66193c4c24065984a106401e801d11ea2614032831522510196032803d05be512c27e830f0626021204bc97f0509021601e801d11ea261416f8635119a104c90b944b0be615c41028ff5115e0214976854b06fe120a042c01d190a402c11a81a527f1019631a863d00ca00f42b880850a02025c66f92eb13b63fdc6be8dd91d5e38643a786b322a1025e04285010c6a18f4032803d0c4215c400e821f219a45444c286b30b260ecc87f809725d6276c7fb873a812f14046718cc50eb10216032803d0be615c400e84530cfa3fd40428cdf25f24bac1d286ca810b17cc01e867d003a18d42b8863d208a1c044c28689082601648cf8235189e02141d9837f1325019601e82df218a24043be81d703b2076c2f9803d0ae2178c00e863511ea104c8a8898508a601647ed808519be36b4032846f08e625ac8d6406588a604a40c483a50a1a0dfc03284bd00463c8404b83668313111c14681b4810b333c805850d08e612f202ccf6510c100f604280590bf200f202cc059068616f4225826d05ce17dc31e863506dd01660c48021011201fc22582e705da046c60780891c1e0164157444b984a06220dcc7ab0a0106261a1841906860624959818905ce0d0c042801d059e0b9c0dc85a705a626120dcd48d19c24bac7408abc83130c4c0dc40e78312039a0dcc31103710a16264924a837306e41428ce505ba010490b80cc850b06e467282dd28960d0c2f985f7010a007427e8ff529da081414285a70c7218cc56242858bee533c16e8de50be63fd4147943b02560a14185844b25da01144c1444b85ba37942fb85f31fea0bd4805901508ea42fc4bc863d00b6112a672d2bf03730c4c0dc4ce3a7b2338a0dcc3111a020c3c185812b068617cc2fb8085037212ec9ec93c324024eec94e90da8eb339bc6728d1486cf3b8c7108e7b1bea34341b387589a030bac1a185f30bee007418782d319aa26142d38cdf03713396128825f01e634c2517ccf71d56097c720497f92fe399a0dcc01d25d62afc31e8635208a1b8c0dc473980f636b2269c19d067913262648a2b09a62862264c4c90e71134e2698a2e999f17cc31e86351dc226143808bde998b48b499a4a2da33620a24bfcd0d01e6357a4b5c4eb09c22b7a45ec4fd12d64932264c4df099228b21b7c22d17550d0e01e8085803a02142fb85f3117902161a1890101090d0e00e836f0bea17ec1a1436f85da0dbc4bf4ca58d4e4cc4992801b1d4925fe36e86db003a3294173811b038e16a42b5801d17fe25fc21091db051e010462f42ab85563eba652c5f70be616e44c69286993f480403893d893434ca49dd46498c920bb21aed1ed0fd6518c6a289a103ae077c0f0835d07ba1d2c7cd830698e317d476b497f8ba63b5c83c46df931a1b7c2d48e5c8a1b11e48eb41b5881a4ec40da897e81db4d6c0768148874346c41d040dd8a1a0372636c20f29cd318e20e93da986f0c54a2c4c2b803a4f9230cc6192299151e2a391f8934700744d14c258622367a607c2131ce52ffe1088fc688570d9c21540198ed600625f7c1072119058629d8160978f0d8c5e34bd78dee4b3a5e4c20f1e4d2eae1098f5280230074008490b92163092387c1f70e1d26862b889a0933b00744ce4b638eda44b2267c4cf16c50636016818c97471804301887696f715ac561c5ad0aa52a7661b8275133f0e9c24f4991874e0192488c2d31fea0c1c4b18910921f0c34487498f824e19743cb498399be031c561497f9f8a3ada4bbcfa50766462484d4885844a4042355c5430d564cc23cbc93312c60ad222bc14304621d5c4c440ad857e27f2030c08900fe008a02cc0ad051d00f601e830f00b2115c01e806123da0d541ab82e703b21d2c3cb82cf23e24c14183479785120c1a030c03d110a509a02cc457007a0c940108061061e43942f1835506ae509c17682e703b61d7c3a694730256046c15a8ce104ee0a349d493ed028e502473a805909533fdc8df40598a02) (ReplayFast.packedGroup 6 0x1dd4320861113b2406c4e8933b003a279c20c89e12262342443583b50f82183c4eb8501076e277c2609069033239d496483e92265007e20e861313a20d4c2ff89e70a124cec4f287610d361c0443f86e70dca274c4ef86f9035a4b9401089b902a207bc7ca801e8e031074380401f883a278430989d106a618444ec80db0bfe279c3b284e3003e342461389df076a0e148ee470190e244c420c89e08df310744ea46e387da0fac6b1468ba522339a33cc4f311a507b623181ec8ce30484a1e463989de10e44d885270ea24aea31ac669263e4b02319c02b0f1118c630c86f68c2b1d549a845cf83e2030c0de4587954e2b3c54c92df15b1037e14c830f0192032c00e8311083a03bc4a390670b9e161c17582d305a20bbc4af804901be36a466d8def0979173e00e83a505d60b4417792dc8b0f032c00e82eb0aee335416986f880e701cc78f92248b0b10e406e4583a3e6060a081c58322aa040a2c1cd7b1a9606dc7544559883a121a2aac3e51d69037e1ce80de853b15cc01841b5853a06d22a5c0dd24950f760278ed082cb13841ee40df82ca037a126ce671a7e0fc473541fb9abe3bbc7768d0d22263b3a0cbce6f1aea0932047d10d052101de047807682af1bd43b8872a80ef0c4c03b81fb032e055c867915c8a8b4b2c8bb83a28a8315541d94235997608d2228c56308a1078e7f590c6816302c40f185dd1c390a7e14f8de68a4b037c29244a19d721282292d34522d51436a3b84c9a69a39420f6c3eb03d912e61f58edc816712e405944bd9cd236f4a0a8ce6896b504c8e792d688ff51dc2708e5088a311446ff855f1c0111462ae85590aae380a225c78f1bed111e4af923e87bb13545ea439ba73621aa1a1c34303ea28321b7caa915220afc4e94367850e0a421aec98726750d0e0e78a6c85ff138c9be428983e649d2142d0871229020604082dd00760a1211dd1351c12332c11d8cd881030a2401d801d05d60a644978c190102169c2d886370c7e154c2ee908a81030bac497841908a615dc4ca8f7907661df46d580812016337c95f82afa5d61b2a144c03b05210a1614c94a921060baa131c3eb07c2363211acd0319fa0fa465b4205844a447a0e7c1f9201106d64bf924a83671414284850b1771051e1d2924a810b0aec580403d80fe251201dc01d007a00ec2b885f50e361c84042814702ff26ac4c681ce828f00ec042803d0bf200740bf9332810b007401e803b010a051c390871b0bea15c48028f4f0ca6537a0bfc03d0d1e00ea042c03d007617d42b8801d028e02144d5898d0b52532a042c147007600f400e80850bea31b433d8b7b04d9021601d803d0bea15c400e80850e361c842fc94d9004215c42fa8ff519e9051e01d85f9006200f42fa8571003a02167fa85710d1e31b495490ff25060e0a032c22904d9011e33b8d3a807700ec032803d0ae2071c8f691e117fe011c1478085040a4fea042c03b007a15c403281c723da2ffc023828f00820b848f093e7010a3292029d0ff051d011e01d8065007a47842b885fd0ba241e49f38085174a011c9fd808b05ca007468f82d10842317c029404780ca00f42b893e70bfa174401d91e123da2e9404281471202011ca2190752519011e0108ce1008d051e0e391ed17fe412c68f8420808f00840bf403b810a00ec0748239007a19f422980650ae247b483c8bff008e11dc13140e987560eb413a4047810a00ec17280e9007a01942b8867d23da2ffc14781470bfa4f9c094932d0d12114c33085e3003a2eac17f874b23620b942088f95025208e42f782fb153a14941d1808b0766165c02382851a2d011e8fb8fbf27aa1b2c20681b30d3643a4a348046828f15c483c93e702521a2400e84210b0a4f3c0da8147027e317c8ed891c836b41e49f391ed05ca120c5d58f850f0250c471b40e9810a00ec0948065007a15c423e85fd01d20b942a085cf0a422eaa094c26d076209aa074c03d0d1211f401d857100ca17f404282e508de0074210812923f613f430a83a705fa4aba01dc03d0cfa1a2404280650ae247b49f38bff01d23e5411a828f00760dfc23f83ad295e065412b817f91ce52ea01dc5710cfa47b45ff828f1f2a1a24a3985fd27ce114c2f1803b05c2051c0a2813f1e563a9401088e705121c142c1403b9f2a120c17285710cfa47b45ff828f0d1251cc2fe907908a600740bf8011131e17bc0f0803b1c6e095c9758aaf0eaa45fa0bfc28f2362174400e88e70512160c0bf92eb216e1a2c7e481d703690a1646e9200846b03a47ca803d0ae201942fe85d10cfa47b45ff868928e64f9c2298085003a11f428685210a460a3c17291b11756268c0bf88e71a2e4bac3458fc9036b00ec86494ba81d300f42b880650cfa47b45ff868928e641e49f38085003a108482580e9046e0a3c0bf82350b0a0a1423b82e5024e15c49f390790b0a007421080e923da2ffc82581b5004202241d48544836b15c4a3990790bc60ecc1ca867120d20d740da42858ae219f48f68bff20f2114c241826385c2111a11ac03d0ae201942298085003a1434237812911ce345c27e92eb035a12d2094c35509fa075c25a40e981d20e641ee408580ca00c401e808521fe4592042c31100ca00c401e837f0ae219f48f68bff27ce0a3ca5782df08e61d142c28f950b0d019601e812900ca16e431c86332625)) (q (ReplayFast.packedGroup 6 0x2dc2f1835b00ee107407785f5051a032483282750f56106c20a8aaf26f21b8c02c848103321eac371801d05da04ac85f850d009212f2240c01d08a63ecc82d8f210b0e40a4176886b217e20bc02483f906e251c42c144418e8e15ac2fa86df0ab2007406580c906b60e9c20a83ab02020164220848113360b9c79a8f85136e077c82d46df883a121c2fa856b0e8e0d6c00e892729a61b7c2d6923f123d249e3a3801d0bea15ac1ad876d247e0eac240891f0b5a3cd4173491f8ad610747c3947a906f19145e34779803a26a404691108e8f007402a472b99e23a4470894891d091b8652e830d166d1aae90f8ff485a70b4c35545179ed6414a094d0e31f8502460488a65062604a2138d1b1053104a609487790122299403b8a9c825309c45a7812928ae2d443478b450ef22cb41388b4f012229945a687670a2e24f43dd8b4716921d1c302891e8a2f09c45a78b4d0ece515c5a8868f168a1a343bc809114ca01dc501801d1696145c26e88691ef61cac49386e115e608944d1472b969a19840488a6500ee280c1388b4f29724a9c41b450f8c02180c332866b111512b62fc8f788123024418884ad01220c5439544ad895a2d340488315169e2abc50188cb28162d1c9e78b4281231de44be850f169e515c5a8868f168a2b144c6813503de2cb4256819d169a25641128af30c0e02445c88b4b09ba2b625c8cf590f76513256ccfe910d61f0454481bc81232cb45a28b4f158a515c5a88b470e8e02424acc4ad169a2cb44be850f169e1984a2b8b510d1e2d14562898d0cf61a34808893723ea25642628ad892b3503486b895895b32d3c5a38b45026a515c5a88851084a02465a487bb012125668088b47060e077c0f2895915e6181c3a38b490de6507c798474786a213443a34ac58ece12b45a6498d8a1e05a416c945716a21a3c5a281350d1a19845a781ef095a2d34953876723be2d1c7ac901105c23f946bc497d8a1e2a7420e945716a2090c4be8169155e26343d54a9d85da277e8ad8298931b515c5a8824312fa0a6416c80cb0192262410e8fe492fb00741768b9b05ce0a6408d895e8feb00ec1ad827519c22aba287d45716a200743fa85fb0bea143a3fad45728362d423a3c6ed0a0e1d1a2d5c5ab1f191f9e18a8cc68f4f1a0c3b6925e895b10642564779807609c4395cb4f08360242256c27101222d3a138d45716a200741388f130bf617d44c683150fbd09c6a2b8b510ea2007470d4091812204a63598129003a515c5a8897d0ede17e420e86410532261c395872f0d1e1e9a094d45716a217e42de8f788123515c5a884ad0ef2023404887e715e502462568b4b0ef201dc532831128ae2d449df926110d23dec00e8415012204a45a18271043e0aa44d493ee8ef312b45a68b4b1406108401d820515e60afc30389df14ca4cb45a284dd0ef21fd437049df81a62cb43b4819d06a249848178869168e3dec188911520211b8637087ff1f21222601d82992952420c0ca44ad969a2d2c3b486b312922cb44a6945716a22abc95388890cc212b403b8a6505b249849b7886d10d2178c2af88ab106a216439890c7098a1a6434b888b0b8e41ec5a484f3168a408c0e8906f082a2d0a256c8890cc21acc9538aaf169a2d2c0f98b2d033a25244a6945716a2280ca5c803b0e62131428e949720a221a439f86010c06157c42c888b0c8a19942568b4509e62d22444c6b3254e2d345a5888900ee280ca5c883691131acc53282d9120d20de9c68b4a8f4f1314a2b8b51016e20dc27887a6906f2abc2628b4f168a280c596819d12922534a2b8b51169613e43bc87690de621bc7868f01112a04dc0988837035e45cc06780d116861e0c4448413169a4a9ca32938d292e18047b84837803a4daca5c85f90ede25f47ee901b0e2a198441b47a78f4e106c50147a796922d1455780b701de10645a694b90f4e247e2088b428f4f07c4596819d01aa03ec3d287a70f5a20d442c87c111321adc76193f120a60e145a38a65123e2d3a4eec41d0075276e2338c6a93b30fbc7c147b184a24e7212ac2550f6126c6077895f00924e724c9c4c309f9263e2e88ba484b3157412c8b912371260e2ae8b9121c126062ae8259009e18ca295c4b1221906363138557031a14ac1bb45f19e0e3db46a9834d0be125fe20283b292f31bc484c49459db23bba499c7f51f2124c6a549320923b258c9c44919a49e0baa2dad31d216516ae00e876d0b5616d47ad4907a63e498247fc0fb1ab60d0a47ac22b0045090e3a58242919b1c8c38e864f282122be6e683e11ba517b62b185ec90ff23fc5ca8b89172e2854a058ac084c7361c1318d8307ca35fa43ec41b00751fde08b90668f5708e40108ce081af0444014857b1e3620fc5d18877245210d41e080d708011e3e3be901a8f13251c8334081883a02023acc19f20a91d562f58e6a8e9f0edc82f4745810e24ca39dc03b0c811ce60e8913a8e2701c4382c02119cd1c06353887c8df31dac82c90528dc71b8c3b592c28dc72b6c3b38adc84fb172413e460fa4822d2a2d2d1470dc64b8475f401f883a007c2d289e4803f107400f868513a9007e20e841913c2183c4dc926110d220d400f86110c2627644e89095070a313c4ee460f883a536c4ea401f883a007400f898113cd007e2d28703003e1a1437c45a58c1e00742d2460f883a) (ReplayFast.packedGroup 6 0x19d440082c5195e27fa163c125037f06fc163841b169611d45a881bf0fea0b1c18186d10192032c4a58441169e0c444bd88d10d2a090c2cb86610d1e3fbc5a24475837e0b1c03b83030e0621cc23a8b4b0c1e4ca4898886b0f820a6405b81c1165a0c44441907d0ada2342441c94b016e032c06481c1128e2cb41b388e290e706fc163870328ce01642f1830310e611d45a548738c122cb436881a512be08ac18880c088eb06fc20d82c6837f06fc18182a914c90bf617e826a855316f489241bf883a0c0c23a81f5037e2d442de803b08322d2c2098f6310d221bc7bd8f0103ea2bcc5a180d306224abc13a821f00ce0aa43ff80f6837f0c0c22081bf0bf21dbc2de864088eb107450144418606110423a47f78ffe0cea220c3031296110223ac8d7058d0c0e1819476823f11f423c89dd0e4e519c3fb803100760d6c13588730196032417281070202106c08f8bc908ea13f23fbc7270ada1fda439c35b0e4e27746b8856d08de519c8f691bb0836264a230c4611b351fdea4f947327ce263a1cdc0c309c20e6c28c47d9968a2dac2f58b6685871354161434584fe0d140f081288f9353146e7408780864d5203ec07d010e06a23dac3b113211ece20d85008eb30afc0698d5a8d3f184c91945ab80fa021c01144898b124cc223dcf3f1c5511b620e8077148910ce00f89e28773013c2c0824524a90e460408420871704443da42d7805e0b5a1b2ccf71a261c3468842d7805200dc65b42cb8e8649da153cb03157e0aec509422388ca3fe42318ef0812b0d6c04a4073809e01ca0e5c9dd006105c60e5886b0f824fc20b5c607054d04e63b38922825f1ac4462410d91be0b5c36a40a1a73211b41c1800b001a36ea002cedb07d2358476d83e1000a3af204fc5f7261500163ac8043234e37dc77a80051b2e11ec1d683a50bee343c7688149009e05a403b918101ce3a42002cdf70eb2469c77a82071db60d9401a88730fa61f6c3ec8f1b0f661e7c44682cb1dca11b41d68f43074a343c768804f000a027c3c183b9071e122422684b5242639f204fcd0f1da200d409784b523a900166fb8ed1009e3b9478d8035193632741038edb06ca00143c1810d1f6e1224111852d11063aaa002c04f000a027c1dc80a102720e3c1c8817102d61a7c81f87c8859737dc76d85ab08be0ef43228111006a081c1b2887305961f4c41f878308660e2c1d28ed08eb33b6c1f28eec8e47057460a88a48a43148439185008bef04643fb92028b57488c5e141618a920582215c6830b550846108891c868713443ac40e581ca4f1a0d2c1a524e1073e0e783428557016c155429d8bee0a7202cc41d00b10e261c4842a803307e400c4213842624422ebc01d214915462eb8f4886ef15841bb41618aa20582452c07711dd1e5e00e87969053084441446d78ae247fa340c68127291b4620e829900b20a3a2d5c32b0b5519560e6905c8bab138c2dbd13111fa182223fc3110c45110632d85bb065648f21f3c0670b2e09d212bc0d5033e0edc2e787bf106a2164200873f114906d62db8ac281d307bc0f889be80b3106c02c85d501d217f446c829d06b64e148b380770f5609dc36e81031d0241f49f64103a0fa4baa074c08d06b6016414685fb02064e1418891bb04d622e42c48bff082a03a422087f51e5a06d43929214836b1cb432a8f46820717ec2ea821102061b5c2d48ed6820701dc01085fb0206095c01883ab0969040e1468077004246ec7c785fb0e0601642ea821107ce06d401892ad0da20154145847f28ee357c7788df502064d6c0628da108a6304477141b580ee17ec1468021247e0f9c7c785d5042206d423f947b01de3e6c7c38055249506d61468077004248fc2fd81b487cf0a3403b8021247e17ec1f3893d036b03840da82b6927b01dc01080ef0baa0844a3d8f9b1f0e44821f3c0771f1e2abc1468021237617ec02c821100624ab402a86d123860f9a368c21101c20a0415b814319a242fca23448789c62e120dac2111459051e14e85fc80b30d6c0a380590baa08440da871b0e422fe44d489ab142e3ac413584151a5906d63688058828f121c02cc077036a1eac13a828d23761754a4f887d27821fd438d841500b2130479080ef028e031a0dac28d237615c42ea8031293e4f0438d868f070621f420a83a5001648c426081b48feb17e43fa803107561fd4188803b1f1e0d6c49e91bb255a02445178aae927b17e449e80308feb00ec1ad85f512b24cf43fa93bf16f525664ac803b1f1e25e23fac03b1f1e1fd24bcc03b00ee1eac557495980763e3c2fc85fb0bea318c00e89590b1231c47c34959803a01dc3c294770182024471782d90b52399249ec28d00a600ec3478048926b03f444d8d5891ff07e484f88fe924f2d343b18b50824346ac2588549290a113c5fa8120923f0d6c01d48f587de0632375c40523b11b7e2e984b118f24ed400d844f186614ec392863d20f118c61f48d8a8b0f18c4288458383ca0c12180c163060115661f58e608a4b185c4bc44bd9fca51aca17418d805a0632163ca03237a2d32134c2690041068637582c703410c26a638309019648fa23ac1ab11e9012620a91d900921d1c1ad841d00620a3406480cb074a1fec0838101003a251c3c48cb30a4a335408c8475246e2fba240c11f11ea0bec60a4049888224d47c78747116e))) (q (q (ReplayFast.packedGroup 6 0x1d161918e328e77068c4f88b1b0fd61044588940b06462a5a387c70f064a2942387c1a3007627c41608a9703ea3e5458b9337064610eea138b1d09c619d421d8aea8d47165c36345318ec645b224acf8f083a0164a6481472005068e20d81a30e1e08045b28af7092a1874825908104ee2cc4298903916d514c6351904a892b068c387820115ee125429886a380b21e9a24ac1a30e1e08045a9841d16ce18145b5835b00ee29a45b281f7168a33143ec89af0a7a235c55985010929068e0928af70d6601dc39d8b6103464da455986a308362d92351c07714d210745b3859f27a1068e1ad841d16ce25544a9807714d203bc11c841b16ca068c06bc1f702a21a6c3b392a121ea428c4368869009e22ac41a80d683470c2c0d140d782a21a6c0fb90f503ce1d9c8a793490d46428c322859b0052035c935473b8d6601dc20a873b0e8a0c44559841b083a2d9c2cf8b530c0a1d9c4aa895300ee29a45b281f7252a4a8448386f90abe21b445586c50d2e1a6409485eb0bca3e223a2c0770d661cec20e8b67082a2d4c302876714d22214559859f08362d940fb9295254221b443492cd1eb222ac4008b31058a1b1439e87d909a609dc298473b861622149b4470f824a2da236cc6f121a91aa613794e504e90b1e3b99427058e0c2ca6d89211ef20a441ae859724a22b7486281d714861dcc3f18fdd17f21314330868d0d1e3f6456a8f47026a108c424469f86b63f8a324d1390872381a2e3cd9128de05cc7dc42db84ea183c2e380a905b5183e2d4930c855b0ab44d642db8ada1924a24804123d60b6a2e3c0a900ee420c2e341ed9af6390c71d8db703da391a2e3d0f100ee4f2a2c8c4e303e644c47bb81c088c3118c23044bba1ce2a4a23ac5290f65110637a8f1283b716440ed443f9caa2afa181c7ab00c23382158ca6500e22aba0dfc00b00360c0a094c129037e0c44158443b90d61f0443488010fee0702032c32b003a196c2dd8ceb0eea184c36c864f00ca261220bc1f114ca01dc50143778cf61a342a942b1844a24dc158826a8613007483043038d52269a13dcde1044a1d5c13582b7126e1d12094c303025201dc19294b8825304a4181827b0d6606fc184827f21ca52e416c9065155e2d3430d859f29250c2620b827700420c240948377284e092481a4417861204a418181bf20961084801837784f61acc16c8377004204a46778aae86ef0c24094830304f606fc20b85e300761fd48b383772102151c5a68aaf1696183c2ff859f1ff5105e0df8299082e4bdc1848129060609ec35981bf06ee52e434f8fab18763f94841927e882f0084148830902520c0c0df827704fe32041bb94b9284e40d21bbd16701210c2618181290fd65102094c303061e52e420d8303061e06fca5c80e106ee007418482ef046608c4094809100ee0084368895f020e1d7466a8f6119f50c261878303297201dc0df80e100420ddc00e8785293223ec8f386c70a8e1d5c3a9805905023154184843f05e20a643da895e86ef0c3c5574303a9da0c0c557876f16a211041bb8419169609ec20e8a0303f206fc3098313184a12ec53291cf096a105c038870f0c6a27748798365168e2d14148843b0ada20a2220c30b06ed0c0e20e803b06050dde20e8a0304f61acc1bb802105b229940388cf086ef09240df83770112425a1bbc1bf0c26050c20e800d003600ec181874b12cd0c0e0df8613003a19042d885a706063ccc4d181e50aa6195c74b4303837e104c309864107560ec42d88621060611047498cf11d0a00b41bb85c30b8e1f5c745444184f61acc0df82d9207a429c8004391a366482a181c1bf0c2619042d385b1003a0c0c327832fa5aa154a181c1bf083a184c32083ab082610641c885a70b6209ec359947f27223b7a13dc303065e09ec22085b9297109ee092841b083a0c0c0df807714ca07bc5a6847516a2249c14d8b4b0a8e09ec20e81bf21021d5c3a6932b25ed09ee814886b113e1f04434880101222cb4373819d0c1240e465781c11e7a3e9c495827b0fda46722a3d329169511d623a808d08ea0cbc18181bf003a52642c49065050616cc76b447588820cbc18181bf003a52e430985af20ad1106480832f88820cbca768b4e88832b2c23a81bf143a0b045a78f9521ca2ea459e90b117610c0e0df830308822b2c5d88547143a0b045d68b4f0f1e3e5487285e31752182459e4547888211d60928b4e88830c0c23a844100ee008425a44758882106c2208077147606fc0f78acd158e138c2a38475158244c409a886b0f8215fc55190e5155d151e0df80e120ca41fc13b903488eb3f440df444188ea06fc3ba86130e750c0e18184410ede17e4320444186060cbc2208475920252e2220c1bf20ca01649ac4303837e184c181832f975a2b2c1608b4f1f1e2872181c1bf0c2e186c00e8f04858f38342a38641267618345b141bf837e53b40df82c70606286c9e98ac9065e2ebc48092ff064a3e541918bad0e961d2453d8ba7122a421c9af8b3a865f0c0c1638a1b27a62b2492281be86070b1c0df830313da0b0454a832f248a2c3a197c303058e27b41608a95037e240497f83251f2a0c8c586874b149a2c241aa891503b221a44008675060a48345744303858e0afc15e89d7037e3e5419783311432270450e92ff248a0c8c3a58a1f06aa24540ec8869060a) (ReplayFast.packedGroup 6 0xf1c5f6415998c20454019815908a6117460282e1013e311c03b8c53210623e40548c7d059a30c20acc159086204140198c0505c2311a0acc84110361ecc1c68bed0762327208ac0330376056408a8523036e321c08a841b00760f341b58bfd180a328c1f7942c836f12c4a42867082b306dc0dd81150a161424208841b007612545c484ed02b22e2a0dbc36b036e118c64b41b7879a301208ac5070a0a04542858bbd17fa105422d8ba0822b04542828509173a142c9e78b8e822b06dc1b58bfd0066142428283ef0186045420e801d07da120c514411597fa030c1b583ef036e0f341b880330a12141408a801d07da28a401d83950932302c63a84b1079e31a404e8a25196215b4412411597fa0dac1f781b70a16141403b849b14fe0f8c651811500650f8e5fe836b07c60f34601813523d2305a24dcbfd06d60fbc0db803309360f3c2c34483994618442b8863d0c7617cc25943ed8a1614145c780c3144506de0db8077082a0f341b58bfd0a1614145c78a7f09060fb409a8c08836f06dc01d852a836f2ff41b583ef025214bc0db8c428a5f04a41e68c0089070f341b583710a1614142978483176514ae1e68bfd181606dc656449b86d6219c5fe449986d62ff41f183ef0076320a1e6c3cd03770dac5fe886703750f361e68411079a00cc17187eb0ace3d64285850916a90f361e68593092a142c2828b8f079a164c24a8405189e14aa0acc50b0a0e05642028b8d085f18e43a5842e82b312640ac849a8b27155443045658ae21c8431e85fc879b00cc64985651e7e2ff41e681b28b0f527c65145658066324c202921b06d62ff42848505082210545ce803b0ac9159e17080328acb0fbc651449586d62ff41f783ed1959116e0618a2a885f1d2432443cd8a16142420d84111716030c510436b86d631821e3c7b3103e21cc643436b97fa0dac60e83a5078e208c3d98c6e878f0eaca128c9c86d70eac1d283ad17e62f745f3838d10461f741e68be085930e9463041158ae22774a5041058c9604541b5409d8eb6432a019c033075a0eac04e8f1b074a0414a1b8bf2820b00cc04e8f1b074a0eac3d983c718e5027601987d3075a02746538bed19460b2460e40338066318424a8c97187e0fac094403398c200cc653810517da00b42b28c0508b610bc4ed8c87101a12c478d8f7d0f661014637456597da00b404e8ca3194e10bc6438471024231f460e83e11b4500de016803717b5116e04e8ca71946301463e803708ce1592082c033020a329c2b3845b08ce321c6028e0f1ad9159e8f48c1c8acb0f147a888b4806700cc5fe452f8a1614140d98439176514b628385090a0a2e7421c8ba08a5714242828b9c806702740198ca2892b0274651403380660e941d583ad18de14b464e403398c212541d38c6f00661fb44068f1b092a0ec43d98bec892b32746308033092a14aa296cbed222630fa295cc6f0eb61fb2276c50b0a0e14245c58b8d08722e2224ac495194e15944a084ed013a329c28585072086328c63e84b107de10145c644ed994e15944a08033013a142c28388cf1026328c63e886507de13b42028c9709622e3224acca7006610bc64343d5871a1ecc64783b117d106ee0948c3e813b125404e81bb0ba60e942b983ad0a16141401d8415083648fc4c581b31d72127a0ddc09d194e12542b983ad0a16141c282803b082a0e9420d923f2376262c5de81b31fb6130c5eb9375088626a45d994391781027661f8593013a04a41f181bb18f9093e2b288cf1142203c2968f108377072c62686df193a174c6538567013a1b7c0e58c3f04ba1ae42c38c6f080a0f5436e850b0a0a2edc5e08df116b902766538c3f0b26072c62586df18ce159c24a850b0a0e31440dd8c6518260a3c12788a30fa614bc3228f1d18b614ac62b809d07251b7e24a85670dbd219e1f18c7c904b3ae48a546df8a16141c282803b06b610541d3841b247e06cc5d98d571779164e24a8bfc8b0f3c641c644b38a22161c37b84b30b26486a2b3c495194e30fc36f8c60849f159c12791268dbf410c5fe845b08a604a41f18c7d0dbe321a3adc8250719015e20e82eb05e61d6c02b8780892b329c14684951852303401d810517c200ac43387d31e3a028c61c888d8aaa476224ac03b13ba142c2828105111a4e1420d8415177e2b3c15e8b13092a2d62446c9dd0aaa0eac01891670836142c2828b58910b012487f488395720aec57e4873908610c23fbc0330fdb158491047b38a161424a1443c587c20f123d3c31505d9155620a803a897312e42aa8ebe8f0b251475d477ba922461c8484753826a05da3a2c6a727e51cee1d58d35261e0e4232dc04f13b100f600480130079025e04b813a8c831dec32045bb88220e9c1d48976887737bc46f829b03450c6e21d831b0b7624046d345bb88761cdc18d81a30e76090432d85bb247a0cac21d473b920210ea2ddc31b034610ec4808da70b76090218dcaf70e8a0c2ca138745163a0c2c39d8a51087619d457587eb162e2014162831a8e8b2c1c3a28b1715ee10ec27083270e9a140471a474d864e509a3a2caf7268210ea39dc43b06662bda387ccb5076510ee57b94ed15ee2c640d189f1064a29440fa873b162e4cdc01d870f061610ea387ca510e762c5c0d189f1266e21bc44a886d11561c3c58d8745152e167c09c8743218d)) (q (ReplayFast.packedGroup 6 0x4a942ca89a8822b0154018804907560452024c68f0091031e0af8446809300ec02486d080ab031c176811f075600742fa803b00aa08fa08fc11f0356045600e81150bea00ec2b2805906b6155491f8053076601544d48651148e193424e8208822b17d401d856500b20d6c2aa80c9019643fc08a80551352291c3268161041106ae06382ec823f3e64063c03b00b2005c08f80c703560a3a063c03b00ee1fd42aa901f018e500c04f41ab80ee027c23b8048823f00ec02c8f0b110a0a3a02ac35b0aca1c6c241401780760d6c02a811f24ce005c392871f0e4e120c3bc4017807601541ad811f10fa1404238805924ce13f48f6845308fa519c157856b1ae2130c8b383a7035607848498415098a178c85f801700af01dc9bc845300ae1b2a157d16706b60ecc20a8275291e330c92382ae823f015401d841500b221f48b3801d08da15c4393907927ce13f48f68501248e114c23c811f08de130c0f0835b07660164077887d04ea523c661872b05724bac7aa846489072fe42c583b288db01541764057a7764dfc6d28ffb0b2e1b749f04055807621f414e803124ce01543a38479028e0c3c3d3805680ab0a742808383001e0152232c077083a11b4524904f14763d0452144619856472222ec04300764e02197d0732752425c3cb92f32635000e31f89dd0c2600742d382910506000c17386130cae277400e85b10b4e0cba22dca4922d2291222cc1f91269113e27e933b264510e679a9100814704d426e80a2886316242b58baa87df054495c43d78e3a507a180c22b06010f160948e3283fb05140fe43a3825239aa1a0ce531206392218cc88314190c0e02c9064855733047e08d0a83fb07f40ad8318851703bc01d419780265342084c551021104561d985750e1d03764ee85b9068102961188c36806b0e9420e803b074e4cec218841908260ea414891af006a08e4137900d0d52524405281df092e422406e8925078a065a052c77b013a029201ac41d074a00d401d8291235e52a406691b10862106420983a707520a2c0ef8f7905563e6c66f8a610a8a0b7c08a42ab83ae43140f081df230e4c0c1d19091096a10e2145c41d006a00ec14883a70832104c1d4828b19be3e6c155878f06264072145c41d074a00ec14891af04ee52a41d3933b2362106420983030a860e8c145878f292209fc84484fd245e40d2145c549262a0a2a181c41d074a00d401d8291295203341d3843108320454181878f0d0a0b7c49d4303874e0e9420c8431006a107401d94a9019a045414891af04ee4cec90191b108260c0c29b83a306fa3cfc227928521110c0e99d801d19122654859945105be0d2481a92eb243a1fe208ac41d007602042bb85b50a02322408a86851565029609483f2806b104c1d283a70752085c80680a508260e941d48217201a10c420c83a707de107400e8621240600ec8c3933b060609d47cd81670c261e3ca48877b08720f5c3eb86490b86481c25491b5022a00d47768e4b1be910e604e8aae8863104c1d283a707521074218821721064034052c0a50152413413a946288630e9420e80e705c6020404f43ef93ba0e9c1a043ed9ad6119c6fd43db8e2a1bdc1ed43e3a53a1b121efc0d5095d0f561b083631d650f364578dca806b360475d8ddf1d7e3b0401a870b0bd90f1e0158cbe878b0274094438f87e60e3c6978ccd1bbe37e46f480f30cb50e3e8e28cff1d7e353c7598563009e1ec21c6c2c10ed201c4186873922890dce1b983b103290dce4ee8373048651521b9c2e11fe102160428abc85fb4bdc47342f385e60bf21b5cbdf046d0d767819336859b00744ad42c985361cdc4b1428d86ba4792000c0011f59088e000885a83ab00048cc41cb80021f320ddc00103a906de0008794836700043e54179800221ea0accc0f26490456232822308c23652082d0b5097d028e3b592ab1b85027625c8784806733fc68684631981000e2b6864f0aa500060d983a7000231bc0ac817900ce00cc04e8003189a30746708c8704aa30141708c4706da46dc0824003983a00cc3288179013a00b40ac806719c2045464e8c9708de06ec0018ca30ae2475c359836d21821f4c2bc8f1d17fe028c6184115813a471408a83df07d631f43758ca282b302740bc8033193a30740db8c8702b2072a0dbc033036e072e1718c04836f0dc463f845308c606ec00181cb194506ce0008c6e82f32fb400083a918dd056622e942b118d027600082c918dd00de23b93b88007122c7a883c480030004001803700663274602838d104630743ee82e317ee3132000c003006e056408a8c87193a0e3404e881d08a6118c41381bb0002028c651828d186100de01b8ca3036e0e1408a80330a16141c282803b019603242aa8077083600740d98bbd14fe10e48ac86ad02f106de01b8159022a32441d88be90f66207441381b718ee028c1468c2c836f223408a4037876206dc1668c6108a605642b0803707d60dcc4068f1b07aa14b420884ec806f114c0ac803306d600dc1bc880d1e361ecc5f4846f17e10dae019847d08ee322a166c1b718c22fb400085610f663c6c40688b307d6056464381bb822a325c0908c7c800706dc63040018a1614242b083e1078a000c78e838f101a00020dbc0330aea056408a8cb508e6321a0acc1150066108c0ac91a7192e3c2c60283ad08b2) (q (ReplayFast.packedGroup 6 0x1d94270869b0f1a198c333916f230a4bbc027857b077610d44238843000e204c29a80bd06f20efc1fa43bba0da0f241dd8bc6862f0c5c6e3449ba23a451224cc66104863e02133d22d179e099a11fc1f1018608fa1bec5a5048e027203dc37d12d63e541be807a892f07fc0a28c3c892b11b41c444859a364baa01dc03b0e610df624284e11e42139c56a837d1571121626a84e709022b4c9a78ab6890321f43dd447b91821fbc15244778eca19548a04471925a07445ec446d8d4e1a2418a917a86030c4c4b341c590ae1eb424881d1038a03ea0d4c2cf08fe4f141808041035251e44b3425399da097c1298cd288cb51ac486445fa79e108222bd14f1fd6146a01ec01d007911560fc8a1082ff1db40bf44498012115a223c32305d90f1e3b39460831b1bf40c6403980720f1a20bc1ef082d10be2fa85248637068c18d44298a8622f2076d1eb01d90f9e29f84bc84af135412b43d5803a1aaa1e2c56d1199039e03b80e68773448c97543a18ede17e4394438b88be0e2a1c8c0c313710e261a38add1f2a2af21a3c39115ca0e84555838915c21b9c1a681f3068d0e261d08aab033a0e44572834d0eca10741c489e4874319d455e43919e2a2af20adc15b1f3d0e2682e8aca86fb1bcc2798cd6868f2b2c26f93aa85731d94902417189ba370c0b8851885670bb40e18dae855f2994092834714f20abc53d88f713820acc87282b885670d1c53c82b314fa297c94d860906d7411c2c843479f2a2992197c42907110c1e22f84908607024417dd3bf26c232cc357890a857300b452642b39e2a2992157ca65061e5234532429d82522d3c5328b4312862bca122c3ab075a0a3c09482451e164ff413a8ce1159509161d68244851f0eb41d586dd1e1609160ca812904ea338412242878592508a133cbe3237d091646e8a3a847f17ac298423786b60e8210ec2b3041700ec99f420988aa399a0e3c0912831040e0818216801f107400741c3808206ae08b829882ff19fc0bf41a5882a523c1d941978b4e33720c6c287068d042e328844880f31d744b28079021505863a1843c82bf4b8c2f5853282b701fc04481a8828f18ac44d8dc6823f12147c282ea822b17ac7fd86b90e3100b600c93368047008c678835b078a008c6788f45005a00ec749402d86e2008c67885e3261e0f841d08e8a804700b408a80670492045c011402d805a0eac74840239d0a3a4ca61920b08a60f841f58023023e3a2a08ac115022f2774007401193ba004208ac02d1d220eac9878e3300ce0e42016c597005a04549d18e32822b165c08a802d1d26019c719825f07ce10cc2d0811707ce38cc0168e93028e38442cb80671d0a0ecc0c683e107d63e6c7458e8f015646bca4584b108f500d601a83b2805b165c01641478afa38cc0a38e930aae44dc44387dd1d3e373a0a3cdcf1c6601342ae828b0f61047e747812111f251ba08bce9119e2373c8dc87d51e1e0e9474493a11c6500b608a803a804704541ad8cf1083a03bc007841507563a4c742802d0046351c98787ed102e1e8c8e3922b1ece389a011c11507563a1420e800f1d2615841ad8cf1074e3a2402783d5082a03bc719812907d60f847478e8b01663d947968f7d20ce170c71384b10046082c7468e11296209141dc8581247247cc3f0842710f10456468811506b63a44678821d00ee1074077800f083610540808e931c66189c12f8129148a2b6c56881ef09c214647478869106a045c1d2902b1d123bfc6bb411799e23a44719825f0c4e0ecc742838507c242547458a9b1e4646bc15a411586b63a44678841d1a8e0454742800f1d2623d471941159a8e3a441ad8cf1004e1074077800f074a3a4c744923b1c65008e17d802305ea0b92081c00320e5008e17a805f02b6045c08181150d3e07940ec80230082042c01d94948047045c02f82f502060874839820f00450456839820f0ade0114011c02305020cba081c3ab020608e408b815b00be0bd4107804100464d6c22994c28207099c17a81e503b2042c11c803b0e7501ce16482b480b33054408829280af38fc71d83e11c8d015665481d91fb6007427a877110fa1a3c7388fe1133e0df2024c4ef085d00c61b586c6802f00ac039400f802e21f401d80ef06b6003c8f680310022235c024857307560e949f3852906060e0c0048237198612a4925405382524d72024c03b002200c4007946700b201dc14780c9019601240d2802300a647ac31140538d1241f2024c03b00b20a3c08080cb019215548ec8107016e004446b80490062003ca3381c7002e21f42f186a7186e251c60f8307032e115c8338bef189e403c0cc932b11721d7c36792a305da04ac286805713423902008c00f006200eca33805906b6005c00888d928e609ac14780c90196251c2f78101020e01dc24082e505ce00dc2fb943517dd0046018803b06b609d4024800f00b221f4670828f016e0044176812b02063a0455f81c315b9004601d8059051e0404007835b10fa00c413a804919c22abc8f681c7002e4f048b8801108a617bc9758abf09d611948cb8e8319f23c2c79c40498062459c01d4031861e003c14e803120f2051ca33801710fa0c543c08c350ba20e941d5803b00b20d6c077887d05ee4e1c029837f1fbe152a007c5fb00aa00c40248383001e40541d283ab002e04543fd88b719a2) (ReplayFast.packedGroup 6 0xafc5ec41e59af63474048412183e616da056cae7015a2cd2079c2d50dea3f242d5403980723d5a059c45d053100ce0ab83b1005601dc444402b822e0a641d583b1074e055c011856d00561b242d485bf022e00cc12480b301e633fc68890e929460fac1f084531a1a341c04f8121055503ce08b80b30492008c07981e529460db403d87db0f3e205410a83e70916083c6c48ecb04aa0484766420f86da1f6c3cf856921d2008c0278c211b16007409083da83cb3afc7598c5d1b0103ce344809e8167092472c8e6b19ce538c02785630c66114c04f88dc806736f401581170756377c6fc812907d60f846fa8deb1e4602ac25b8ba480570eac1d883a702ae079408b802b049236f46668de91bbe37e4027856102520fac1f082171bea37ac07784150202041c055812123e602cc76281c3179100ae0ab8023022e0eac1d883a7049200ac72c8e6b19ce538c027856308a6474c04f8d728057055c1d88249004607941d583a701e643a4a518453013e00ac1078d1100660aac1f081211a0d083e33d8157241e1f6c3cf82490046083c10a43e79d9e30846ca42159da630846cc420f8ada483c3ed879f02ae09242c4802307c2083c6c58c211d95083e7ec82908057055c015802281e70f9c67f402b822e055c1d88249075615b4079802b19fe3444874890908a632e48d4809f055500ae0798117076207941d583a70532055c124802b042a1f6c40a81170b12083c2b683e721d215a422986932352027c3268ee709160f6c0278d8904aa3b321edc4530c66474c2e38d8b0a423c8c05583da87cf00ac75f8eb30ac6013c21a878b01de3a6420588f91d763cbc75a40f3822e055c1d8824907560e9c2b68ccd1bd2377c0278df90ac203cc8f989d908a634bc8d4809f1d8903ce07780f31a5e04a410bcddf0ac20fac1f08df51bd604842058ec51be64d8c6e8840c83cb055c1d883ab042e055c2b6826b0a7e51ac50b83e728f6045c16781e50522118414c440b88fa102a21ad1d31b01103e2f584df20a10fce075840e86eb261c8f241578626055a134c76924861afa0abc3750832045c134856d0da63bf41d5815728d60dd41d8841123a20fcca2f8f6507f9055e1d5826906ea1b4c08b823907e6538ca2f83fd08a610440ab426986ea106c1ba82690ada1b4c20c8efd23a23e5400e82df062211940c0931b21e622ea1bac311039e0084369856d0cc2165c1858efd23a20e2436188b110e21b8c18793790a3e2ae20f4d3cd1f7e07a49ea41438c0a050a17ac0d504e318147b7906e8333035447f4157822e3df47b287bb240d050e3b3862e824311bc0904103841e162402d894f1fba040c02d83751fc9040e1329073022e040c20e82708207099408b820f0b12016c4a78f131fc9017e20e91b10205016e2b5873105320a4429c805b239252a4121931d00be0bd417782eb038617dc841843512e62fbc27991ea80bf050c66a81c312cd016e2c4853b093e1d7c2b582430a72387c0ab882b0ade083c97b8299052202dc0da907300be016c8d88415020e419c7b28c2303321224668812b00a613241fe449f8dea267222bc01d0b5e2e921efc1ff0e450e46077839114820f7c51e432791c23dca099c32702662f4a193cb67061e127a0f7c4e1035d04ce5b38133144e3e545e590b10cea2d02099c133061612ca099c41b07762f2c2708077150a07bc0d1802302662f1420a8bb50c16036c28c8869106a12e4201413396ce04cc1938bd0826701dc54283bb179613845b381ef001e265c4cc87690266115c5e986610ee6497a25cc385189d12ce8b38b66893f509c5b3433d8e6a1cfc317420d841a0cf20f0c9e109c6279a091c1e103ae1d7409182ea8777127c18883ba893f0eec11c8129168a509c3f582670a02091474e449d8cc2316222cc6b1093d0eee1dd845926822d1222ccb45077611643a68b9888b30eec1008a15172612cc0948765093a1162259c3bb158212cc1578071142a08045a244b387760ccc5a244af82521c1224ec413179a2e221ddcac10776107450a849d00e20abca6d8b44893b2e5c094841917261da42098b89083a2f3450a43bb968a12741dd841b082221fa24ec49d202e2d121ddcb4515822e549cb83bb202e1276560849d172a4e5c25783bb00ee11645a243bb97262e5c09482af071a07dc40583bb142912be3bf8b44893b1df45a2445992021164208877f202e21fa22ccb97142a2b045ca8b93071a0c9415741d383a62082105c35b04150d061ad933e84630354302845883a715641a04181846206044f18abb1f2a074c56d423195763c5457141d3a16219d455441878c2e1b6c30d81d28303049455d4059923e01fc0c3818100b24182004c009002608c44c4443581ce0a620e7c435083a27744ef85b908320eac1898053083a0c3c0e783b1082618dc31f89dd061600742de859705220a341638ee11e5a0c640cb84b90a321774436871511561a5417b83e323a20e2221ac3ab00a6104c4ee8ea307f90b1e31f863b0c26107400e829929520a44141819721063b82146c5f91efe165c00e8117051a1b4c3b7871d17f2131420e801d0b7a045c330837707621064462869505ee474481691d107123fb41638ab8877f067437380008777181c0d143799e02371a099c1ef226221b43db907110d620bc43488591156214c81b812d0266))))) (q (q (q (ReplayFast.packedGroup 6 0x36c898886f112a21a442c8835017a0804052876b009e005c1ad841515622abc30283c90bd618a455b86090b2e2a8462280ab076502f606d804f014a0d1c05e812500ee031451c926110d22164271841b26f210545588aaf0c0a0f2408a8485156d03161a3807714724984435889f10d2216427180c50e7a1a6c55a80c7155e2acc2f58164818f10545588aaf22060f2455b40c580ee28e44898917083610743c09379002e03bc89f8ab301ae003c55a8aaf0d62059c89c909106f902f60928abe814b036c20e804f0302455c03b841b26f22e1400e84870b6e2cd418881a90da1013e06d841d021e04940278b85014a2cd41678344814b18241b59038809f013c06d841d024a397c03b841b26f21054052932920524ecc4378605112a2d7c5a185eb0c5502961ad804f001e165c9088415017a049400e80db2652028c063826119d20c2c23a40a3a7262e1a027c35b009e165c313800f0819013e0878125018a01dc53980bd170e036c20e8e5f08364de400e801706b62d44994902910d61f0420a8b5f0a7a057c05b80cb0192013c051827f05063cb459c8005033a34ec02381bd27e204ac0dc8182814702948f3404f821e049405e80c5170e2d4420a807708364de406d932916be14f40af80c90196041c05b800f14e60074070829b002e096c12880a303461a24895818920ca013c76387570c2e4db42d98d3b030e37720c4c689003a0a0c7968ddd000a0f342d98d3b0d9a061e497842882bf003c00b815f04a20a4c7968d2a82bf003c00b835b253208d2062c0770836043c092937901b604a499485eb082a3fec29e873f0bfe40ec8408b2e817b036c20e810f024a397c11c80770d66167c05e80c5061a44c4437889505b217ac304862914ba17fc84040c5817a167c03b841b024a4de406d80c502be4984483853310161c2c165415f80ee106c9bc841522924ecc3028a66818b036c2cf815f017b167c08781250536036c20d807729d629cc4b8897524c2241c299886d10d2157c3db88ab10020f8c39e86970d322d442f28877100e227433789290146423c1a780c5017a06c43f8820c821f036c0c38189021e04943b5841b00ee4de4994902910da21bc4558895034e087c15e8b010b3e057e0af8128843f069c20d821f1602181c4d78b4e843f167c1f187430271069e5c383c71605043e06d830b22ce4ca403b80db030e0624185916708364de43b5801706b640a44378895043e0c345808b87057a043c0d386e0843f292c1e38a70834f181c4d783350ed640a49d9886904963dec42c816b20920a8c0e682771186491c8358b48821f44c4435889f0f82138c1a686090b221b9c0ce88050afe3e9c2f380b712560b5c087418980ee106c100937901b6061c3b58239082a087c814886f112a069c15e843f0252062457a85eb0b2e41020d3c0db030e105403b841b04024de40d38b0315ea526c57941a781b6061c10f876b00ee106c1009379205221bc44a81a71eb9087e100932901b5069e2cb8188830f061c1ad8248831308e400b835b0a81061e18a8415083a04945c280db024a01dc20e8b5b15fe138c08b8121166a346c1488b7704ee34f414e40db824a1054007818708362d645c08011031210741298e5115fa036c10f83150836069c71c421f830e106c5c0876300222ae41ad830b0d4208f42cb821f1eba1fcc0b5425388362d645c080111572061c1ad82671696094c27586050ec618a497d889116ea227c62287171665099e0c3841b271d069e2f58b4a818f165c20d801706b61a8c1d9900f201a163ca4780c7062a42441338e348313061c00881890ec6106c55c8b7f0b3e10545ac8b4b0c0a4bec2f584eb16ea10f4448889f0e2e346c599418988362e02008c35b11ae0c4413a818905a200442fb803305d100461ad82750472005c0088293082a0e9c7c5838e83130c441ed835b045609aa0c3c41b083a2df20b2c669031102ae1c294e0809f061c832401787560d6c25a835b0756003c1d280ab002e059420e804f1bee1f2418881810c4e36f2027c00f01560eac1ad83a502ca114407781a71a1e3b4402787b11cd1069e00780ab07560d6c00b841d034e344c35c802306221a2c0c041a786b60eac00783a50156005c0b2841d01de49cc76a86b900460c440c086271cb105960778e3c802f0e9400783ab06b603bc71e80ab0756003c1d2816500460c441ad841d01de114425a81810d16069c7348e59002e36f20d3d2530c4e0f743d8416586b60c2c350836c815715d40558cb5035502ae077835b0756003c1d28e3d06fe11e423983e5015639a46738e590aae013c67384b5273a36f2055c0ef06b60eac00783a51e1610d471e812907e205946878d611da202ac02784b52706112a0b2c0ef06b60eac00783a51c7a3c2c31381651a0a330425a8983199905961ad8f0b01de0eac00783a51c7a107409484350836189c0b2855707e2105412f84611aaa02ac00e8c49034e26c46f4446181de49cc9cf923a87cb03bc1ad83ab001e0e947858479086a4484094800507ca362c6838eff1d9510d66868d951dda3bbc7678eff1ccd099e2c28266881b094c68c440b967e4ed460343e7905252621f0c0051de50f6e00e895f0da10db636e827507110aae78586dc80e71b2433b82ad0b0601ca12ac1c3181d085e08b8930842b16f401a420f81a6) (ReplayFast.packedGroup 6 0x18c480834e80c70c5406e86a704c619dc34382c90012006c0418073180e2404031836d2902008485784291ebd020e0398fa880c7018c825911f04c60a0c119838e80c701cc68f819301ba01cc7d492690666098c33082b720fe0ad413b828302fe018c01f89510ebe1a2497a842908f22a842548082807f00fc1d940638752403403181950d4a006a131c0730db90846173825505d901ce03981c3022e121c0d5407380e6183c176407380e60bb42b686cf0cee0b2437d8431052101ce173856d00e60cda104c11505822dba0f6c11b0576292a0f4c3210e89077e03d8aae82b30d4c06981b28037070c4b9801b02b1042e1f583ba812f045c1a0810b0822042c0ef868f068e1dc460d82df02ae0ecc09d80970b161c7429381d90a89042e189867b0d1a042c06380ef07520c7480c84508217077c3478c1b0cf61a340ab80c701de25fc1d9831d072e0b1c11a81e902520eec0f6810b041107b60ab83d706220bdc187915283d3045c2f086830cc2031c185830f01d20a0c0f483fc83bf045c14881df0cf61a34054821103da1ac41eb41ed815211440ef868f1836055c063811703da1d2485c90d701521a3433d8211105210f20f6c11721ae0b7c33d868d05c61a3c0ab87e30e5e1dc407781ed04c620a4a1d426381de122c1ca81c70e66074c1318345026a09020f6c6c704de22b488f834f03a602440f641df8d1e0b7c33d868d02ae031c7dd86f517d63f0c0c681df08ea0ddca728619105a03ba245cf8101dd10f621e871487cf0f9c5be44899ade43a4726444f822e104c20c83b3090a029c1b0844f01dd06660ab84b481af482401a8180803b007406b4061803a0182007c00f033102ce00780b2890f003c9c040ad801e02b20f4c00f03d11216007874080b3007402c415b803a056a0f0c00f03c11156007845488fb003c4ef4377803a0dda01dc00f0075011e00e8046835300740d4445f801e117a0cbc01d032d0056007801488bb003c22e42fd801e0bf218cc00f0631041600e810481d3003c0744087801e021a153c00f054d10ce0078432836b00740da410d801e043223cc00f0da90f1600e83c488eb0074250436f801e0dba239c00f193d03b600780ec82ff00740bf446f803a50ba232c01d11c51186007865e80bb003c02e4451801e3ca2225c00f17c902d600780b4887f003c8e5443d803a3f3a21ac00f259110a600793f48843003c949441d801e36d220dc01d098510260078408882b003c9ec43ed803a4bc21f3c00f287d0f960078a3287c7003c51843dd801e489a1edc01d0a210f3600e8ed6875f003c289438f803a37b20bac01d02e90dfe007908286fb003c4754375801e53021b9c00f29690db600788da86d7003c8f14361801e47f21adc01d0ded0d3e00788e68483003c1204347801e46c21a2c00f23ed0cfe00e897a866b003c7df431d803a2112174c00f25890b5e0079202827b007409e42c7803a253a066c00f01990ace00789c28557003c4e542a3801e27a214ec00f11a90a4e00789d084f7003c4eb4267801e2752132c00f1401094e00789fc84a3003c4e9424b801e26f211ac01d0aa5087e00789fa841b003c4f64201801e27aa0dec00f13e906e600789ee8363003c50241a7801e273a0d2c00f140d068e0078a0e8313003c4f04187801e27ca0c1c00f1375059600789f882bf003c4e4414f801e27120a6c00f1399049600789e68247003c4fb411b801e26fa08ac00f1411044e0078a0c821f003c5084107801e280a081c00f1425040600789c681e7003c50540ef801e1082070c1570756005a055c0ab0775037e9eb8afe81b7353426040d78eea2652039c0730d4e1222065c36120661fda064c08d018f032425685bd039e0b1c06384fb06e60082063c4ad018e073c8d385bd00bd0326256801d130e3f72018c9dd267600c2063c9dd281a42cc4ee801d06e9007e4ee801e80a30d4c7bd884f209220640288d4122de1f940db81130f210316930886f1e02126a05eca8901f102c620e804113ba4e02046c9dd053101f606190ea80ef1b9c34e40538c061fc2022c01d00fa03cc7dd403f865a01140ca803f075e1b7429480fe808b011415583af1c0a52aa027c14d029e1e42015c31d04f5005e1058017005609446b7402b9e1233fa00bc3ed1bbd00462a6854e801f013c046800f002200742fa86d6802301dc20d812526f2013c007867b0d1e1a34008808d083a00ac18582910da20f9c05b80171ca2413c0b8843a802f003c0158291009e0b7c346808d0cf60f9ca1d801707fa014a055c135055d00ae00780770056105402780ab05ca33cc03b87ab002e378c00e8011083a060455782d1252e02c49298dbc81630d6c4d8868a8157013c007868f00ee029604f8298801f1b440078117003a0d6c03b8101020e032c0648789128e048c4af80a5249233543da80de814b032c008804f011a0074064878902464ea44a381170e62090c00b835b00ee13cc5f792bf255235b408181a4801f0b9c176811b009e007403b86d10566257c00782910e6213cc19f816320cd01e62fd9284809f0d6c0279385009e1b4406480cb001e0a44083810127c6029432c8078814b106c20e804f22ae235c3c084150da20324065835b001e0a44083810127c634b45e480b105e601e69f18265003a0b941158078809f02f4100804f157e)) (q (ReplayFast.packedGroup 6 0x2bcc7358e690aae08841128e0a807f0aa400d401d820e2d2c969801c803703bc09680b9169e0cb40268af300361ccc1da80b9169e18745a58107169a1dac0fc851f10de225443587c1025a082c4a4894d02520a3c0ca803f0256165c2d985a924ae18ac19e86010c0628fc5a483cf079a08d45a885470c8615fc2f38085165a032c3f8827f1c51006e09680b9169e0134579861d04160e6419086a70036065205ccb4b020e2d343b581f90a3e21bc44a8f0110da214c09681691292253409480e5070a0e545a3869b04ca4fa487a81d102a6055407e802701721e6c3c8817b0b3e04e49c686010c06157c32287ce81cb1acc5a68107169604a407283bb027a2abc2cf938d05424e4209ec12d04160134579893f065218740ca81bf061103960268af30c3a04b41058163027a039413c4163825a082c5a68107169607e40948aaf0b3e4c240f1413d95e624fc09e8cbc825b066c017c163055e041c5a581f9025200bc5a18f731e0221bc930801d969e041c5a581f9022e4a847b18519169a2d44262801d074205d437984ce805f2d2c0838aaf055e104c5a6838d169e058c0fc81171292253409492a101da21b443781d101a2033c3db8f0102fa05dc07c830b051e00840178d1119fe1fdc406812d0f05066e077804d040a2bca026cb4d020e2d2c4a4894d02520134157860701a60d4c0fc92a101da4fdca3e812110d201b47bd8f911182172404d819b009f06dc79d804f0fc9066e069819a809b2d34303810701a62d2c3b581f9129225340948169254203b49fb947d024221a485685571ef620047c888c10afa01340d0419b833a066c23d41a18b92026c01380750f361e643ce87e910ee17c40d0827c815f02bc0c242a78ed2041c0948bcd00ce4c1c0b142a1820e4b4c4378895155e1c0c4a4894d02522d342cf813902f6143c9c6428d862610445a18419169a105c083818f00ce0ec40499481155e07745a74289835a041c622834b21562bca0a1cb5108322d34229812909fe3f54208874b1686050c448889f00ee4584596417582ea1a02142d25b0921078e92b92a10e86078a137c0d50585099634d90f503a2048200ec6730cfe0b3422b801c843308641494263a75a06f200ec9dd003901f60f8807c80ef0d3403b4255863e1c020d4c3110351084e30e83f280b715b402d401380261122101c06306e907b64ee933a83c31c6c36c417183e605c20edc34d0b9907660f8839a832f045c92f417f842611ba0bdc2c128c9058e1588106821b018c086415b8bd629ba090c35d1ab50476233824e81db19b499b40b5889a26cc17540859e1a07340d74083a7fa33841c44031a952095200fc0830062045c05a9187267618847bc8291295253b4042831301da007c55f8a39023a29d49c48aa10c820a1418c411d810600c40408c25040503b60188c250102020c2a040c1a62a43f411a4083810602d61a7830f006102160318085021d020e0e780308103045c05940318062020415d82bf0302277404191872676523420c8319095a2afc9af90b11541020e018808105760afc0c089dd01060d9c20981971d924c549ee867d03ae056c0e180ec810700c404082bb057e06044ee829104ee52340648abf154225bc0944081810602d47ca948d06ae509c040843f03c21d2c3a4935f02420dba05ac267010704741b980830192040a041c11d0062018c087876102c60c64898886910da22ac1b989dd016a165c011825b28c60ebc34d918b01061984129836509f603020b1c11d08320dca08ec031057a018ca46918307ba0aac1868022816b018c05a838907c6523408740b5816a1c0c08e801f04ce3e541ab918306aa10fc3a587490896076448a886910024d7c182836f086a0b148bc411d816a00c415e811d291a460c0108cfb069a19d4132411d86e6277436394a91902529c0ed9074816b020405a8373095a040a05ad48d284e0f92040c125284e099a018c031023a0204a46820081030c4c018811d13ba020405a86c71f36008467d8299081a058c0638711043d058e4ee829925fa031c2274081839e0472018c11d016a00c43638081039e5232040c0b500621a8c363817f03f20474031808502c60c2c1468157054e18d41d580810635058e05a80310d8e0ec405a823d006305fc08e80b500c63e6c018907302c653b40bd859703f2096c22c932e82f700c427d8cf7023a53b40bd80c9054e0b4c1a68ae7059e06340cb417b82fe018c08e803129da02143b480b506160a340ab82ef054e0bac189812b03da01c40bd4031823a277405a933b04c61df4862948d0d0a00c40eb82ef0c1a004c1a3937684c704744ee91871f3605fc0fc80b500c6098c12d825f00e24cbc86f8a4a84c704742098af501aa04a40bf8063010a1da44744193868e0a620bfc17f083204720bfc11d29da0c6208ec0b5069e3e540bf811d037905fe05a834f04c605fc0108193016a0b0452b807119ee0d3c33a834d15dd064e05a834f0326098e78a83e4832705fc0c1806307ba02d418681230b3e0d3c48a84e310d20a24400873d0d36061c18786751eb20a8c162819d069a0ce20bfc325069d02d60bf8a9900c60e2454994ed064a112c930886910020c3c78a867506ae0d5405a836f0e960764373819d069a442c19c417f9f2a10641a740838dce0d4c400817900e70a8419d406381ba) (q (ReplayFast.packedGroup 6 0x6fe00185c0836f000c17e4109800604220d1c0030fb10436001810c8337000c23c418b80060f9a0c2c00308c10176001805c82fb000ca224177800610ea0bac0031bf9059e001820282c7000c1b6415b8006397a0aac0030481054e00183448287000c945413d80060cd2097c0031fcd04b60018fe48247000c3c0411f80060aaa085c00314c5041e0018afe81fb000c52b40ef80062d6a073c0031515039600181a281bb000c5c140db80062df206bc003166903360018b768197000c59340c98006048a063c00315dd02ee0018b208173000c53740b180062dba057c0031615029e0018a8e8143000c5c2409f80062ca2047c003011e03bc202809f0e4e02cc14883410bbe0f141d9408f8e4e13c4047409f8006101c9da84f101dd02362ba902a804b0094041c1171cd500960128083013e02341f48e5b1cda02841d28e571cc6396432280af014e36f2057c3ad19cd029e103857b0aae46e412c91cd0fa5023622e8d3e804b117469f8083150600944d283ab013e155c1f483a51b7a12d4673808d1cb639641038e230bca02841b1857b24e61f4c43b8e63017610b204fc3ab1cd1020e22e8d3f07e2399a021c0e7013d010608b867901060104021807f00061a3c22f811e8107045c243407f822e220203bc00302b629ca032c003055e2a342f58a8a80c303bc001c00303550056044807f07da061400a80af00c1017e2708316806b034407e40038006019410e40038006073c03b400381ba000c98380650106017c01a808380ca010c041801f0c2630ec06640838756338400183ab03da12140538361048a0dc403289dd0c420e2421993fd01b63c2c46e84130721000e03280030162010c7ce80ff010502c606380b108321402058c0b1013e000c063806513ba02e4064948d26d2188c27383b91c850326032948d05b102e67188e391aee38d4231810a816302c40ca400380ca007c0018065003e184c61d8023019a106406386a10952010c4ee850101ad01de03b8034812301042434065841601dc032408d99ce36f412c8e5880ef11740464065842a023202acd210c623662028c30f291a117a026c0e70316045c06c83ab074a013468390f9197101361f080e702d201446aa804d1ac501461f080511da626046fc405187d23b2c026c98124d900fe312827328a607aa013c01b004e0abc0288b4f007e2d1c02a83bb00022abc20c8b4d0b3e01340a18b510d364e4449386bd1152227c03b8b2d0dfe229c7bd828880ab0004557801b08322d340288b4f0b3e00fc5a3869b009a249c5a8810702520154277841116860354302827120a60ed4447906903aa2cb202ac01b082201345a88b490dca006c30a8001155e10645a68051169e167c4938417007e2d1c4a4810702522d0c06a81dd0c0a09c409c806f07820f0c44c8891101220ec44f88e508062a0419740518036009c80382ae809b009c157828d0035009e0838001155e01c40b484ae8003006c208804d169e000442a88951e02009c5a68767082e041c0948b4301aa18b407d85e3151100060268b4f004e2d343b3803f168e01540a881690036014420b869b129a041c094910f22de108c03281c91692067c1f7837b077613d42088b43022e03543028387012202e441e84a7000102e664a84a518f5024630280d50ece0ed48868f7d05ea20f4617859b06a632843f88bfa80cb006c02881d700ca32a41dd406583ae00fc5a38055009a2d3c00d80510d360fbc64c8b4880ab0abc00d828d00a3009c5a8804d169e00fc5a3801b00a20eec9c884e923460abc09a8851084a2d2468d8b2d00aa22fc03b4051969a045c5a8804d169e04a499682af0746014457992f701223902028c03f168e054420b87610d36041c1a980d30c0e0efc59680510002067c68d8b4880a3006c37287090e0e2d242778ea8809b095400d403f8036041c0948411189e2d0c1c2803f169e0134157841923462d3455785170d6d013602683bb007e2d3c00d8f3f0846313c1c284111686045c0b38107026a014405c80650f861efc3db884b106a243c23486b7155e0dc45a6812f0b7a4a1423240658172014402683bb026a00fc5a7801b08222d0c62781670d62041c02a80651c261bd45578f9b281624e45a640b98036014402683bb022e13443dd8b4880cb01341dd81350d82015620b8b2d01223ff2028c03f169e01341dd81351e7e108c20b810716a24e44274846b109a1f1c3de857f121e2cb43608aae809b006c79f8423189e0e142088b43020e012402a8b4916a2239442f88390d6e10645a6403f803600fc23683ba807f006c80382af082e059c358813529d24ce418a8b2d058a1f7c98c8b50805f2d34013c4190035007608b8a888037009c017801b168e0c4c2ed92cd038d006e01f8b4f009a007443688ab169604a400d84131686041c3b48bcd0776009c55781f90d3603245a89391227e098435e404d804e00bc1898027169600fc5a7801b08260a9c5a1403f804e00bc0f4801a804f041c00d8413168604a45a581f9003a21bc7808f7300ce21a441a85bd004e2d3c0328af3212a0e141d9832b0489009e083801b08262d0c0948b4b03f200744378f011ee600fc157806922e6009c43488351ef608e406a8949129a0134861909501360142026c1070036104c5a18129169607e400e886f1e023dcc2de8621022e) (ReplayFast.packedGroup 6 0x1d4a078c063010503ae016807780c60772036c0630016045c03b8e6a805b002c08b806d09de006c08b800f005a03940be80b9014201c42758023184a3432016c00f005a17ac2758eee80db006c007806d005a17ac735810d02ee1d9c07482c10006058c204940680db03a4099817d017202842ad80b080d304cc0d2940b16a500b6539810311962dca007c00f1572002c55f818104ce2abc11f84bb1542311455b86e504de01b2014c6e504dd003e0ef80270a2a01840168aa1033a0604133902710d61f042e7812b086e2a4c210800f156e01a4975882f00520ed41e783d107ea0dc495280eb080a03c4627803305d62a1c66d8ab281e301e411a82330bad00a630e80eb0a2a10bc3998213030a0e5c03c8377282e08d2007c02d1542067403492eb0302099c813886b0f8221a442c88350a2a045c83d83b5001e007c1488aaf0e9e173c558812b01d61874109911f030a01e49528828801f009c489818104ce245c0258a93005a2a84813886910b241ec1da9265033a21bc780886b0f8221b4429800f0ece01f42c680550b9e0ef4558802901a20444399879b070a0e548c7402d822e00b41484069822e0a44034802d9226099c0c0827f005901a6550818100d2099a007c18101e22afc133800f154208fc55740f18fce0e22034c76b033a4174013400f8712003c3f38abe801f0604133800f0976009a007cc4502022afc0348ab7001e03c2080c11708820e22078c0270e06060455c8ab3156e131c08b85eb09ee3bba034cab700d228e40078ab3026a099c557825700db1044558400f955e125455c826700d228e40fa818100f6147443587c10ed6059c0cf858d00aa173c0b981d1001e008a016c02d152501a608e8388801f003c18a8388801f099c00e933710de3c043ac8a9310ea0c2c3b5917d02d201a40368913122e07dc28a811701e2048400781e3019e2ac49e78ab50d36079c87a8111043503c613380f125ee2a841a8819d036503fe2f5802681672c04525838d06222a4a055c933266d029608d80ab034e02940af8101008206aa055c11f055e02940af8117029e02cc38185eb023613f43048cab0496439405580fe82030acc08086750495040678a81a70166040437281f3069a136c0a6414f8166040426684d702be002c0d340ff81660404372811f0ed624148778869084605e407f814d9202053207fc69b1e7e053a059c0b3014a057a059c0b3034e047c0f980ff029344c4435889f0f8221a440084e30dce0d34657857f0b463e9a07fcd1b049502ce08b811b0ee60d5c0d58097136902ae3038182814b3e5408d408783022a448738aa280ff06048728755154501ae03e889b20a5014e373805303821c5c81c8f3d0d321a5c3f8405390021dac0e086e7195e1c5c0ea834d20722a047d3864700a500d6035803480b3171437286e91115015606181ee80870cc4031402b83e20efa005c02b001601fc02181aa805700ac0058059031d00ae005811700fe0292005c0550056002c05580550a460bac0d582f1010d02ae7ca80ab00fe02cc95b8176816701fc00584f10156045c1218771077606ac12383fc8157002c278807f0155015602a82ec815724641af405580161c9c059800b0e4e052407f805500fe002c393808f01561c7406c83470066056207fc00b09e201fca274055801635ec047872701fe05ac8d3805482d7002c6bd80ff00fe00cc38e808f0e4e13c468e834705ae361479f815986821dc4241813a82930d040ca40ff8fd60c0a005c1170e62052408b90d30ee21cbc398815900fe3f54005935b06fe0782005c7711faa1fac08b90d30e5e1eec398815900fe05fc14a910d2172002c07f88c902d505fe3b881170e5e1bc48698159262105ae05581e482b3045c0ac87710e621cbc378868d06ee05ac119817e82d71cc434687710e5e435ca0681590dde20a48834159822e1cc40a4c097053104de01984b4824f2f1c249402b812e06aa00dc02b170e043c06e801b1602439c013401b80562e1c08780dd017e006c11f8c45166d00ae06e80bf16fe006c22a812716d2136428e886b0f82043c06184371602311459b819d27e229c409b802b02cd04de05f8b7f09b2043c06180dd08aa147443587c1033a4fc43b58f0d026e04c443788951e0220bc4368853094625b44b480fb0f2601f40e880cf01a2019c5ae8787103605242f485e506d20fd41b88dd102b218bc2cb9229091e363c5b8415990da214c3a18491279e2dc20a4c51d10d620bc93c860106d20fda093c1170cf102fe05f8b3701ba043c5a7823f09022e1a05fc1ad0dfe02fc89e813c817f037405f8b87169e06b437f810f188a2c0430380d31aba223c7bd82a504ee0d2a05fc1ad0dfe07243b884f124f6434c7dd8fb30bea17ec32e81271e5a1cb418e83db0d1e47d204dd4a903d64bfa027c2d70291012e3b5890510de2254780886910023dec43a819f099a07e41a98607086e034c0ac816b1f221d6410790ad225e4964025857d013602fc2ab804f0341074e01281d283d71d2c19f411d8fce04720f4c07b1599047655f900706fa06043b180630d6607a4271913104ce21ac437882f1e02225401384210bd645046e3808507f218ac0088f25023907a68038ab883bb045c3aa40038006082206fc00301bd02b600180ac8267000c0994181800606020e7c00308b5)))) (q (q (ReplayFast.packedGroup 6 0x216441a876b0e9e18b402c8342805b043c9e78c4f19922d72012c10f00362de4263902710de225443488590a060cf45ae801b16f24f3c1a18b70800f00a400a800f0b3e00940d284dd14ee009c436886f115622540168007020500b633485eb02c2255a003c025001e00a400a81a5000e137453b886f112a0f1c10081170626429c148801305020a0c1ea907712ce00f4414838100f1009601384e10186003c014859f058207e40f18029001e001c160830b0f26019c3b5938b0109001e014876b002a000c007937914e20294478816311e629a499b859f10de495c9c68f01112a180430186650cd219ac01a94650fa2222c26c80550b1a030c067806f010a04c400340158052000c0078015004a167c0168049009602940b18a670a061384013404b801e000c0148015004a00b4024859f26f20c341c69349022a313c1d4804c8093044c536940b16b100b601280150052000c007802d022629b446593cf16d900b60128003002a4de4014800f005a167c186838d26924f3c08a402d804e0094014800f0b3e005405284e105f2009c9e78015005217942f488f302c623c40528003004a050c007859f26f229ac99b880b271a1a6c436886f0c06214c78084e100aa1634061803503a2033c03782850109009600180150052003c0b3810f14e201c40138b7f0b1a043a00ac0290006003c0b4801516fe006c087845516f200945c384cb22ea21ac3e0882f004e028c17c859d09961b940cf90ef0186173c6e883f8804b005400d8b790052000c5bf876b021e25b44b48167022e01049d38905009621a44358b0110021f04013801b16f2067c087858d0b9e019c0958fa50ffa2cdc34782eb0dda0a5c162827709a500560018117001e00540138025031601042e5824d008213cca364025804e00b40128015005a0eb402083a50756000c0308027022e007c13c84e109e607ea016c027002a00a4007859f022e00b4024801f223e010401e927c809300540138117009213cc020824c809300540208027022e0e7c2e5403f8186080201ec05b025900b60018060802b082c0018015170200a407f8003001e062c04140158006050c014800f06fa00541b580270206167c27080c3010a04ac0ca830b03c50056001837d0052003c08b913110d221ac43787c1113e22541e380270bd605eca3281b7002900a6014802d0626000c06d80e5028a188c06b90b11f320282017c1f900bd00b600180dd0286036c072800f02ea02e403891452326052c01080b10d62267c25a4029801e000c06d80dd028604cc01e802d005200bc18580b10d36137407292d310de3c040fc8117007e007c12e829100263fb41408661042100fe01f80e4805f00a418580b10d3604cc26e80e525a621ac3e0886d10a607e412d82611fda19a405082fb005d00a60998029007900be06b819d005e01542e781d1060d00fe6e38026807b03940ba90d9017100b6007800301b603740a184dd01ca4b4c4348859106a20047ff815d00520c2c80892cd28c63d649e78c4f1e7e035c14d82c501de0e1421190b124ca03541ff840301420ed439f842f09a610e41e5805b25ea0152014c3130045005612980e50ed60a74081841d082a014a006c5eb028d000e013800d0006002c007861508220054016803d170e2de4087802916b900f62cf80eb0bd6519444c88910f8a1eb44048833113e00f4061806b03e2051c07d83f916ae01c40e686e511ca173c5408dd0807b06c41e480f2805b003c0b3819b0582167c0d892fb01e5005630a80e5014203bc06680dd018607c43b080d50792067c1db885d10be218c4558f01106220e43e3807d01ee0fdc200919104b6097c3a1870d0d7d0036208800d00063df4005811700c6074c23684fe801b1044001800d0eee018c08b840b0b95003603181170499000e001800b0822012400a802d001a1a9418a8d24801b000c00584110092005401686a50eee018c01f800d007a045c007820b0b6616a41ad871500d20eac735823d0212068c98580e080d316cc627948f08860a1a016c00f0036313c79f842300da00b41868068805b00b40524069812a01a409a8088812b0284081940b16bd02262728669109211ac2cf884d01ca1ebc3de8071018603d2036c00f033604340b18177075213a41868135239e212201fc03d002a00fc04a800f009b0e9c25a403f989e000a01ec003073a313a016c0b900d6299a00ac00303fe00541058f74802b000c1ef8117005a005401e84b1231a0e942d2403d82ba07fca79839d0612050408283d3007d00560ae8fff03fe0124208861f007a005404480e307b2457c29c8445070616eca79402d80060574105804c800700b40019007017d01360c8804d2025000e078806d0016045c2088767001e040400f82c106d6043400181b109d61a6c3028c450446094a080ce6b0bd603aa078c497005903ae081806b16bd01b6005811701ca028403684ef082203ac06b93ef12dd03ae8348f2d248d01b600580a109d6039406181f1005a045c0078133200e006c3b0866903b6035c0368c45003d01b60128d3f07fa39b411b8136805b003c016806300da039438980b880db00b403180e90016003c03680eb02062dcc03881511b8e1ea43d28f010f6e20d40788101034613bc088841116bd044608180d520be0ed48348b3906a206740e5410182a2) (ReplayFast.packedGroup 6 0x4ac08b80231ed237e41d690d0803700ec00d803b004a00bc581403b804a2bf201ac00d04aa0052017c117001a0054215802e80232b9c008803b15da00349448014802300440058aed005f00f4017401180221f9c578401195d2031c01a8aed054600340088043015900d69a08ae6805f00bc01a8025020e02cc011402f806a045c0068015061649140838b0114961d9c99b829905f621ac05b8ae70f82067402384c509ba00ba023d3f11e1a0c6c0958f98807b0094083803d022e52a4006801506520116176837f035500f600680150126003400a8035004a00ec65e800d002a0ca4170803d242e01140c6830904d608bc1bb403d8d1e0c6c26e812b15ce4cdc43587c1001a00540ce85cf000100ee012801b1605009608b800d004a005201ac01b043e003400a9245040100be469831a8037006c106801b019217ac30482a30cea006c1004029801a0c4400a4027801a4cb400a401b804e006c00680010029009e00d81f9004e00a40a48ae8805342c40634027801a0054191811725fe0d9c3a48ef903ae4c541a482d5042e06d413a401b8186164408b800d002a006c012c323035652a41bf8341088e00cc13a401b822e003400a8ae703520a62008c765005e450479280d1019e030c8a184e3010a07e415c886b105e21b442985eb081e107c00883f907ee1cfc30089db08ce203440b824f1e363c7441f87a10cc6225c1c98075230a36c4877400d806a08e4001801f004e00349a0874d0052027c0128b250b1a006a014c239003600a407e85eb022e08e400f8e6a805308e400f800d022e009c038875500064d0400f80bb0eca00ba006c027001a08e400f80cb14b201c40fa80291646002c5958763007617ac1938411162900a611c801b0472003401380cb14b201c40234027801a059411c8026801b08e400d800d006a00a42cf8239003e00f4052830d022e39ac2f580250016098c27082cb222d00f611c801f001a00d4014859f00060a2c73585eb004a002ca138263061607cc0f1403584720c94001400d8472007c01a801b001a032405d8769005d003611c803d006a167c00d81170006007c02481bd001a323459240498006006c00f804903e6445c27087430c0a14740dc886f112a18ac2f5821f06b20c2c9a482690932061a024c01b008f007c2c6403d808e00f401a804914aa06f446593cf163d012601e8049071a23b40f9804707f6167c01a82390006007c99b938d24ae03b4436886f0e86180430181d101a2214c44a862b0abe014452990f5106e1242024c1f3008e00f43b3859f014a0c3479b93cf030d011e01e859f006a08e400f804703e601241c686f9037101260528231149d011e52a81bd28162c4a01ec0350472007c06480fd017607e418680c4807708e400d4035847200b67ca80028053032403880fc804b087c0388a5a8037006c58480af041a005401282af071a2c34013c901000500960018333003e0054001801b16122c3401281fd06350096057859f041a4e343348c8d161d006e001801526822c3400d801da1da0aba00dc0af041a502c2088b04802b006c54c811700162a7c0c0801f0029006e001801b0636045c0c0876b0526007c00e8a9f191a234c51a8a9504321314017808502e60c3c011401d852607e40c081490cea2a4200dc01b064a28d200dc29303021dac26e801f026a086404240158eaa2a52007c11708fa0bb40238117052200262ec82ec800f0a6c8e1400586362be496d93571601000e00287e7000a018c003800300120bfc27e8e668013002400d8067000e056c0028063001e00540508103024201c40e68a73004e4d340959442802b001c2718015003a001403181171cd60024003815b000a018c0d780d301bd00760028063000e002400a84e30036019c0ad800f004e11dc042812b188a510c2394009804e030c004401b800e00140318117002a006c050802725c621bc78080bc803700140318007002a4cdc4378f01003a03e200ac0270013040c07280770009001e00180db000a018c08b87e717021d5401340058006001c08981f1000e000c00d8029001e2dfc00a8b6512ba044c0c5802516da1a6c01683fb009204e4a3286010c06001445888570f5a00d401385e90186071407d842703a2049a002c003000e003c0148b7f002a2d9400d802516da01241e38afd031604e4301860128ca1a6c53681430b3e25844ae811725de1af418586610cd219ac3328b811116429c01d8243016a13e483b8009007a08cc00283d1079e0c04184823507022a92024c69b0286167c089818b1126226445587c50f5a202497786bd061619843348b8105f600ec59984c5033a3b0c01380c31b8e173c0e2806f071500b6089818b16b201ac0134025800e000c0898029004a226441d93cf189e33245ac4025800e000c00d8a6d16fe003c0c580150052045c8299465078e2d6457e8f81072a1ccc013874b0ea217ac5c08197011e1cba00dc0150006001c5b28b7f0226003c0c58071026a243c3dc8379004d001e00a8029001e001c00d830d071a069400e8170803700a40038015001e059c00d810f16d22de403884c708e1001e014876b002a003c0038167003625a44b6810f08aa2da45bc84c7204e21a4856883510b22c04012859d0b3200b45b88425091a0e140248b5d0e660ed42554049898e409c437889510d2)) (q (ReplayFast.packedGroup 5 0x14105847d03320baa005c00906260032004c11708fa0c44172800581020014004800b05be0b7400b820b022e0a7c01c87db102a458c177823a801708e41058ce1047a162408b94a905320a4400582ad037d002e1bf82ec80130024006831300120034002820b032a045c009803080130c440048005041609ac114800b0ca615b408b92d50469002e1768005041609ac1138018801300240068313001200348c1800280134ac4002c00504160b7c16e8009003e35bc66a91e904761222004c311000b045c002819300610016002820b05da06540074005841608e413a801b05c2194c004816f284e5124002845321d20052004c20b05e60b3c00d82e104ea065413585890ca615b411a8117047252a41488c41217200248e18715038e0074005944908a643a400a81532402015a00ec12307ae027200dc2ed041609ac1158019822e00c2007c20b001a08f4670856d001e04b200ad31719fd0046363800d803200540f48019002a0034556819d005a04940c08adf022e000c008902710d61f0456680c3086e173c9f8800102562b5c148830f1f560bb4a5686911051003600c8015005a04940c08adf000643940068000802b004401682e9022e000c0c0801b02522b1c13d891b2262052403f8015010d006e0c087630bd6000c016801105d2006c7d08001047e030c03d811721ca0084553913110d607644178371061e0fdc14883b50502026406c837f1f2d006e0c085eb0312182412890e50002007c6b440199e2a000a008c1810022290c0f98003000a439451b81491492509c3b981ab012e01040cb401580320002008cf95022e058c00581cf1cd500161928004801b10dc5664005800a045c00080a501a6003400f8181148604843ff80aa801b0abc0008005248a045c00680e703e6029c14881ab064602a41bf84510baa0bb413a835505b6042c34885ad03ae0302006c0a5022e0afc735843700c900163bf92ff003a43b4052800b000206048738a488003003400a801b251200a400d800b001a00540008b03063600941008107047e00443608d1b000a2bea012c00d002a000400d800b160600a418d84e5004e4b6c10080df004a292c06181170126002c77b8d991dde358c0199129011a0d1c1ef813a8053080400680150002006c012802909de2bec12b841115e900a608b800d002a000400d800b160613ac01f80df004a359c0488d9c804f00d400d40058036002c58184e915f2114c012800d002a001481884250b7e217424e92d0804b003400a8025063604ac013945b026a292a013c00d002a009c1948a4a804f009409a831a804b00a4006801b0016037c0138a4b08a6) (q (ReplayFast.packedGroup 3 0x400481c3004e0044001800f002e001413a82e1006e08b4148821705323d6408c813f035200640038539002a002c20d812e8013008c00080270616000c08b82ed001e006c00b847f004a0054009800901ca05b435d86b501a6006c1a980e9033a04d40dd801d10061a3c00f80730055009e8928002800300040014023804e008a008c26d0021009e1888002804b0a6c0564005800a1f2200fc29b00b900069588000803b0a6c0aa401b8536054a00cc29b2391005e14d813c802b00149294013800a35aa007c0051b79002e0028df2801337dc002c117000a0024105800b001a11f40ca400b800a082c12440058016) (ReplayFast.packedGroup 2 0x40198003022e52a402240038416045c23e83110002055c189800d19a24742000c0030002045c00391830009001e00182750002000c19287ab00190016010808b0135000e1878001804e000408b800303860c54294804f0531000e013800300021eac172800d27f60b4410b4003862a000608b80230616)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32114 : (runProg 6 (evenMask 217) (s32114,get4 s32114 0) p32114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h32 h44 h78 h82 h86 h88 h90 h91 h94 h100 h102 h104 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s32114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),Z4846,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2001 u40 40),(R Z6115 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R Z7291 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 Z177 100),Z3793,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u86 Z1052 86),Z5036,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2183 u108 108),Z6616,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3003,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u104 Z383 104),Z4094,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5462 u32 32),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6844,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,Z3175⟩,⟨⟨Z593,(R Z4612 u102 102),Z593,Z593⟩,⟨(R u100 Z1754 100),(R Z5749 u32 32),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2610 49),(R (R Z7132 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z4877,Z940,Z940⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6220 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2859,(R (R Z7388 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z212 1),Z3848,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1133,(R Z5247 u32 32),Z1133,Z1133⟩,⟨Z2241,(R (R Z6681 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z7701 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4238,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1430 91),Z5503,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u104 Z2494 104),(R (R Z6896 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3214⟩,⟨⟨(R u15 Z630 15),Z4684,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1808,(R Z5807 u102 102),Z1808,Z1808⟩,⟨(R Z2670 u36 36),(R (R Z7174 u82 82) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z4932,Z974,Z974⟩,⟨Z2119,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2119,Z2119⟩,⟨(R Z2907 u88 88),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z260,Z3880,Z260,Z260⟩,⟨Z1201,(R Z5278 u102 102),Z1201,Z1201⟩,⟨Z2345,(R (R Z6743 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3094 u44 44),(R (R Z7762 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z499 90),Z4484,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1491,Z5690,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6955 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u14 Z695 14),(R Z4742 u102 102),(R u14 Z695 14),(R u14 Z695 14)⟩,⟨Z1885,Z5833,Z1885,Z1885⟩,⟨Z2695,(R (R Z7212 u82 82) u88 88),Z2695,Z2695⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,Z4995,Z990,Z990⟩,⟨Z2153,(R (R Z6551 u44 44) u108 108),Z2153,Z2153⟩,⟨Z2965,(R Z7544 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4036,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1324 90),Z5310,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u14 Z2363 14),(R Z6794 u88 88),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3123 u108 108),Z7812,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4539 u32 32),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5732 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z748 79),Z4780,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,(R Z5975 u88 88),Z1930,Z1930⟩,⟨Z2750,(R Z7253 u82 82),Z2750,Z2750⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4853 u32 32),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2007 104),Z6155,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2820 63),(R Z7310 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 Z182 100),Z3810,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u86 Z1059 86),Z5041,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2189,(R (R Z6656 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u90 Z3007 90),(R (R Z7655 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u104 Z397 104),Z4108,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5477 u102 102),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6861,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3186⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨Z1783,(R Z5789 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2624 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,Z4890,Z950,Z950⟩,⟨Z2095,(R Z6295 u88 88),Z2095,Z2095⟩,⟨(R Z2880 u40 40),(R (R Z7448 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z5255,Z1155,Z1155⟩,⟨Z2316,(R (R Z6688 u44 44) u108 108),Z2316,Z2316⟩,⟨(R u127 Z3056 127),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4252,Z455,Z455⟩,⟨(R u90 Z1434 90),Z5507,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2511 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3224⟩,⟨⟨(R u79 Z658 79),Z4704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5812 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2681 100),(R Z7180 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3394⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨Z978,Z4936,Z978,Z978⟩,⟨Z2130,(R (R Z6432 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u49 Z2929 49),(R Z7523 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3885,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1257 u26 26) u27 27),(R Z5282 u102 102),(R (R Z1257 u26 26) u27 27),(R (R Z1257 u26 26) u27 27)⟩,⟨Z2350,(R (R Z6753 u82 82) u94 94),Z2350,Z2350⟩,⟨Z3099,Z7768,Z3099,Z3099⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4517 u32 32) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5720 u32 32) u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),(R Z6982 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z730 15),Z4747,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1894,Z5845,Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R (R Z7227 u82 82) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3460⟩⟩,⟨⟨⟨Z146,Z3758,Z146,Z146⟩,⟨Z1016,(R Z5005 u32 32),Z1016,Z1016⟩,⟨(R Z2158 u44 44),Z6563,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2977,(R (R (R Z7558 u44 44) u88 88) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),Z4048,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5445 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u14 Z2367 14),(R Z6802 u88 88),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u63 Z3136 63),(R (R Z7836 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z565,(R Z4545 u32 32),Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5736 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z7033,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z755 79),Z4801,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1934,Z6007,Z1934,Z1934⟩,⟨Z2765,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2765,Z2765⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4857 u32 32),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6184 u82 82),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2840 127),(R (R Z7338 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3827,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5210,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2212 u44 44),Z6667,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3011 90),(R (R Z7679 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4208,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 (R u90 Z1422 90) 91),Z5481,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6876 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3197⟩,⟨⟨(R Z613 u108 108),Z4644,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1788 u36 36),(R Z5797 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z960 91),Z4901,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z2105,(R (R Z6331 u44 44) u108 108),Z2105,Z2105⟩,⟨(R Z2885 u40 40),(R Z7502 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5260 u32 32),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2326,Z6703,Z2326,Z2326⟩,⟨(R u127 (R u91 Z3063 91) 127),(R Z7728 u94 94),(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4340,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1438,(R Z5656 u32 32),Z1438,Z1438⟩,⟨(R u49 Z2521 49),(R Z6914 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u14 Z679 14),Z4720,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5816 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2685 100),(R (R Z7191 u82 82) u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z982,Z4959,Z982,Z982⟩,⟨Z2135,(R Z6495 u94 94),Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R Z7528 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3992,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u91 (R u90 Z1264 90) 91),Z5289,(R u91 (R u90 Z1264 90) 91),(R u91 (R u90 Z1264 90) 91)⟩,⟨(R u14 Z2355 14),(R Z6761 u82 82),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3110,(R (R Z7788 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R Z4524 u32 32),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5724 u32 32) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6997,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z735 15),Z4769,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,Z5850,Z1912,Z1912⟩,⟨(R u113 Z2731 113),(R Z7235 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3467⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R Z1020 u82 82),(R Z5010 u32 32),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2169,(R (R Z6584 u44 44) u108 108),Z2169,Z2169⟩,⟨(R Z2991 u26 26),(R Z7562 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z359,(R Z4077 u32 32),Z359,Z359⟩,⟨(R u91 Z1370 91),Z5453,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2377,(R (R Z6824 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R (R Z7845 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z576,(R Z4549 u32 32),Z576,Z576⟩,⟨Z1712,(R Z5741 u32 32),Z1712,Z1712⟩,⟨(R u113 Z2572 113),(R Z7089 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4806,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1944,Z6015,Z1944,Z1944⟩,⟨(R Z2778 u22 22),(R Z7270 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u22 22),(R Z4872 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6204 u82 82),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2849 127),(R Z7349 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3831,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5218,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2236 u108 108),(R (R Z6676 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4212 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1426 91),Z5491,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6881,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3203⟩,⟨⟨Z618,Z4663,Z618,Z618⟩,⟨(R u100 Z1798 100),(R Z5801 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2654,(R (R Z7165 u44 44) u108 108),Z2654,Z2654⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,(R Z4926 u32 32),Z970,Z970⟩,⟨Z2110,(R Z6371 u88 88),Z2110,Z2110⟩,⟨Z2896,(R Z7510 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u14 Z249 14),Z3874,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1181 u95 95),(R Z5264 u32 32),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2330,(R (R Z6726 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3086,Z7756,Z3086,Z3086⟩⟩,⟨⟨(R Z483 u26 26),Z4364,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1470,(R Z5662 u32 32),Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R Z6949 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u14 Z690 14),Z4734,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1875,Z5824,Z1875,Z1875⟩,⟨(R u100 Z2690 100),(R (R Z7205 u82 82) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,Z4964,Z986,Z986⟩,⟨Z2143,Z6540,Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4016 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1271 90),Z5303,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2359,Z6769,Z2359,Z2359⟩,⟨Z3119,(R (R Z7808 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z543 79),(R Z4532 u32 32),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5728 u32 32),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u49 Z2543 49),Z7012,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z743 79),Z4776,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R (R Z5934 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3493⟩⟩,⟨⟨⟨Z173,Z3767,Z173,Z173⟩,⟨(R Z1045 u22 22),(R Z5025 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2179,Z6608,Z2179,Z2179⟩,⟨Z2997,(R (R Z7592 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z376 u40 40),(R Z4086 u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u91 Z1377 91),(R Z5458 u32 32),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6835 u94 94),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z588 u44 44),(R Z4592 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1736 u36 36),(R Z5745 u32 32),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,Z7115,Z2594,Z2594⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z767 15),Z4811,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1950 u40 40),Z6064,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u86 Z2794 86),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z794 79),(R (R Z4850 u32 32) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2002 u40 40),Z6139,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),(R Z7292 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z179,Z3794,Z179,Z179⟩,⟨(R u86 Z1053 86),Z5038,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2184 u108 108),Z6623,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3004 90),(R Z7639 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u104 Z386 104),Z4096,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5463 u32 32),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2401,Z6846,Z2401,Z2401⟩,Z3177⟩,⟨⟨Z594,(R Z4616 u102 102),Z594,Z594⟩,⟨(R Z1763 u102 102),(R Z5750 u32 32),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2621 113),Z7133,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u27 27),Z4879,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2083,(R Z6232 u82 82),Z2083,Z2083⟩,⟨Z2863,(R (R Z7389 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1151,(R Z5249 u102 102),Z1151,Z1151⟩,⟨Z2295,(R (R Z6683 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u127 Z3049 127),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4240,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1431 90),Z5504,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u104 Z2495 104),Z6899,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3215⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R Z5809 u102 102),Z1817,Z1817⟩,⟨(R Z2671 u36 36),(R Z7176 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,Z4933,Z975,Z975⟩,⟨Z2121,(R Z6387 u88 88),Z2121,Z2121⟩,⟨Z2912,(R (R Z7518 u88 88) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u14 Z262 14),Z3881,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5279 u102 102),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2347,(R Z6748 u82 82),Z2347,Z2347⟩,⟨(R Z3095 u44 44),Z7764,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z500,Z4500,Z500,Z500⟩,⟨Z1493,(R (R Z5717 u32 32) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R Z6956 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u14 Z697 14),Z4744,(R u14 Z697 14),(R u14 Z697 14)⟩,⟨Z1886,Z5834,Z1886,Z1886⟩,⟨Z2700,(R (R Z7213 u82 82) u88 88),Z2700,Z2700⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,Z4999,Z1004,Z1004⟩,⟨Z2154,(R (R Z6552 u44 44) u108 108),Z2154,Z2154⟩,⟨Z2966,(R (R (R Z7552 u44 44) u88 88) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z340 79),Z4040,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1330 90),Z5311,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u14 Z2364 14),(R (R Z6795 u88 88) u94 94),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3124,(R (R Z7833 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z4540 u32 32),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5733 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z750 79),Z4781,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,(R Z5976 u88 88),Z1931,Z1931⟩,⟨Z2753,(R Z7254 u82 82),Z2753,Z2753⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4854 u32 32),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2009 104),Z6163,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z183 100),Z3813,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1075,Z5051,Z1075,Z1075⟩,⟨Z2204,Z6659,Z2204,Z2204⟩,⟨Z3008,(R (R Z7662 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R Z400 u88 88),Z4112,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z5478 u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6869 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3194⟩,⟨⟨Z605,Z4634,Z605,Z605⟩,⟨Z1785,(R Z5790 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2632 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z951 91),Z4894,(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z2096,Z6312,Z2096,Z2096⟩,⟨(R Z2882 u40 40),(R Z7491 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5256,Z1167,Z1167⟩,⟨Z2317,Z6693,Z2317,Z2317⟩,⟨(R u127 (R u91 Z3057 91) 127),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩⟩,⟨⟨Z459,(R Z4326 u32 32),Z459,Z459⟩,⟨(R u90 Z1435 90),Z5508,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2514 49),(R Z6907 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z659 79),Z4708,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5813 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2682,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2682,Z2682⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,(R Z4955 u32 32),Z979,Z979⟩,⟨Z2131,Z6455,Z2131,Z2131⟩,⟨(R u49 Z2932 49),(R Z7525 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3930 u32 32),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1259 u26 26) u27 27),(R Z5283 u102 102),(R (R Z1259 u26 26) u27 27),(R (R Z1259 u26 26) u27 27)⟩,⟨Z2351,(R Z6754 u82 82),Z2351,Z2351⟩,⟨Z3101,(R (R Z7771 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z512,(R (R Z4518 u32 32) u102 102),Z512,Z512⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5721 u32 32) u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z731 15),Z4748,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,Z5847,Z1896,Z1896⟩,⟨(R u49 Z2717 49),(R Z7228 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3463⟩⟩,⟨⟨⟨Z147,Z3759,Z147,Z147⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5006 u32 32),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2159 u44 44),Z6564,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2979,(R (R (R Z7559 u44 44) u88 88) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z346 79),Z4056,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5447,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u14 Z2368 14),(R Z6803 u88 88),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u63 Z3137 63),Z7841,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z567,(R Z4546 u32 32),Z567,Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5737 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4802 u32 32),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1941,Z6008,Z1941,Z1941⟩,⟨Z2767,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2767,Z2767⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4858 u32 32),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6195 u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2841 127),Z7340,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z187 100),Z3828,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5211 u32 32),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2214 u44 44),Z6672,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3012,(R (R Z7680 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z424 1),(R Z4209 u32 32),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z5484,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6877 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3198⟩,⟨⟨(R Z614 u108 108),Z4648,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1789 u36 36),(R Z5798 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z7160,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z961 91),Z4902,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2107,(R (R Z6332 u44 44) u108 108),Z2107,Z2107⟩,⟨Z2886,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5261 u32 32),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2327,Z6713,Z2327,Z2327⟩,⟨Z3071,(R (R Z7736 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z470 14),Z4348,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1439,(R Z5659 u32 32),Z1439,Z1439⟩,⟨(R u49 Z2522 49),Z6929,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u14 Z686 14),Z4724,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5819,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2687 100),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,Z4960,Z983,Z983⟩,⟨Z2136,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2136,Z2136⟩,⟨(R u113 Z2947 113),(R Z7529 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4004,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u91 (R u90 Z1265 90) 91),Z5293,(R u91 (R u90 Z1265 90) 91),(R u91 (R u90 Z1265 90) 91)⟩,⟨Z2356,(R Z6762 u82 82),Z2356,Z2356⟩,⟨Z3112,(R (R Z7789 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z525 15),(R Z4525 u32 32),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5725 u32 32),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6999,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z737 15),Z4772,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1917,Z5851,Z1917,Z1917⟩,⟨(R u113 Z2732 113),(R Z7236 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3488⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1021 u88 88),(R Z5011 u32 32),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2170,Z6591,Z2170,Z2170⟩,⟨Z2992,(R Z7563 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z365,(R Z4079 u32 32),Z365,Z365⟩,⟨(R u91 Z1371 91),(R (R Z5455 u32 32) u102 102),(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨Z2380,Z6826,Z2380,Z2380⟩,⟨(R u127 Z3153 127),(R (R Z7846 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,(R Z4550 u32 32),Z579,Z579⟩,⟨(R Z1733 u36 36),(R Z5742 u32 32),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2573 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4807,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1945 u40 40),Z6019,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u86 Z2783 86),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u26 26),(R Z4873 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6212 u82 82),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2850 127),(R Z7350 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨(R Z2237 u108 108),(R (R Z6677 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),(R Z7693 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4217 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1427 91),Z5492,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2477 u44 44),(R Z6884 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3208⟩,⟨⟨(R u15 (R u14 Z619 14) 15),Z4672,(R u15 (R u14 Z619 14) 15),(R u15 (R u14 Z619 14) 15)⟩,⟨(R u100 Z1799 100),(R Z5802 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,(R (R Z7166 u44 44) u108 108),Z2658,Z2658⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z4928 u102 102),Z971,Z971⟩,⟨Z2112,(R Z6372 u88 88),Z2112,Z2112⟩,⟨(R u104 Z2897 104),(R (R Z7512 u88 88) u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z251,Z3875,Z251,Z251⟩,⟨Z1188,(R Z5265 u32 32),Z1188,Z1188⟩,⟨Z2342,Z6729,Z2342,Z2342⟩,⟨Z3089,(R (R Z7759 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u90 Z488 90),(R Z4470 u32 32),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1471,(R Z5677 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R Z6951 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u14 Z691 14),Z4736,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1879,Z5827,Z1879,Z1879⟩,⟨Z2691,(R (R Z7207 u82 82) u88 88),Z2691,Z2691⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z987,Z4965,Z987,Z987⟩,⟨Z2144,Z6547,Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4020,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u91 Z1277 91),Z5307,(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨Z2360,(R (R Z6774 u44 44) u108 108),Z2360,Z2360⟩,⟨(R Z3120 u108 108),(R (R Z7809 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u91 (R u79 Z544 79) 91),(R Z4536 u32 32),(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),(R Z5729 u32 32),(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R (R Z1656 u88 88) u94 94) u95 95)⟩,⟨(R u49 Z2544 49),Z7014,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z744 79),Z4777,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5959,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3771,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1046 u22 22),(R Z5026 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2180,(R (R Z6609 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u90 Z2998 90),(R (R Z7623 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4088 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u91 Z1381 91),(R Z5459 u32 32),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2397 u78 78),(R Z6836 u94 94),(R Z2397 u78 78),(R Z2397 u78 78)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z589 u44 44),(R Z4596 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1737,(R Z5746 u32 32),Z1737,Z1737⟩,⟨(R u49 Z2597 49),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z789 79),Z4812,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R (R Z6081 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u86 Z2797 86),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u78 78),(R Z4851 u32 32),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u104 Z2004 104),(R (R Z6151 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),(R Z7308 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z180 100),Z3799,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1057 86),Z5039,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2186 u108 108),Z6624,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,(R (R Z7647 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u104 Z392 104),Z4098,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5473 u102 102),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6851 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3182⟩,⟨⟨Z599,(R Z4620 u102 102),Z599,Z599⟩,⟨Z1765,(R Z5751 u32 32),Z1765,Z1765⟩,⟨(R u113 Z2622 113),Z7134,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u91 Z948 91),Z4885,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2084,Z6256,Z2084,Z2084⟩,⟨Z2866,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,Z5251,Z1153,Z1153⟩,⟨Z2300,(R (R Z6684 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3050 127),(R Z7708 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4244,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1432 90),Z5505,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u104 Z2500 104),(R Z6901 u82 82),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3217⟩,⟨⟨(R u79 Z656 79),Z4696,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5810 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2678,(R (R Z7177 u82 82) u94 94),Z2678,Z2678⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z4934,Z976,Z976⟩,⟨Z2122,(R Z6396 u88 88),Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R (R Z7519 u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3882,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1235,(R Z5280 u102 102),Z1235,Z1235⟩,⟨Z2348,(R (R Z6750 u82 82) u88 88),Z2348,Z2348⟩,⟨(R Z3096 u44 44),Z7766,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z501 90),Z4504,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5718 u32 32) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),(R Z6957 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z727 15),Z4745,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,Z5840,Z1892,Z1892⟩,⟨(R u49 Z2705 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3456⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,⟨Z1005,(R (R Z5003 u32 32) u102 102),Z1005,Z1005⟩,⟨Z2155,Z6555,Z2155,Z2155⟩,⟨Z2968,(R Z7553 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z341 79),Z4042,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5312,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2365,(R Z6796 u88 88),Z2365,Z2365⟩,⟨(R u63 Z3127 63),(R (R Z7834 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4542 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5734 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z751 79),Z4782,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,Z5992,Z1932,Z1932⟩,⟨Z2756,(R Z7255 u82 82),Z2756,Z2756⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4855 u32 32),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2010 104),(R (R Z6179 u82 82) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2834 127),(R Z7316 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z184,Z3823,Z184,Z184⟩,⟨(R u86 Z1112 86),Z5053,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2210 u44 44),Z6660,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z3009 90),(R (R Z7673 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨Z1414,(R Z5479 u102 102),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6874 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3195⟩,⟨⟨Z608,Z4636,Z608,Z608⟩,⟨(R Z1786 u36 36),(R Z5791 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z7148,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z952 91),Z4897,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2099,Z6327,Z2099,Z2099⟩,⟨(R Z2883 u40 40),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z5257,Z1168,Z1168⟩,⟨Z2318,Z6695,Z2318,Z2318⟩,⟨(R u127 Z3061 127),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4328 u32 32),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u90 Z1436 90),(R (R Z5654 u32 32) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2515 49),(R Z6909 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z660 79),Z4712,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5814 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2683 100),(R Z7184 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R Z4957 u102 102),Z980,Z980⟩,⟨Z2133,(R (R Z6475 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u113 Z2940 113),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z3938 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1260 u26 26),(R Z5284 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u14 Z2352 14),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3106,(R (R Z7782 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4519 u32 32) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u14 Z1510 14),(R (R Z5722 u32 32) u102 102),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u113 Z2536 113),Z6993,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z732 15),Z4749,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z5848,Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z7230 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3464⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5008 u32 32),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2167,Z6568,Z2167,Z2167⟩,⟨(R Z2989 u26 26),(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z349,Z4061,Z349,Z349⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5450,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2369,(R Z6804 u88 88),Z2369,Z2369⟩,⟨(R u63 Z3140 63),(R (R Z7843 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z568,(R Z4547 u32 32),Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5739 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),(R Z7085 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z758,(R Z4804 u102 102),Z758,Z758⟩,⟨Z1942,(R (R Z6011 u44 44) u108 108),Z1942,Z1942⟩,⟨(R Z2775 u22 22),(R Z7268 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4869 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6196 u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2846 127),(R Z7343 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z188,Z3829,Z188,Z188⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5213 u102 102),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2229,(R (R Z6673 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3018,(R (R Z7681 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R Z4210 u32 32),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5486,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2454,Z6878,Z2454,Z2454⟩,Z3200⟩,⟨⟨(R Z615 u108 108),Z4652,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u100 Z1796 100),(R Z5799 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2645,(R (R Z7163 u44 44) u108 108),Z2645,Z2645⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z963 91),Z4922,(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z2108,(R Z6356 u88 88),Z2108,Z2108⟩,⟨(R u104 Z2888 104),(R Z7508 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5262 u32 32),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2328,(R Z6714 u82 82),Z2328,Z2328⟩,⟨Z3080,(R (R Z7743 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u14 Z472 14),Z4356,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1447,(R Z5660 u32 32),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6947 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u14 Z688 14),Z4728,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨Z2688,(R (R Z7203 u82 82) u88 88),Z2688,Z2688⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,Z4962,Z984,Z984⟩,⟨Z2141,Z6536,Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R Z7530 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4007 u32 32),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),Z5294,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u14 Z2357 14),Z6767,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3115,(R (R Z7790 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z530 15),(R Z4527 u32 32),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R Z1653 u88 88) u94 94) u95 95),(R Z5726 u32 32),(R (R (R Z1653 u88 88) u94 94) u95 95),(R (R (R Z1653 u88 88) u94 94) u95 95)⟩,⟨Z2541,(R (R Z7004 u44 44) u108 108),Z2541,Z2541⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z741 15),(R Z4773 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5863,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z7238 u82 82) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3489⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3764,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5022 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2171,Z6595,Z2171,Z2171⟩,⟨Z2994,(R Z7564 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z374,(R Z4080 u32 32),Z374,Z374⟩,⟨(R u91 Z1375 91),(R Z5456 u32 32),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2386,(R Z6829 u94 94),Z2386,Z2386⟩,⟨(R u127 Z3154 127),(R (R Z7847 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,(R Z4551 u32 32),Z586,Z586⟩,⟨(R Z1734 u36 36),(R Z5743 u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2575 113),(R Z7091 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z763 15),Z4809,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1946 u40 40),Z6028,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u86 Z2788 86),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4874 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2852 127),Z7359,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,Z5220,Z1130,Z1130⟩,⟨(R Z2238 u108 108),(R (R Z6679 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3030 63),(R Z7694 u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4220 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1428 91),Z5493,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2478 u40 40),Z6891,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3209⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4676,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨(R u100 Z1800 100),(R Z5803 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2660,Z7168,Z2660,Z2660⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z4929,Z972,Z972⟩,⟨Z2115,(R (R (R Z6381 u44 44) u88 88) u108 108),Z2115,Z2115⟩,⟨(R u104 Z2899 104),(R (R Z7513 u88 88) u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u14 Z256 14),Z3878,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1189,(R Z5266 u32 32),Z1189,Z1189⟩,⟨Z2343,(R Z6731 u82 82),Z2343,Z2343⟩,⟨(R Z3092 u44 44),(R (R Z7760 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z489,(R Z4472 u32 32),Z489,Z489⟩,⟨Z1473,(R Z5678 u102 102),Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R Z6953 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u14 Z693 14),Z4739,(R u14 Z693 14),(R u14 Z693 14)⟩,⟨Z1880,Z5828,Z1880,Z1880⟩,⟨(R u100 Z2692 100),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,(R Z4991 u32 32),Z988,Z988⟩,⟨Z2145,Z6548,Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R Z7542 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1317 90),Z5308,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u14 Z2361 14),Z6775,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3121 u108 108),(R (R Z7810 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4537 u32 32),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5730 u32 32),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u49 Z2545 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z746 79),Z4778,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,(R Z5963 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z7249 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3496⟩⟩,⟨⟨⟨Z175,Z3773,Z175,Z175⟩,⟨(R Z1048 u22 22),(R Z5028 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2181,(R (R Z6611 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u90 Z3001 90),(R (R Z7624 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z378 u40 40),Z4092,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u91 Z1382 91),(R Z5460 u32 32),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6840,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z590 u44 44),(R Z4600 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1752 100),(R Z5747 u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2598 49),(R Z7124 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z790 79),(R Z4838 u32 32),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1990,(R (R Z6083 u44 44) u108 108),Z1990,Z1990⟩,⟨(R Z2800 u102 102),(R Z7288 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4852 u32 32),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2006 104),(R (R Z6152 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),(R (R Z7309 u88 88) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z181,Z3800,Z181,Z181⟩,⟨(R u86 Z1058 86),Z5040,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2188 u108 108),(R (R Z6655 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3006 90),Z7649,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u104 Z394 104),Z4100,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5474 u102 102),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6858 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3185⟩,⟨⟨Z602,Z4624,Z602,Z602⟩,⟨Z1782,(R Z5752 u32 32),Z1782,Z1782⟩,⟨(R u113 Z2623 113),Z7135,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,Z4886,Z949,Z949⟩,⟨Z2086,(R (R Z6276 u44 44) u108 108),Z2086,Z2086⟩,⟨Z2872,(R (R Z7429 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,Z5254,Z1154,Z1154⟩,⟨Z2312,(R (R Z6687 u44 44) u108 108),Z2312,Z2312⟩,⟨(R u127 (R u91 Z3051 91) 127),(R Z7710 u94 94),(R u127 (R u91 Z3051 91) 127),(R u127 (R u91 Z3051 91) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4245,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1433 90),Z5506,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2503 u108 108),(R (R Z6903 u82 82) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3220⟩,⟨⟨(R u79 Z657 79),Z4700,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5811 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2679 100),(R Z7178 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3393⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3706,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z977,Z4935,Z977,Z977⟩,⟨Z2125,(R (R Z6431 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R (R Z7520 u88 88) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3883,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1254,(R Z5281 u102 102),Z1254,Z1254⟩,⟨Z2349,(R Z6752 u82 82),Z2349,Z2349⟩,⟨(R Z3097 u44 44),Z7767,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4512,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5719 u32 32) u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z728 15),Z4746,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1893,Z5843,Z1893,Z1893⟩,⟨(R u49 Z2706 49),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1006,(R Z5004 u32 32),Z1006,Z1006⟩,⟨Z2156,Z6559,Z2156,Z2156⟩,⟨Z2976,(R (R (R Z7557 u44 44) u88 88) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),Z4044,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5443 u32 32),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u14 Z2366 14),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u63 Z3128 63),(R (R Z7835 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R Z4544 u32 32),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5735 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z7032,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z753 79),Z4783,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,Z5995,Z1933,Z1933⟩,⟨Z2764,(R Z7256 u82 82),Z2764,Z2764⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4856 u32 32),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R (R Z6180 u82 82) u88 88),Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z7317 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3826,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5055,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2211 u44 44),Z6663,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z3010 90),(R (R Z7678 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4196,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 (R u90 Z1421 90) 91),(R Z5480 u102 102),(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6875 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3196⟩,⟨⟨Z612,Z4640,Z612,Z612⟩,⟨(R Z1787 u36 36),(R Z5792 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),Z7150,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z953,Z4900,Z953,Z953⟩,⟨Z2104,(R (R Z6329 u44 44) u108 108),Z2104,Z2104⟩,⟨(R Z2884 u40 40),(R (R Z7501 u88 88) u94 94),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,(R (R Z5259 u32 32) u102 102),Z1174,Z1174⟩,⟨Z2319,Z6700,Z2319,Z2319⟩,⟨(R u127 (R u91 Z3062 91) 127),(R Z7727 u94 94),(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩⟩,⟨⟨Z463,(R Z4336 u102 102),Z463,Z463⟩,⟨Z1437,(R Z5655 u32 32),Z1437,Z1437⟩,⟨(R u49 Z2518 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R Z3227 u94 94)⟩,⟨⟨(R Z669 u78 78),Z4716,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1860 100),(R Z5815 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2684,(R Z7185 u82 82),Z2684,Z2684⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z981,Z4958,Z981,Z981⟩,⟨Z2134,(R (R Z6476 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u113 Z2943 113),(R Z7527 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3984,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u91 (R u90 Z1262 90) 91),Z5288,(R u91 (R u90 Z1262 90) 91),(R u91 (R u90 Z1262 90) 91)⟩,⟨Z2353,(R Z6760 u82 82),Z2353,Z2353⟩,⟨Z3108,(R (R Z7787 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4520 u32 32) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R Z5723 u32 32) u102 102),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2537 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z734 15),Z4750,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,Z5849,Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3465⟩⟩,⟨⟨⟨Z153,Z3761,Z153,Z153⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5009 u32 32),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2168,(R (R Z6583 u44 44) u108 108),Z2168,Z2168⟩,⟨(R Z2990 u26 26),(R Z7561 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z353,Z4076,Z353,Z353⟩,⟨(R u91 Z1369 91),Z5451,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2375,(R Z6818 u94 94),Z2375,Z2375⟩,⟨(R u127 Z3151 127),(R (R Z7844 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z573,(R Z4548 u32 32),Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5740 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R Z7087 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4805,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1943,(R (R Z6012 u44 44) u108 108),Z1943,Z1943⟩,⟨(R Z2776 u22 22),(R Z7269 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4871 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 Z2066 104),(R Z6203 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5215,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2230,(R (R Z6675 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u63 Z3019 63),(R Z7689 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4211 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1425 91),Z5490,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6880,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3201⟩,⟨⟨(R Z616 u108 108),Z4661,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u100 Z1797 100),(R Z5800 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2647,(R (R Z7164 u44 44) u108 108),Z2647,Z2647⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,Z4925,Z966,Z966⟩,⟨Z2109,(R Z6364 u88 88),Z2109,Z2109⟩,⟨(R u104 Z2891 104),(R Z7509 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5263 u32 32),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2329,Z6721,Z2329,Z2329⟩,⟨Z3082,(R (R Z7754 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u14 Z477 14),Z4360,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1452,(R Z5661 u32 32),Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u14 Z689 14),Z4732,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1873,Z5821,Z1873,Z1873⟩,⟨(R u100 Z2689 100),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,Z4963,Z985,Z985⟩,⟨Z2142,Z6539,Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R Z7533 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4008 u32 32),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1268 90),Z5297,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u14 Z2358 14),(R Z6768 u94 94),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R Z3118 u108 108),(R (R Z7803 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4528 u32 32),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u95 95),(R Z5727 u32 32),(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R (R Z1654 u88 88) u94 94) u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z742 79),(R Z4775 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5865,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3491⟩⟩,⟨⟨⟨Z172,Z3765,Z172,Z172⟩,⟨Z1023,(R Z5024 u102 102),Z1023,Z1023⟩,⟨Z2172,Z6607,Z2172,Z2172⟩,⟨(R u90 Z2995 90),Z7591,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4085 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u91 Z1376 91),(R Z5457 u32 32),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2395 u102 102),(R (R (R Z6834 u44 44) u94 94) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3162 127),(R (R Z7848 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4552 u32 32),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1735 u36 36),(R Z5744 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2593 u82 82),(R (R Z7113 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z765 15),Z4810,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1948 u40 40),(R Z6036 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u86 Z2792 86),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z4875 u102 102),Z917,Z917⟩,⟨(R u104 Z2076 104),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2855,Z7374,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1132,Z5221,Z1132,Z1132⟩,⟨(R Z2240 u108 108),(R (R Z6680 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3035 63),(R Z7695 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4224,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1429 91),Z5495,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6893,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3211⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4680,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨(R u100 Z1801 100),(R Z5806 u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2665,Z7171,Z2665,Z2665⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z4930,Z973,Z973⟩,⟨Z2116,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2116,Z2116⟩,⟨(R u104 Z2902 104),(R (R Z7514 u88 88) u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u14 Z258 14),Z3879,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1192,(R Z5267 u32 32),Z1192,Z1192⟩,⟨Z2344,Z6738,Z2344,Z2344⟩,⟨Z3093,(R (R Z7761 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u90 Z495 90),(R Z4480 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1490,Z5683,Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u14 Z694 14),(R Z4740 u32 32),(R u14 Z694 14),(R u14 Z694 14)⟩,⟨Z1881,Z5832,Z1881,Z1881⟩,⟨(R u100 Z2693 100),(R (R Z7211 u82 82) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,(R Z4993 u102 102),Z989,Z989⟩,⟨Z2146,(R (R Z6549 u44 44) u108 108),Z2146,Z2146⟩,⟨Z2961,(R Z7543 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),Z5309,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2362,Z6776,Z2362,Z2362⟩,⟨(R Z3122 u108 108),(R (R Z7811 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4538 u32 32),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨Z1659,(R Z5731 u32 32),Z1659,Z1659⟩,⟨(R u49 Z2546 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3264⟩,⟨⟨(R u79 Z747 79),Z4779,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R Z5964 u82 82),Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3774,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u86 Z1051 86),Z5032,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2182,(R (R Z6612 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3002,(R Z7633 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R Z379 u40 40),Z4093,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u91 Z1383 91),(R Z5461 u32 32),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R Z6843 u44 44) u108 108),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z591 u44 44),(R Z4608 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1753 100),(R Z5748 u32 32),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2606 49),Z7129,(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z791 79),(R Z4840 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1999 u40 40),(R (R Z6084 u44 44) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2806,(R Z7290 u82 82),Z2806,Z2806⟩,Z3560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32114 ok32114)
