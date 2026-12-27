import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 1564827) (lf 136354475212840) (lf 1564827) (lf 1564827)) (node (lf 1035945575462789254) (lf 101161445818424) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2007157) (lf 101160975827000) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 1117010366271782998) (lf 1138699) (lf 1138699)) (node (lf 10994736881380184383498) (lf 8855337974269622157364) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1071978770998018190) (lf 1098999263142862940) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2105565)) (node (node (lf 10805715085) (lf 927825091356885016) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 1008926177123582030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675210) (lf 747674509863337996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227925)) (node (node (lf 84122774184073) (lf 7896107269240841109532) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487963) (lf 891794096455729172) (lf 33539064487963) (lf 33539064487963)) (node (lf 16577781927) (lf 9002920916466635718676) (lf 16577781927) (lf 16577781927)) (lf 3162443))) (node (node (node (lf 729663413244969092) (lf 89620666974236) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12953329821) (lf 1080963973643681836) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 134155384815676) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 1098979471933505592) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740152582149) (lf 123154966315024) (lf 24740152582149) (lf 24740152582149)) (node (lf 11142328850567594852366) (lf 7379562422871689527354) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 6567707497755597504520) (lf 63228026216531) (lf 63228026216531)) (lf 2056439)) (node (node (lf 14161240211) (lf 1008911879848329240) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 666607518017028104) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 9002839847275296391180) (lf 15101304989) (lf 15101304989)) (lf 3260709)) (node (node (lf 6107389979) (lf 105557411594280) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1099000914557960212) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056427) (lf 7453313359374526644262) (lf 2056427) (lf 2056427)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 136347495456808) (lf 4765048839) (lf 4765048839)) (node (lf 1315106069726691332) (lf 1117002666804314156) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 129206509461643) (lf 1004418179181199434) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528306077753) (lf 134148203937852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702640716170477700) (lf 7600959357463881646096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 9150566950839874437184) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810643) (lf 765686707470549000) (lf 1810643) (lf 1810643)) (lf 2105585)) (node (node (lf 99516339658901) (lf 9150666008041444212760) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558569) (lf 990866691188293640) (lf 35737953558569) (lf 35737953558569)) (node (lf 140752589668572) (lf 76972793987084) (lf 140752589668572) (lf 140752589668572)) (lf 3359023)) (node (node (lf 51129237020685) (lf 927840484519739432) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 105014501244966) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449731119) (lf 801734197529428010) (lf 7449731119) (lf 7449731119)) (lf 3195235))) (node (node (node (lf 79791760605864921497911300) (lf 981883685752750132) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 1008906383766503470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 990907373118521426) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332411) (lf 120953259130968) (lf 8255332411) (lf 8255332411))) (node (node (lf 11745222795) (lf 9150287705672744402968) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 1080987069293920328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 891787498916200456) (lf 135804116066455) (lf 135804116066455)) (lf 3318163)) (node (node (lf 14429642899) (lf 123155771654172) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719541) (lf 122604942393356) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 7305739396888977145876) (lf 1990891) (lf 1990891)) (lf 3473723)) (node (node (lf 990878240020267148) (lf 963880277192015912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834058006599) (lf 1099000916034355242) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657395039200673872) (lf 828760193877082162) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3195253)))) (node (node (node (node (lf 155659) (lf 810737552788455440) (lf 155659) (lf 155659)) (node (lf 1826967) (lf 123156979630124) (lf 1826967) (lf 1826967)) (node (lf 57729796874311) (lf 101162049855544) (lf 57729796874311) (lf 57729796874311)) (node (lf 1675403390463279156) (lf 891813887195267128) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 9597722763) (lf 684626311150501904) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422562) (lf 1008926175378751540) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523155985) (lf 134155384815720) (lf 44535523155985) (lf 44535523155985)) (lf 1056879)) (node (node (lf 3422724115) (lf 1116976278525018136) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 1008926177660452950) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 765688907835981836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 101715631349909) (lf 7896125283639350624284) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124557991190806554) (lf 122605479264276) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642341) (lf 1098959680724140052) (lf 66528037642341) (lf 66528037642341)) (lf 3293515))) (node (node (node (lf 1409392645) (lf 837759151358033948) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 927843783054671916) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385855918146) (lf 945864779774967878) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712130791) (lf 108857020432444) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217805837) (lf 864770297587662864) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 1008916280176607290) (lf 16040452267) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 666607517547266056) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2023663)) (node (node (lf 29139004497941) (lf 7896107267041817853976) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 1004393985495842824) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810637) (lf 990868890009960460) (lf 1810637) (lf 1810637)) (lf 3211559)) (node (node (lf 14698127515) (lf 119852807585832) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 1004400584578973734) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943787) (lf 8117396146029278461990) (lf 16040943787) (lf 16040943787)) (lf 3211609))) (node (node (node (lf 13355786375) (lf 102265520603180) (lf 13355786375) (lf 13355786375)) (node (lf 30239724216359) (lf 1117004865827602476) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576194228362) (lf 1004423676739420234) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 113643749955258445950812216) (lf 111056580640842) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 918820095354028164) (lf 1008918476381323280) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 32439284441139) (lf 7896125307828606435400) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728661) (lf 9002812823478508863496) (lf 1728661) (lf 1728661)) (lf 17249018081)) (node (node (lf 10537312389) (lf 900805692213231644) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 122604674154504) (lf 66524279136297) (lf 66524279136297)) (node (lf 140752589668512) (lf 747678906030800916) (lf 140752589668512) (lf 140752589668512)) (lf 3522863)) (node (node (lf 85837127663781805736280076) (lf 900819985864507432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526433) (lf 105014501376038) (lf 12953526433) (lf 12953526433)) (node (lf 16175194287) (lf 828755796904312874) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 110510650499207) (lf 1116992774085738550) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174537) (lf 8043744282121173909550) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679501) (lf 1098993765584724050) (lf 1679501) (lf 1679501)) (lf 2056427)) (node (node (lf 13892968591) (lf 864774695634141208) (lf 13892968591) (lf 13892968591)) (node (lf 3825639475) (lf 8043708269816829296716) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553853078) (lf 74773770731528) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 7084387479601361141788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184567) (lf 76972190007308) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 8117396136133673811988) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 270351) (lf 1117002666804314152) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 97862910869554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852679251) (lf 97862440943666) (lf 7852679251) (lf 7852679251)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 123156242235408) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 864790088797028396) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 14965932092) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641320629) (lf 909828285704781880) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476787339) (lf 6641530507245635469328) (lf 11476787339) (lf 11476787339)) (node (lf 3020251149) (lf 7379562420672666271798) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418185) (lf 6789032397843495747592) (lf 62127843418185) (lf 62127843418185)) (lf 974943)) (node (node (lf 5570453523) (lf 7379508360984463310872) (lf 5570453523) (lf 5570453523)) (node (lf 134152768102548) (lf 1080987070501879898) (lf 134152768102548) (lf 134152768102548)) (node (lf 1567303803656044572) (lf 6789203536828359393292) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3473693)) (node (node (lf 720660063086346376) (lf 1008919576698273820) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855786745484361882) (lf 81370236518420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66527500509225) (lf 990873288862040084) (lf 66527500509225) (lf 66527500509225)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 1080953531236483100) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 927847081589604396) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 990900776048754758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880247) (lf 115454224498748) (lf 16577880247) (lf 16577880247))) (node (node (lf 81000834017453136398098436) (lf 1116971880478507024) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 1117015865373425722) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 6272640657369000624136) (lf 16309215443) (lf 16309215443)) (lf 1958079)) (node (node (lf 10182836931263069331460) (lf 1008919576429838360) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 891787499385962504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 891789697939456012) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 14698111115) (lf 810743593928343592) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 122606687060006) (lf 516155) (lf 516155)) (node (lf 1974507) (lf 91265371176998) (lf 1974507) (lf 1974507)) (lf 3342681))) (node (node (node (lf 13355901063) (lf 15033720876) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 1117010363385823276) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140427) (lf 122609640030288) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905775554745) (lf 120952453791824) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1140973575) (lf 1008926172962832400) (lf 1140973575) (lf 1140973575)) (node (lf 11289920815357093109778) (lf 7896134315027861192776) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16443482261) (lf 828737105206640648) (lf 16443482261) (lf 16443482261)) (lf 17248821441)) (node (node (lf 5838675991) (lf 1116978477548240924) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 1004384090159480844) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 765693305882492948) (lf 876647) (lf 876647)) (lf 3424565)) (node (node (lf 121506572230797) (lf 123157785034792) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 860288695306485802) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 990885382684377130) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 110511187370117) (lf 123158188548160) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046897705) (lf 7084369478396991160372) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 122610311200856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315707)) (node (node (lf 10035172900632860393480) (lf 1080947480969150488) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 9150548943038434689100) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882073) (lf 666609714691473420) (lf 66526426882073) (lf 66526426882073)) (lf 3293453)) (node (node (lf 48929945329673) (lf 1008908581581832220) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614280857) (lf 122604942589964) (lf 136901614280857) (lf 136901614280857)) (node (lf 7449944167) (lf 909808493555843092) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 86441664369572614215221262) (lf 1117004865827602472) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 1004423675128807474) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846332147) (lf 97863514849330) (lf 16846332147) (lf 16846332147)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 819744752580083736) (lf 1335431) (lf 1335431)) (node (lf 4362346521) (lf 1080962874132037676) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745161) (lf 14965997628) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712114357) (lf 101162049732664) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624500363) (lf 9150287701274697891856) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 1008919578443104310) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220488) (lf 630578720528236552) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2105591)) (node (node (lf 14161191059) (lf 1008906382290108440) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 122606687084582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 7453313345080875483148) (lf 14832853149) (lf 14832853149)) (lf 3522847)) (node (node (lf 828750302635262088) (lf 9150666010240467468316) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738222026805) (lf 81370840555540) (lf 35738222026805) (lf 35738222026805)) (node (lf 108807751488355205353373736) (lf 765703203097755686) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227987))) (node (node (node (lf 1220741) (lf 102265520603176) (lf 1220741) (lf 1220741)) (node (lf 3020234757) (lf 927851479636181036) (lf 3020234757) (lf 3020234757)) (node (lf 129207314784459) (lf 1098987168514957382) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150697582724241866934) (lf 134148203872316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321394720901) (lf 1008906381753237520) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174817425) (lf 9150503900445091135552) (lf 16174817425) (lf 16174817425)) (node (lf 133605361377491) (lf 747672310303211528) (lf 133605361377491) (lf 133605361377491)) (lf 8658034801)) (node (node (lf 99516339626131) (lf 1008926173499703320) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 945830694914506760) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 990868890010124300) (lf 1843423) (lf 1843423)) (lf 3244331)) (node (node (lf 33537051025421) (lf 837768490630152232) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 105014501179430) (lf 1564859) (lf 1564859)) (node (lf 16108044492) (lf 91266445082662) (lf 16108044492) (lf 16108044492)) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 123156980588590) (lf 22541666230281) (lf 22541666230281)) (node (lf 819750800901554310) (lf 1117024657037197356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738507) (lf 134155384815696) (lf 14832738507) (lf 14832738507)) (node (lf 1153058410315284664) (lf 1098999263142838352) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956875) (lf 6641530511643681980440) (lf 9731956875) (lf 9731956875)) (node (lf 102816485367955) (lf 1008923977697640520) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106587207) (lf 74772696760328) (lf 48934106587207) (lf 48934106587207)) (lf 3219847)) (node (node (lf 10268893319) (lf 900805692213264412) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 860288693293219852) (lf 35737953443865) (lf 35737953443865)) (node (lf 13060808272824844976194) (lf 801722103438393364) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3506487)) (node (node (lf 720662262378037388) (lf 1080969471201902632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1646725) (lf 105014769680426) (lf 1646725) (lf 1646725)) (node (lf 1657395039200723048) (lf 828760191998033970) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457393))) (node (node (node (lf 900799099506311300) (lf 123158993854540) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 1008908583192444980) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 134153237332056) (lf 131405532717199) (lf 131405532717199)) (lf 2056437)) (node (node (lf 10035389081661512712200) (lf 819738698689380376) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 4094074901) (lf 1117015866581385292) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 6272640659568023879692) (lf 51133398278219) (lf 51133398278219)) (lf 3490065)) (node (node (lf 84628054252200188107210772) (lf 1008911880116764700) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1116994424628740248) (lf 1004393986301149204) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6912794663) (lf 990873288056471572) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 1564833) (lf 1117010363385823272) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 122607895019576) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 1098976173398622258) (lf 16577880243) (lf 16577880243)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 734172510832263184) (lf 90117) (lf 90117)) (node (lf 1826971) (lf 1117024657037197352) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442438) (lf 122607895248952) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1675405039932162148) (lf 101162049568824) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 2885787659) (lf 123159933378650) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 1008918478797242420) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1099000919389798492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007261)) (node (node (lf 10805715081) (lf 963853888912719896) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 9150566958536455831630) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 747674510937079820) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277077)) (node (node (lf 101715094462613) (lf 1008916278163341340) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624059232299) (lf 1004411578487455764) (lf 67624059232299) (lf 67624059232299)) (node (lf 15503777959) (lf 81369766690836) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 1089541) (lf 89620667007004) (lf 1089541) (lf 1089541)) (node (lf 15100813469) (lf 864793387331960876) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 909835982755938374) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147447) (lf 990893080071340088) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740957921293) (lf 1116971880478474256) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 7527136375461634375738) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 6789068426640514777096) (lf 50033618214931) (lf 50033618214931)) (lf 2056431)) (node (node (lf 14161436819) (lf 8855301930079440338968) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 1004384089891045384) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 909804095509331980) (lf 15101305037) (lf 15101305037)) (lf 3309861)) (node (node (lf 10537361555) (lf 109955994976296) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 860280998456541222) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925323) (lf 828753596270444582) (lf 1925323) (lf 1925323)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 95668450738220) (lf 9597689991) (lf 9597689991)) (node (lf 1315106070263562244) (lf 927853678659469356) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 129207314768011) (lf 111057050468426) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528305946681) (lf 134148204068924) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7526974222789667537028) (lf 1008916277358034960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131954281660560) (lf 1080987068757049408) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482323) (lf 765686708812726280) (lf 16443482323) (lf 16443482323)) (lf 2105569)) (node (node (lf 10537345173) (lf 85764860084252) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 1004423672310235144) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709958095008) (lf 1098955282677694476) (lf 123709958095008) (lf 123709958095008)) (lf 3440943)) (node (node (lf 51131384569877) (lf 123157382332456) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 122606687289382) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194347) (lf 828755793951522858) (lf 16175194347) (lf 16175194347)) (lf 3260771))) (node (node (node (lf 79791760605869319544422404) (lf 123157383241780) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825541159) (lf 1008911881324724270) (lf 3825541159) (lf 3825541159)) (node (lf 13758980237) (lf 1004423677276291154) (lf 13758980237) (lf 13758980237)) (node (lf 8255266875) (lf 134148204068952) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706443) (lf 83565836828696) (lf 13892706443) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 1117015866312949832) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951430) (lf 74772696924168) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3350935)) (node (node (lf 12282159239) (lf 6862999529118679597084) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974297) (lf 945832893937762316) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925283) (lf 7453313349478921994260) (lf 1925283) (lf 1925283)) (lf 3178813)) (node (node (lf 990879889489035404) (lf 981894675969933352) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687883271) (lf 891810589130145842) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974511) (lf 828760194950823986) (lf 1974511) (lf 1974511)) (lf 3277173)))) (node (node (node (node (lf 9518817189505810874372) (lf 819744752043212816) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1564815) (lf 1080959575597105196) (lf 1564815) (lf 1564815)) (node (lf 44535120453641) (lf 1098983324787834936) (lf 44535120453641) (lf 44535120453641)) (node (lf 1675405039932047412) (lf 8117459206319666413624) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 10403029131) (lf 7526956208386795044880) (lf 10403029131) (lf 10403029131)) (node (lf 1053937981793255562) (lf 1080987067951743028) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434569) (lf 5460866824533992112136) (lf 62127843434569) (lf 62127843434569)) (lf 1056863)) (node (node (lf 5570207763) (lf 8043564126041450856472) (lf 5570207763) (lf 5570207763)) (node (lf 134152768102578) (lf 9150566962934502342742) (lf 134152768102578) (lf 134152768102578)) (node (lf 1810525) (lf 765688908372852748) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 101715094446217) (lf 8043699236229295472668) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 945837291984273428) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642313) (lf 990873288056700948) (lf 66528037642313) (lf 66528037642313)) (lf 3359055))) (node (node (node (lf 106501) (lf 864780749122306076) (lf 106501) (lf 106501)) (node (lf 12953329809) (lf 123157785034796) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 1004418178912763974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130775) (lf 108857557303356) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000833945388945089052676) (lf 900799095143497744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 1008918479199895610) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668770955282) (lf 8117233999950018412552) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2023647)) (node (node (lf 10182728842672787832836) (lf 1008916277894905880) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 1004396184519131144) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 76972793757708) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 12550627475) (lf 15032746024) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 860288695038050342) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250187) (lf 828753597881057318) (lf 16846250187) (lf 16846250187)) (lf 3227993))) (node (node (node (lf 11208351879) (lf 105564055535660) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912193109426215) (lf 123159127375916) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1053962173263995018) (lf 122609103339594) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 113643491687329514818043960) (lf 111057654382666) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 918820095555379332) (lf 9150503874056812068880) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 32439284424723) (lf 8043699260418551283784) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400341) (lf 828737102253850632) (lf 16443400341) (lf 16443400341)) (lf 17249018049)) (node (node (lf 12147990677) (lf 918820090991149084) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136281) (lf 1098953083654496264) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 9002758786880050085908) (lf 843877) (lf 843877)) (lf 3162419)) (node (node (lf 85837127663780156267462668) (lf 123157516566568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248559289) (lf 91266445205542) (lf 17248559289) (lf 17248559289)) (node (lf 16040943823) (lf 909820588183748650) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 110511187370119) (lf 864793393975787578) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999399) (lf 9150566940944269787182) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832738445) (lf 1099000918718709842) (lf 14832738445) (lf 14832738445)) (lf 2056411)) (node (node (lf 7600842263877932630150) (lf 900803493189976088) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094074931) (lf 1008919579919499340) (lf 4094074931) (lf 4094074931)) (node (lf 9076798001593970114710) (lf 990866691792273416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 1253401) (lf 7379535384781250838556) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 122604942458892) (lf 136901614297241) (lf 136901614297241)) (node (lf 860261) (lf 828743702276407316) (lf 860261) (lf 860261)) (lf 3440961)) (node (node (lf 221207) (lf 927853678659469352) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 122607492530226) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679219) (lf 990889780730888242) (lf 7852679219) (lf 7852679219)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 734172511369134104) (lf 1335429) (lf 1335429)) (node (lf 2214830097) (lf 900818886352863276) (lf 2214830097) (lf 2214830097)) (node (lf 57730333810761) (lf 122609640030268) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007283) (lf 909828286778523704) (lf 2007283) (lf 2007283))) (node (node (lf 13624270987) (lf 6862891436130552741904) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 1008911881861595190) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388905489) (lf 630578718649188360) (lf 44535388905489) (lf 44535388905489)) (lf 909407)) (node (node (lf 10134659219) (lf 1008905282778464280) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1117015867520909402) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 801717703512834060) (lf 15101305051) (lf 15101305051)) (lf 3490077)) (node (node (lf 828750302635278484) (lf 1008923974744850460) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126004372998078634) (lf 122605479329812) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108807751488355205487820872) (lf 1098959680724336660) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260753))) (node (node (node (lf 1122437) (lf 1116982328255512604) (lf 1122437) (lf 1122437)) (node (lf 1400995) (lf 123158187737132) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 1004423676470984774) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781975) (lf 5906235452) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720907) (lf 1008901983706660880) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953444497) (lf 1008916280579260480) (lf 12953444497) (lf 12953444497)) (node (lf 14430134419) (lf 6567788562548890320904) (lf 14430134419) (lf 14430134419)) (lf 1827007)) (node (node (lf 86321931657363) (lf 8043744270026546003992) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 1004411577682149384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 891789699013197836) (lf 778331) (lf 778331)) (lf 3506473)) (node (node (lf 14698373275) (lf 900815587817930792) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1004411579695415334) (lf 516151) (lf 516151)) (node (lf 16175161549) (lf 91266444918822) (lf 16175161549) (lf 16175161549)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 136350381572140) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 123159932780588) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 14965997648) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956283577) (lf 6980042832) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154255887) (lf 9150566924451595370512) (lf 3154255887) (lf 3154255887)) (node (lf 102816619602099) (lf 8043708267617806041160) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007189) (lf 9002839845076273135624) (lf 2007189) (lf 2007189)) (lf 3162371)) (node (node (lf 3691175955) (lf 810733698323677212) (lf 3691175955) (lf 3691175955)) (node (lf 31339638497305) (lf 860278797688422412) (lf 31339638497305) (lf 31339638497305)) (node (lf 942183) (lf 9002776801278559600660) (lf 942183) (lf 942183)) (lf 3359031)) (node (node (lf 88521223348365) (lf 900825483422728232) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 1004411579963850794) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 93465468174378) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 123158725419080) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046766601) (lf 7527091336166825705524) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929432590) (lf 12818645080) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846250203)) (node (node (lf 10035389073414974177288) (lf 1116976278524985368) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094107701) (lf 1008926176989364300) (lf 4094107701) (lf 4094107701)) (node (lf 66526426767385) (lf 666609716033650700) (lf 66526426767385) (lf 66526426767385)) (lf 3375377)) (node (node (lf 48932092846101) (lf 7379562406379015110684) (lf 48932092846101) (lf 48932092846101)) (node (lf 136902151184537) (lf 1098955282677751820) (lf 136902151184537) (lf 136902151184537)) (node (lf 7986815079) (lf 81369229656084) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 1319067) (lf 123159127375912) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 122607492726834) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662547) (lf 1098976173398556722) (lf 16443662547) (lf 16443662547)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 837759151089598488) (lf 1204363) (lf 1204363)) (node (lf 4362346513) (lf 837769590141796396) (lf 4362346513) (lf 4362346513)) (node (lf 99135754527527676485877768) (lf 122610311200828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712114357) (lf 1098979471933440056) (lf 16712114357) (lf 16712114357))) (node (node (lf 7453250302387237781643) (lf 79167790317584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1008923976489680950) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396576851988690042896) (lf 8117197971152999383048) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105583)) (node (node (lf 12013723795) (lf 9150404799263056248856) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 12818645087) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 828739302619283468) (lf 14832853149) (lf 14832853149)) (lf 3178789)) (node (node (lf 1269787) (lf 98959536521256) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 122605479460884) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925227) (lf 6789203551122010554406) (lf 1925227) (lf 1925227)) (lf 3277139))) (node (node (node (lf 1105927) (lf 15033720872) (lf 1105927) (lf 1105927)) (node (lf 6778363945) (lf 963880277192015916) (lf 6778363945) (lf 6778363945)) (node (lf 120410282221707) (lf 1099000917913403462) (lf 120410282221707) (lf 120410282221707)) (node (lf 2039929) (lf 115454627168316) (lf 2039929) (lf 2039929))) (node (node (lf 112709673787525) (lf 1008908580776525840) (lf 112709673787525) (lf 112709673787525)) (node (lf 12886327440) (lf 1008919579114192960) (lf 12886327440) (lf 12886327440)) (node (lf 133605092909203) (lf 747672310840082440) (lf 133605092909203) (lf 133605092909203)) (lf 8658034753)) (node (node (lf 10537312403) (lf 9150566928849641881624) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 1004418174752014344) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 76972793921548) (lf 1827035) (lf 1827035)) (lf 3309867)) (node (node (lf 51131384569883) (lf 864790088797028392) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564855) (lf 122606687223846) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 91266445148198) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 819754099167117364) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035927981531652258) (lf 6715425586424339398702) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679563) (lf 115461539430482) (lf 1679563) (lf 1679563)) (node (lf 136905708437688) (lf 134148204068944) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731956871) (lf 7084252369413516525592) (lf 9731956871) (lf 9731956871)) (node (lf 133603213615283) (lf 9150548940839411433544) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215151126) (lf 990866690986704904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 12282175639) (lf 918820090991181852) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 891789698409218060) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 801722104512135188) (lf 1925351) (lf 1925351)) (lf 3522871)) (node (node (lf 8117288054694580748428) (lf 1116998268757737512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1679493) (lf 93464864423978) (lf 1679493) (lf 1679493)) (node (lf 1657386792662138960) (lf 7305739413381651562546) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3482023))) (node (node (node (lf 900803497552822404) (lf 981897979403911246) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32438747504683) (lf 7527136372163099492404) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 134148203995224) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056413)) (node (node (lf 9731956877) (lf 864774695634173976) (lf 9731956877) (lf 9731956877)) (node (lf 7852236853) (lf 8043744299713359953998) (lf 7852236853) (lf 7852236853)) (node (lf 104576584825608357357895706) (lf 6789149493632830849036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522833)) (node (node (lf 84628054252196339615170568) (lf 9150449837458353291292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1116998273120780440) (lf 1004396185324437524) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040911047) (lf 81370840268820) (lf 16040911047) (lf 16040911047)) (lf 3260743)) (node (node (lf 1826977) (lf 123159932780584) (lf 1826977) (lf 1826977)) (node (lf 127007486173319) (lf 1004411580903374904) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846315731) (lf 990889781536456754) (lf 16846315731) (lf 16846315731)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 89619861667856) (lf 155653) (lf 155653)) (node (lf 1237135) (lf 837765192095219756) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 1004423675531460664) (lf 1646665) (lf 1646665)) (node (lf 1675405039932162100) (lf 1098979471933276216) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 5033271307) (lf 131956429054064) (lf 5033271307) (lf 5033271307)) (node (lf 129204361715851) (lf 1008919578308886580) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523156041) (lf 134153237332072) (lf 44535523156041) (lf 44535523156041)) (lf 140754267570396)) (node (node (lf 720655664502898824) (lf 123155503218712) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025331) (lf 1080987069696573518) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 6789167508031340363788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293461)) (node (node (lf 101715094462601) (lf 8855337961075482624028) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 909808494965243924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108016365720617126) (lf 990873288056635412) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244363))) (node (node (node (lf 872488965) (lf 810737553593761820) (lf 872488965) (lf 872488965)) (node (lf 10805780625) (lf 900822184887795756) (lf 10805780625) (lf 10805780625)) (node (lf 58829174317131) (lf 1004413780866187334) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986667575) (lf 9003002001051137835064) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143965709) (lf 810727101253910544) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 7600923351756606799930) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 666607515668217864) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2056415)) (node (node (lf 7748434236364146507923) (lf 9150449835259330035736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 860278797419986952) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709890863261) (lf 76971183144972) (lf 123709890863261) (lf 123709890863261)) (lf 3326245)) (node (node (lf 10537361547) (lf 112155286667304) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 1004396186532397094) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925291) (lf 7748461264554416341030) (lf 1925291) (lf 1925291)) (lf 3539287))) (node (node (node (lf 10134560903) (lf 98966985670700) (lf 10134560903) (lf 10134560903)) (node (lf 1315106070263595012) (lf 123158993141804) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1053962173398221003) (lf 122609103208522) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500640313) (lf 108857557385286) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 918813498284261508) (lf 9150485859658302554128) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16107700368) (lf 1117015865776078912) (lf 16107700368) (lf 16107700368)) (node (lf 14832787605) (lf 765686710423339016) (lf 14832787605) (lf 14832787605)) (lf 2105537)) (node (node (lf 10268876933) (lf 810733698323644444) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 105012488110088) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 6567788569145960087572) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457327)) (node (node (lf 51131384569869) (lf 1080962874132037672) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 990896932522786854) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194343) (lf 828755795293700138) (lf 16175194343) (lf 16175194343)) (lf 3309923))) (node (node (node (lf 79791760605869320014209028) (lf 837769597188259894) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 2751782921) (lf 1008918478394589230) (lf 2751782921) (lf 2751782921)) (node (lf 1810637) (lf 115455701016658) (lf 1810637) (lf 1810637)) (lf 8255135803)) (node (node (lf 11745222791) (lf 810731499300388888) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 9150666034429723279432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 990866690986868744) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761)) (node (node (lf 14429642887) (lf 7084360458003596869660) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297269) (lf 1004418175020449804) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990819) (lf 828743700665794580) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 270363) (lf 123158724673576) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 1004411580500721714) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2105585) (lf 9002839868166017318962) (lf 2105585) (lf 2105585)) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 837759150552727568) (lf 1106053) (lf 1106053)) (node (lf 1826959) (lf 819754091852234796) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 122608834625596) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712114419) (lf 891813888269008952) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476770955) (lf 1008889889078575120) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 1117015864970772532) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523123217) (lf 6124949611188743929864) (lf 44535523123217) (lf 44535523123217)) (lf 1007735)) (node (node (lf 5570224147) (lf 6715425574329711493144) (lf 5570224147) (lf 5570224147)) (node (lf 1098979476296319124) (lf 1080987070233444438) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398229021) (lf 8117333081340843999244) (lf 51133398229021) (lf 51133398229021)) (lf 3522841)) (node (node (lf 101715631349897) (lf 1008918477186629660) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109979) (lf 1004418175557320724) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642281) (lf 81370840498196) (lf 66528037642281) (lf 66528037642281)) (lf 3490127))) (node (node (node (lf 172037) (lf 918823944650850332) (lf 172037) (lf 172037)) (node (lf 15100813457) (lf 900825483422728236) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 108858027212870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 108858631045180) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017446539126980612) (lf 918813493921415184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1008923976758116410) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020456222074355730) (lf 666607518621007880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2023615)) (node (node (lf 10182836929063844724740) (lf 9150485864056349065240) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 74773166522376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 1098955282677465100) (lf 1810589) (lf 1810589)) (lf 3375401)) (node (node (lf 14698111123) (lf 131948911886376) (lf 14698111123) (lf 14698111123)) (node (lf 11658630518499585720364) (lf 1004403883113906214) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16846250155) (lf 9002839861568947552294) (lf 16846250155) (lf 16846250155)) (lf 3277145))) (node (node (node (lf 13355835527) (lf 117658683621420) (lf 13355835527) (lf 13355835527)) (node (lf 10847144907794660253702) (lf 1080977167783411756) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1053962173398212746) (lf 1098989367538212938) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 113643749955258445145505848) (lf 111057654448202) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 1008919575892967440) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 1008918480139419720) (lf 63225878470707) (lf 63225878470707)) (node (lf 2007261) (lf 828737103596027912) (lf 2007261) (lf 2007261)) (lf 17248952545)) (node (node (lf 6641530511650192507012) (lf 123155771621404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 1099000913752653832) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 6789167512429386874900) (lf 876645) (lf 876645)) (lf 3227955)) (node (node (lf 85837127663781805736230924) (lf 1116992771199516712) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 1098983323579875366) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 93463857561642) (lf 16040943791) (lf 16040943791)) (lf 3260777))) (node (node (node (lf 84122371432581) (lf 123157785894970) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 1117015864568119342) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 120959097602136) (lf 1695823) (lf 1695823)) (lf 2056379)) (node (node (lf 1187857) (lf 918817891967893528) (lf 1187857) (lf 1187857)) (node (lf 3557187605) (lf 8043744298613848326220) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882121) (lf 1098953083654569992) (lf 66526426882121) (lf 66526426882121)) (lf 3178765)) (node (node (lf 13745439023113) (lf 7527109337371195686940) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 990868890211549196) (lf 106115288703129) (lf 106115288703129)) (node (lf 958565) (lf 9002839851673342902292) (lf 958565) (lf 958565)) (lf 3473729)) (node (node (lf 221199) (lf 123158993141800) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 1004418177570586674) (lf 118211393167559) (lf 118211393167559)) (node (lf 7718199347) (lf 1098976173398392882) (lf 7718199347) (lf 7718199347)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 89620398571544) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 918833285130780716) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852041) (lf 12818513980) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662517) (lf 9002920936257845018680) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476885643) (lf 7379400270195359711248) (lf 11476885643) (lf 11476885643)) (node (lf 4094009357) (lf 9150449851752004452406) (lf 4094009357) (lf 4094009357)) (node (lf 62127843418129) (lf 7305541231908302716936) (lf 62127843418129) (lf 62127843418129)) (lf 115457138689183988937637950)) (node (node (lf 10403094675) (lf 7084369463003828371480) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 9150666044325327929434) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853197) (lf 828739301277106188) (lf 14832853197) (lf 14832853197)) (lf 3440927)) (node (node (lf 828746454143238280) (lf 1080987066341130268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998078618) (lf 990873288258060308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807456308923179341512744) (lf 6789167522324991524902) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 10939105320) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 1116998268757737516) (lf 1466531) (lf 1466531)) (node (lf 129206509478091) (lf 108858631249990) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781943) (lf 120952453726268) (lf 16577781943) (lf 16577781943))) (node (node (lf 112709673787531) (lf 7527082309176361648144) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174817455) (lf 9150485886046581620800) (lf 16174817455) (lf 16174817455)) (node (lf 16309248211) (lf 6789149491433807593480) (lf 16309248211) (lf 16309248211)) (lf 9445859000902036996286)) (node (node (lf 99516071190675) (lf 1008923974476415000) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 1004413776705437704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 945832893065330700) (lf 778327) (lf 778327)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 123156979630120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 909832139229970470) (lf 516143) (lf 516143)) (node (lf 1925325) (lf 91265371340838) (lf 1925325) (lf 1925325)) (lf 3178845))) (node (node (node (lf 1122313) (lf 837765199141748782) (lf 1122313) (lf 1122313)) (node (lf 127005338427527) (lf 131956428636204) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688525) (lf 122610311200848) (lf 51132458688525) (lf 51132458688525)) (node (lf 140754200477940) (lf 134148203937872) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5301739535) (lf 1080987065535823888) (lf 5301739535) (lf 5301739535)) (node (lf 100617462112403) (lf 1008919579651063880) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184259220) (lf 891787497708158984) (lf 134155184259220) (lf 134155184259220)) (lf 3187075)) (node (node (lf 5838921751) (lf 837755296490553372) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119913) (lf 1004393985764278284) (lf 66524279119913) (lf 66524279119913)) (node (lf 843843) (lf 801722101559345172) (lf 843843) (lf 843843)) (lf 3424567)) (node (node (lf 121506840682637) (lf 918839882200645672) (lf 121506840682637) (lf 121506840682637)) (node (lf 1679561) (lf 1004413778987139114) (lf 1679561) (lf 1679561)) (node (lf 8855513644349823500462) (lf 1098971775351881770) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473))) (node (node (node (lf 684626317392527492) (lf 963882481382768716) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999369) (lf 1008906384169156660) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 6980100184) (lf 131405532717255) (lf 131405532717255)) (lf 16846250171)) (node (node (lf 10035389081661512728588) (lf 783709901133545496) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825639445) (lf 9150566957436944203852) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248486510664) (lf 666609716570521612) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3440913)) (node (node (lf 48932092846089) (lf 7527136358968959959068) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992472) (lf 1099000914021089292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7047274567) (lf 945837291111677972) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 1319063) (lf 1117005965339246632) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 1098976173398679602) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443662515) (lf 990889780731117618) (lf 16443662515) (lf 16443662515)) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 123156242300952) (lf 1335435) (lf 1335435)) (node (lf 10805813401) (lf 927841584031383596) (lf 10805813401) (lf 10805813401)) (node (lf 13490512009) (lf 12818645052) (lf 13490512009) (lf 13490512009)) (node (lf 2007221) (lf 990893079266000952) (lf 2007221) (lf 2007221))) (node (node (lf 1155085) (lf 900799095143464976) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1080987068085960758) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716465226540187664) (lf 630578721601978376) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2105567)) (node (node (lf 14161207443) (lf 1008908581313396760) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 630578720997998600) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305037) (lf 828739303156154380) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 3959660571) (lf 100059182366760) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 1098983322371915796) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 828753594928267302) (lf 7181262891) (lf 7181262891)) (lf 3293523))) (node (node (node (lf 2617319431) (lf 15032934440) (lf 2617319431) (lf 2617319431)) (node (lf 1315079681447624708) (lf 123158724673580) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 129207314800843) (lf 122609103142986) (lf 129207314800843) (lf 129207314800843)) (node (lf 70926621122665) (lf 120952453791804) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 112710479126669) (lf 1008911879311458320) (lf 112710479126669) (lf 112710479126669)) (node (lf 16107700398) (lf 1008923977160769600) (lf 16107700398) (lf 16107700398)) (node (lf 133605361344659) (lf 8117315064743311228936) (lf 133605361344659) (lf 133605361344659)) (lf 8657969217)) (node (node (lf 12147925139) (lf 1080987066072694808) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813337) (lf 74773166751752) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 1098955282677628940) (lf 1827031) (lf 1827031)) (lf 3391789)) (node (node (lf 51129505521685) (lf 900818886352863272) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564847) (lf 945860936248999974) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 990883184466690086) (lf 7584211023) (lf 7584211023)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 837768497676632116) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 7527082325669036064814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 115455096979538) (lf 13758980237) (lf 13758980237)) (node (lf 140754200477880) (lf 115455700959314) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11745239183) (lf 7379400274593406222360) (lf 11745239183) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 1008926176720928840) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215052822) (lf 74773770502152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3285391)) (node (node (lf 14429659287) (lf 927827290380140572) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023577) (lf 1004411577950584844) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887)) (lf 3359035)) (node (node (lf 990879889489084564) (lf 918844280247222312) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13691846788) (lf 122606955724842) (lf 13691846788) (lf 13691846788)) (node (lf 1657395039200723024) (lf 7453313365971596410930) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3539313))) (node (node (node (lf 900803498022609030) (lf 123159128072270) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 58827026571307) (lf 1008911881727377460) (lf 58827026571307) (lf 58827026571307)) (node (lf 999912930287337614) (lf 134155384815704) (lf 999912930287337614) (lf 999912930287337614)) (lf 2105589)) (node (node (lf 9731956873) (lf 900803493190008856) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299797) (lf 1008923978100293710) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 747674507984289804) (lf 121510733439179) (lf 121510733439179)) (lf 3178773)) (node (node (lf 84628054252200188107210760) (lf 7527172387765978988572) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1116998273120764056) (lf 1004400583371014164) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 16040911015) (lf 1098959680723976212) (lf 16040911015) (lf 16040911015)) (lf 3342663)) (node (node (lf 1269911) (lf 1117012562409111592) (lf 1269911) (lf 1269911)) (node (lf 963883583378350214) (lf 1004418177973239864) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846315699) (lf 1098976173398753330) (lf 16846315699) (lf 16846315699)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 89619861700624) (lf 155655) (lf 155655)) (node (lf 1564823) (lf 900815587817930796) (lf 1564823) (lf 1564823)) (node (lf 48933703852103) (lf 105015709335608) (lf 48933703852103) (lf 48933703852103)) (node (lf 13724918087124272316468) (lf 891813886658396216) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5033517067) (lf 136354475565176) (lf 5033517067) (lf 5033517067)) (node (lf 837765199679471754) (lf 1008923976355463220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434573) (lf 134148204068959) (lf 62127843434573) (lf 62127843434573)) (lf 1056887)) (node (node (lf 1204243) (lf 1080947480969183256) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 1117015866715603022) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 765688906493804556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375385)) (node (node (lf 88520954912905) (lf 9150485866255372320796) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 1004413777510744084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500755017) (lf 81370840432660) (lf 66527500755017) (lf 66527500755017)) (lf 3260747))) (node (node (node (lf 73733) (lf 819744752848519196) (lf 73733) (lf 73733)) (node (lf 12953329817) (lf 918836583665713196) (lf 12953329817) (lf 12953329817)) (node (lf 58829979623499) (lf 122608834707526) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130803) (lf 1098979471933636664) (lf 16712130803) (lf 16712130803))) (node (node (lf 42334217707533) (lf 837748699420786704) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452175) (lf 1008911882130030650) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 666607517010395144) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2056383)) (node (node (lf 1220629) (lf 7527172385566955733016) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 747672311309844488) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 76971720015884) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 12550643867) (lf 113254932512808) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 860285396503117862) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943819) (lf 828753596807315494) (lf 16040943819) (lf 16040943819)) (lf 3178841))) (node (node (node (lf 11208302727) (lf 100066497314860) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 1080976068271767596) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 990902975072010314) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 113643749955258445950943288) (lf 108858631192646) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 918820095555379338) (lf 7600977371862391160848) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1466419) (lf 9150666030031676768320) (lf 1466419) (lf 1466419)) (node (lf 2007251) (lf 801715507442368520) (lf 2007251) (lf 2007251)) (lf 17249018097)) (node (node (lf 12147957909) (lf 837755296490520604) (lf 12147957909) (lf 12147957909)) (node (lf 31339772715033) (lf 74773770788872) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564941984) (lf 6789149498030877360148) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506479)) (node (node (lf 85835946946058649289785356) (lf 864791188308672552) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 1004423674323501094) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194319) (lf 828755795830571050) (lf 16175194319) (lf 16175194319)) (lf 3342691))) (node (node (node (lf 84122371432583) (lf 123157517459510) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046766631) (lf 1008919577906233390) (lf 7046766631) (lf 7046766631)) (node (lf 14832738445) (lf 122609640210514) (lf 14832738445) (lf 14832738445)) (lf 2056435)) (node (node (lf 13892706439) (lf 819738698689347608) (lf 13892706439) (lf 13892706439)) (node (lf 1482805) (lf 7896134317226884448332) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 74773770665992) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529)) (node (node (lf 14429905047) (lf 1008905283046899740) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719513) (lf 105012756414476) (lf 106115288719513) (lf 106115288719513)) (node (lf 133056612319394) (lf 828743701202665492) (lf 133056612319394) (lf 133056612319394)) (lf 3375425)) (node (node (lf 270359) (lf 1080973869248479272) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 1004413779524010034) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990771) (lf 97861904072754) (lf 1990771) (lf 1990771)) (lf 3342709)))) (node (node (node (node (lf 1138821) (lf 918823943845543952) (lf 1138821) (lf 1138821)) (node (lf 8191210140627507527822) (lf 837768490630152236) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166964745) (lf 122609103093820) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712114419) (lf 9002902921859335503928) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624254603) (lf 702640709391581200) (lf 13624254603) (lf 13624254603)) (node (lf 4094009387) (lf 1008908583326662710) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434513) (lf 6272523563778688778248) (lf 62127843434513) (lf 62127843434513)) (lf 974959)) (node (node (lf 5570256915) (lf 7084360455804573614104) (lf 5570256915) (lf 5570256915)) (node (lf 134152566751380) (lf 1117015867252473942) (lf 134152566751380) (lf 134152566751380)) (node (lf 191321265094732) (lf 765688909446594572) (lf 191321265094732) (lf 191321265094732)) (lf 3440925)) (node (node (lf 6789122479188201341064) (lf 8043708243428550230044) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 105013293285396) (lf 138001260044443) (lf 138001260044443)) (node (lf 62129453998121) (lf 1098959680724205588) (lf 62129453998121) (lf 62129453998121)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 123156242333724) (lf 9463472261) (lf 9463472261)) (node (lf 15101075617) (lf 918839882200645676) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233316286277107722) (lf 122608834773062) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880279) (lf 111056043720764) (lf 16577880279) (lf 16577880279))) (node (node (lf 81000834017453136398098442) (lf 123154966347792) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403384971407) (lf 1008926175781404730) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698602707) (lf 9002677715489687502856) (lf 14698602707) (lf 14698602707)) (lf 1958111)) (node (node (lf 10182836931262867980292) (lf 1008918476918194200) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 122604673794056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 891789697402585100) (lf 14832738461) (lf 14832738461)) (lf 3424553)) (node (node (lf 12550627467) (lf 136347495268392) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 105014501015590) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 91264834306086) (lf 15772246187) (lf 15772246187)) (lf 3293529))) (node (node (node (lf 11208417415) (lf 119857706909740) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192706764806) (lf 123159664312364) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1679437) (lf 1099000918181838922) (lf 1679437) (lf 1679437)) (node (lf 113643749955257345633878072) (lf 115454627168336) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1140973579) (lf 1008923973939544080) (lf 1140973579) (lf 1140973579)) (node (lf 11289920813158069854226) (lf 9150503904843137646664) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810581) (lf 828737104132898824) (lf 1810581) (lf 1810581)) (lf 17248952513)) (node (node (lf 3691192343) (lf 1080949679992406044) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 666609717040283660) (lf 35737953542169) (lf 35737953542169)) (node (lf 942181) (lf 765693304540315668) (lf 942181) (lf 942181)) (lf 3309875)) (node (node (lf 86322065875085) (lf 900822184887795752) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 1099000915765919782) (lf 581699) (lf 581699)) (node (lf 16040911055) (lf 93464394432554) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 110510650499205) (lf 1116994973108994106) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825541129) (lf 6863008549512073887796) (lf 3825541129) (lf 3825541129)) (node (lf 44535523139655) (lf 120952655151192) (lf 44535523139655) (lf 44535523139655)) (lf 16846315739)) (node (node (lf 44531361882121) (lf 123155503185944) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852171315) (lf 1008923977966075980) (lf 7852171315) (lf 7852171315)) (node (lf 48934106505241) (lf 6789068428839538032652) (lf 48934106505241) (lf 48934106505241)) (lf 3244301)) (node (node (lf 18143619751945) (lf 7600896313666168111132) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184565) (lf 1004423672578670604) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 891794094777925652) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 188431) (lf 1080976068271767592) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 105015306551346) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577896691) (lf 97862441107506) (lf 16577896691) (lf 16577896691)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 810737553325326360) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 123157382332460) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874249) (lf 6376063036) (lf 57729796874249) (lf 57729796874249)) (node (lf 2040053) (lf 101160975990840) (lf 2040053) (lf 2040053))) (node (node (lf 13624369291) (lf 7895909104260166680592) (lf 13624369291) (lf 13624369291)) (node (lf 1351112876580225036) (lf 1008916279908171830) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 62127843385361) (lf 630578719991365640) (lf 62127843385361) (lf 62127843385361)) (lf 2105595)) (node (node (lf 12013707411) (lf 7379517368183718068248) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1117024664016584816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810651) (lf 7305739392490930634764) (lf 1810651) (lf 1810651)) (lf 3490079)) (node (node (lf 828750302635278472) (lf 1117015863360159772) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004372998013082) (lf 1004423673115541524) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108807751456828358694338600) (lf 765703200144965670) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195219))) (node (node (node (lf 1155205) (lf 95668450738216) (lf 1155205) (lf 1155205)) (node (lf 3557138473) (lf 918844280247222316) (lf 3557138473) (lf 3557138473)) (node (lf 113813212455051) (lf 122608834904134) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577650871) (lf 6979977276) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 1008905282241593360) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174669969) (lf 1008918479602548800) (lf 16174669969) (lf 16174669969)) (node (lf 14698569875) (lf 747672308961034248) (lf 14698569875) (lf 14698569875)) (lf 2105473)) (node (node (lf 10268876947) (lf 9150548914451132366872) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 122604673957896) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 76971720179724) (lf 778319) (lf 778319)) (lf 3195179)) (node (node (lf 1286173) (lf 819754091852234792) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 1004413778718703654) (lf 1581247) (lf 1581247)) (node (lf 1974477) (lf 990883183661285414) (lf 1974477) (lf 1974477)) (lf 3244381))) (node (node (node (lf 40133315338247) (lf 864786796906020910) (lf 40133315338247) (lf 40133315338247)) (node (lf 127005875298439) (lf 136354475212844) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132727140365) (lf 14966128720) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153058410315284664) (lf 120953259130960) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301985295) (lf 1117015862554853392) (lf 5301985295) (lf 5301985295)) (node (lf 133602945179827) (lf 8043744296414825070664) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 74772159889416) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 10268893331) (lf 864776894657429532) (lf 10268893331) (lf 10268893331)) (node (lf 66524279119897) (lf 1004400582834143244) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 801722102901522452) (lf 942187) (lf 942187)) (lf 3473719)) (node (node (lf 121506572181645) (lf 123158187737128) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758963845) (lf 122606955659306) (lf 13758963845) (lf 13758963845)) (node (lf 1974385) (lf 93465468338218) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 7379382255801213173892) (lf 981896879892283468) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940896786378440712) (lf 7084387492795500675124) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 113813078204559) (lf 14966128728) (lf 113813078204559) (lf 113813078204559)) (lf 16846119099)) (node (node (lf 10035389081661512728584) (lf 810731499300421656) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852204085) (lf 1080987069562355788) (lf 7852204085) (lf 7852204085)) (node (lf 1549287205854838808) (lf 9002677717688710758412) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3457297)) (node (node (lf 84626873552489231146975240) (lf 7600923335263932383260) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116998273120780468) (lf 860278798225293332) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7047274535) (lf 81369766526996) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 1319055) (lf 123159664312360) (lf 1319055) (lf 1319055)) (node (lf 127007083520135) (lf 105015708975160) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577880275) (lf 97863514914866) (lf 16577880275) (lf 16577880275)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 1116982327987077144) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 123157516566572) (lf 10805813393) (lf 10805813393)) (node (lf 13490503816) (lf 134148203995196) (lf 13490503816) (lf 13490503816)) (node (lf 2023543) (lf 101162049798200) (lf 2023543) (lf 2023543))) (node (node (lf 24740152582155) (lf 918813493921382416) (lf 24740152582155) (lf 24740152582155)) (node (lf 11142328850567594852390) (lf 1117015865104990262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 6124985639985762959368) (lf 1728595) (lf 1728595)) (lf 2105535)) (node (node (lf 12013756563) (lf 7379562404179991855128) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 1004379691844468744) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843421) (lf 828739304229896204) (lf 1843421) (lf 1843421)) (lf 3227941)) (node (node (lf 6107144219) (lf 102258474057768) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504365) (lf 1098959680724262932) (lf 33539064504365) (lf 33539064504365)) (node (lf 1958123) (lf 7305739406784581795878) (lf 1958123) (lf 1958123)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 136350381572136) (lf 4764803079) (lf 4764803079)) (node (lf 1315106070263595048) (lf 1080973869248479276) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 120410416439435) (lf 945866978798223434) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306077785) (lf 6980042812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 112710479093893) (lf 7527172381168909221904) (lf 112710479093893) (lf 112710479093893)) (node (lf 16107552912) (lf 1008926176184057920) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970954113170) (lf 747672311913824264) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2105593)) (node (node (lf 86321931657349) (lf 1117015863091724312) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136309) (lf 122604674023432) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 990868890010189836) (lf 1827023) (lf 1827023)) (lf 3457325)) (node (node (lf 33537050976269) (lf 918833285130780712) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 1004418176765280294) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 1098969576328986662) (lf 7584210991) (lf 7584210991)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 963869287243235380) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 1008905284254859310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738507) (lf 122609640079442) (lf 14832738507) (lf 14832738507)) (node (lf 140754200461496) (lf 990907373722501202) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 13892722831) (lf 1008892088638734360) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 9150566955237920948296) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 1098953083654209544) (lf 135804116164807) (lf 135804116164807)) (lf 3293443)) (node (node (lf 12282159251) (lf 981870486713892892) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 1004413776973873164) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 828743699323617300) (lf 1892515) (lf 1892515)) (lf 3440955)) (node (node (lf 990879889489084556) (lf 927851479636181032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 1004423674591936554) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323209296) (lf 828760193340211250) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3178869))) (node (node (node (lf 900803498022609028) (lf 123159664943190) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10994736874783114616842) (lf 1008916279773954100) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1071978770998050958) (lf 122610311299164) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 17248985309)) (node (node (lf 9731940489) (lf 918817891967926296) (lf 9731940489) (lf 9731940489)) (node (lf 7852171285) (lf 9150548944137946316878) (lf 7852171285) (lf 7852171285)) (node (lf 138003407855819) (lf 747674509326467084) (lf 138003407855819) (lf 138003407855819)) (lf 3195157)) (node (node (lf 84628054252200188107194376) (lf 7600959364060951412764) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064487979) (lf 122605479100436) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781959) (lf 9002902902068126203924) (lf 16577781959) (lf 16577781959)) (lf 3490121)) (node (node (lf 1269903) (lf 131956428636200) (lf 1269903) (lf 1269903)) (node (lf 1035941177416278150) (lf 105015709204536) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16309182643) (lf 101160438956088) (lf 16309182643) (lf 16309182643)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p27988 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4a3e2c7d30fc51ee63e987b88f5b1f4c3d647b78fd21eda3c8c7e90f211e163f487848ddf1fa437747a98ff21ea23dfc7f70f7d1b4e3fb86d28f2b1fdc3ca469590021a523e1c7ff0d2915663e185588f831f042ac47bf8f7e156238cc7c70ab11c5e3e2855883e31c5c0f847158e3207c236fc71503e1002e36f800a8db71b6c00546d78dae002a369c6d300150e261d88388870b0ec41c2438787620e1a26dc53509b5137629a84dc88e714dc2394e69892239a2215c3d1085510be1e8842e88530f4421444ab87a612aa797c2331e5d3ca629d8f2899b70ee466d4e938a763a4a2a4c5390a913c3e1db8f0e8a8b14e42a24f1584623c5277bc53d1ded3c461dc8f109e0b02f47824f3586da3a0a779c59d1de53b762ff8edc9d7f088c75f4eb5879e3ad2762c53b1d893a361dc8e8c9cf7146c73d42b1877a0ac2143c233050d0a2e119828a851308cc14445018a76140273ac2351ce911f629f847c88f714fc23d44818a7e1202197c3bb065d0cce1dd8332866b0eec19a439387720e4a1c8c3b90721097e118825e84b708c412d426184620982146c23305190b7611a82dc85c308d4170425984620962275c53d09d513a629e84e889cf14f4273432d87760cb2198c3bb06610b9611a82e485bf08d416f42e3846a0b8a271c53d09c5139629e84e4879b0edc1e645098a761422282c53b0a09140e29d85028a0f14ec28345438a72150a2a0c5390a81151e29c85469dff08cc77f4e9d8a7a3a720f1c23503c53a8e1dd8ea28e131fbc3844f338286064212ec58304b91cbe3f7872e9e3b057478e81908eab1fbc3aa4f318096083a797c2a701220a2a796c7050fc93cae2d885669e5306c47494f2780a6160c2014f25846a19b433382e4952303940708020922f2a4448b88eb0686272248bc359122d2a4648f8a91068e274a791c15d1e3d3c860d880d9041d336e336839299570eec0ad832c8fdb1fbc3f64c9b993632ac474834511cd32ae1ae834b138d326e1af834906b62452645ccdb1936070c0e28c8a993732ac0df8c9a99b7329464981c119b52a56023803100e9246e54a891a9e3f14f431983f309d13c7629e8e771e2a18cc274439587720e5278dc04700e915161148544952b2a541ac834313992a564ed83471529246e48d88f30682249278ccf131e293c5e00b80749e2b011c12f4f138b0215f435a4f118cda0e52787c6c50799245e48b8341123d3c362ba803f1e17165c0318f098f9e1ba63dd86e89e0f08940cb4e83876e089c1e647419d061d02782c21f0a5e3c021cbc3b9072d3c0e1dc866d072d3c060d381de9dff16bc04c828c946f17442e685668a931b342a4497d917e25f40518a369dfb13cc56c4efb89e213bc5714ef98d421a5c32e4ef782ba139a370c3d10b3a1b847794ef583e607f40c84ef3810e0a02778c1f303fa065a777ce9902591c163dd87049cef160c73b4eed876e1b4411783cc9dd71b442a34ee98bd6042409682cf0e961bf2773c0cb0d7e1ad2772c53f0a7a100a770c6d11dc13b8e158809301d211223a5c7f70e953b8629c822f0a913b7e112819981be04120cac19503ea066276ec123097d0c5e1d983169db70134074840284bb08c402982ad04b93b6604784469daf06a40d284469dab1d9c769c7fd0e813b460fc820b02093b3e1138ecd82ba065a760c6231d81032e33486670acd031e063800f01953b2e118825c9d93023c2244e77846239da23fc53f01d211fa763c08f08953b1633784b50a093b0e2d185b89d830ecc12485bf054607bc18c467582b6089c1b381968b870ee433a85c30d693afe29c85210a893af629d83b90cee1ad275dc03907b93ae630b868483c717fc09182e083c307840f981e29d6f15ac1214eb58af201041f54eb384ca0904758c0611d5f1c74373c7f90dcd197e33686b48cb7197c34c865a9d5b09cc6674eab8f421ff43834ea984e60902753c02f01fe0312752c2fb051e091236ec6dd0fc61822751c63702ce0cc20c3c1870302083a750c10b025d3a7e2b682ff04893a7631b816709cd3a6e0978e998e421c0e3e987028f031e043fb86ec9d2f00dc1ee4e958766053c31183190c9a1d4c3fe87ea9d2719ac282407f811a030203ec07f001a01f2748c5390a910626748818902993a46743820f03060532747c5af01321122746c67507253a2e04682a505153a260a6801b1d0e04040604e87822a044c1074e8589c218e23e5c74b0fee1f7a393c7cb0e4d11fe2e9847e890714fc2e984829ce308d41838e70831f056c1b1818e8e5714fc23f46e38dc61caa741c7fd0fa91dd63fb87808dab1b543ba47cb8fee1f2239ac7f70e691e0e39d87828f37057410747898dba1e6a3bbc57507d11b6636c87ca8e771b643bb46e1885a1b8439d47298ff21ca2370c6e10f111cde39487f90e6d1d363fb87268e731d343f487388def1f6c37b4e8182c205940104e7f82c6057c0104e7d82b2055c0104e7b8cd606a42824e7981a603da73bc05304bd0f161d783c49ceb0c0c08b82e09ce739cc1a88339069a2732739ce73152a0cec4ed4e73867e0d544e34e71822e17d41704e6f83ea07f40ef4e6d834a06a42254e6b83ee07fc0ef4de59bca39ac17b82e91bd937961798de49cd739ac6f2c2fb05d63792735cdd905de3812734c48b15d5399e249848511993996248848715a9) (q (ReplayFast.packedGroup 6 0x1b7636e87209ddf3bbc12250338c7e181a592c273164940b630e8064974f17ac8168ba6a0630ee41dd81230bfe0b92817c03307b940b61dc83bb0bce17a41728123177940ae38f80ac8e7311a41ee42d180060014140873905a1408e1dc83bd204540a61dc83bd1ee1409e2fa82de8e3f1bbc38f50258c7e2a32811c08d050d407e2088575007e0faa80ec02d025a3a64121501b89a62f325d7c5ed022212a252dc1730259283652d824280cb28345d3901b00c929be1228a5b8c0e1f143904a0d80ca0bac5d7406587760ef40328a5b077229bc506827b1ee22e8a2ccd01f06ed0196032856b179101961dd83b720460dd4032818b16ee1664016816b203a04b43818721048a01941de83b7057603fc5a98bab852a2eba2ccc3b90776041c08482dd174d01965928bc9004e2f041dd83b720460dd40b58bab0c7640741de856b083209cc75b87230e3a1ba436c80650b3203b42eb82c2a0472eac34f86ad0cb2185c5d55021a0420d041a3890ea04323941a189ba975740741dd83b7151a0ddc5d58345069226ea80fc69f0d5a195280ed01b174e0eec1db82e905de2eac5e6861706ed406e1dc83bb05be3f1c2fa8b7705fe2f3280cc3bb077a405e023825889b713c426d501595c22b5424788c2a02712ec2754f7f8bfa3dfa808cd6505fe386a807c02d047940363668f18a017184c51b500983ee1caa803c1fd0a113e0606b8f80a00b05740c85003817a400610f81de9fff06cc33b85049ffb1afc30b86589ff7036406d80209ff306940d18ff780da019c0104f379e6e0eba117c22f0fb13fd631a83348c4b1b2474841558c4a055418c44db82a2188426d4ff3858e18041874ff19cfe008416a83309fdf3bf449f892b09da24d277ecefb1dfa2c3a7f6ca57147a13cc4824cf58386071467a45df8b1a177a7f5c16709d53fa60d181d8823b048408e820e9fcf12bc2714fe5834e07627f1c8d709122c1a7f0c3b9034e083a7c9c0e70b8e3e4a7efc5d301d212027dfc1551f7d3f761738fc71bc93f6e26986849fb302347ebc5a505153f560d38f109fa707fc79783969fa304dc0a280209f9f00bc0604fcd895e139a7e5c03d049d3f260d1813b03b53f1e08b82dc9f8b059c2744fc382ba13a221dc43b1f8312bc35085049ed7069c0ee4e798a5607f40ac81571e8a3dac73c4fbf8c4a0c5a21dc4af0a06139c21d8e809f7b10ec0d885069f7710cc7db4fb19f6205f27dcc1ad041d3ede34b869b1f6b141c7d9c1ff0e553ec638486de9f5f07fc28347c18db21f027d6c1e11cd6077c082803100d23e2a7b2cf65075d3eae0188e9f00413ea60c580311f4f3a7c03a4fa58e121dac1d74fa18afe1002546cfa1151a3e8e36185409f43147c5464f9f8d9a15027cece77083d3e6e11786d11e7d3e661168f749f2f335c1398e369f2b08b42a14f9387e212027c8c5b705890f166738267197107261e281c90e261dba7c7c21f00da00840d1813303b13e362fc86389f17068c0d280209f13069c7814f87843a050c77a81d89f0b068c09d81dc88e31e2c2384f838c5e1ad27c0c5c108e13dfe2fc86b4854317041504f7d84423c027bdc5971ef31b6438e4f778a0a1a842734f758d863a427b9ce9303c63c427b8c5a505111e6e29e879a9eb7086c0538f5a9edf04fc09980209edb12dc0104f6b817e05240ed4f698d863d027b3c1ff1d2513ee332842309f53d96385817c9ec739fc1994f618cee14227afc62502aa13727aec15b06613d6e1e28f3701e93d660d08665070d3d5e0fb820503213d560ad83329ea7011c7654f518d9a3c327a7c15102f93d360d485069e97017407b45258a4a088e11185429e9307fc0824521844614842a14f478a4615027a2c21d0286076a0f6c1ed1e870a441c34f41845a3cfe28e85468bc31aa427445db8bc21a242ed4f3d842a3cee35e83c49e7309ec1504f378df21dba799c47f057d3c8604780c89e3b1dc43ee4f19845a151a786c22d1d211c2e385876e9dd73a7c03c45df8b7a177a760c5c105451bee07b86fb0bbd3ae623580c69d6708a47484ea5812202643954e9f80860114107471780161c5a37dc6fb0fb93a562e384809d17005403a4e89843a3cca73cc0b70041326e1f684e89237035407b4801824617fc17147ff806a3a223fec2311e391fee2088f0c8ff308c478c47f786923b023f7c0271d651fa61a58e948fc714ec79046e1810e1b823edcc9b12351f6629c8eea8eef0f3c3bb47d3805a3a7a3dec56d1d491eee31486548f1b1afc75c43c784663a2a1d7c3af078d0a861da82a088630f442184773843639e21f2c3cf07c90fae1e783ea86330ecc18c42a3876a0a8a14ec3b5053910b61e8842c862b0ecc18a429f876a0a7a1e1c3af07850f061d783c089530f4c25443e7879e0f9a1f4c3cf07d112961e984a4895b0f4c25644a787a6129a27dc53309f511c629b84708e2b1dcc38a47718ee61dc23adc7730eb51d263b987488e1b1dcc38646fb8ee61bea0f8c7bd03e11c4e3de87128eff1ef43c646f98f7a1be23b2c7bd0efd1c2e3de870a8e4b1d9439246eb8eca1baa005c7bb00151ebe3dd87ae8de31eec378479d8f761e723e3c7db0fb11d163ed87448e7f1f6c39f47318fb61cc23a8c7ef0ea11e8e3f787a28f671fec3d9473d8ff61cf23d0c7fd0f411e2e3fe878a8ebb1ff43ae47538ffa) (ReplayFast.packedGroup 6 0x14f40fd8c57020a03bc36e50c3885e133c63b817117354306296898ca17b117c66f50bb885e1a7429c86ab0a7631dc32a8b13215714e429e853b09e22c22825c0491dc91c668258718a14314f429f90c2885f42ac850820903f610bc5b890bb08d23a5c26384d318ce31dc0c884d9217942ee860842f16e242c462590ab041214e40fd853f218a3a5c85d8191083a315c61b90c788a211bc57550bba162312c85084c918ce13e485d845118ad4316217846916e110be21790ab2142082429e81fb0a7e131c2698c6718ee064426c8c372187012420e83fc885f10bc860cc7f099e130463390ab214208240fd846518ee064426c902f217b107461b442f885e00a485e8b9a885f322485e842ea17f17ac1778608a17b42c462584552142132463384f921771a7429c86ab0a7631dc32a8af3162642e61ea84ed15b910be8588c4b0a7a14ec5cd81c10ada0bfc217813118ce1c1476e87e517e617ac30450b78a76151a85ac53b0a7e02642d7844ca16717d417150b188b6337a857c015018142ae8578cdf189642ac34185390a7e42c48598423126142ce29c853b127142c68508bab8d3a14e43558bab18ed42be29490aaa15b14f429d8edca15742a429c8913120a08dc47750a98d4a1a74853c61d0d093cb608485eb0ada00b40968f2d0c11429666f8c4a8543035c150509d8a7a14ec29c8b090a7e2bf45778ed92139428685285b72141429629c853d15de14e429e853f15fa337c62585390a7a14ec2118b08a14714e429e88cf0a7214f429f8afd09122bba850d0a1214614e429e853f15fa2bbc2438c56a14714e429e8b0ca143315c29c853d0a7e2bf4586848b213f0f5456c509d8846312a84cc5390a7a426484dc4ed13ed426663b8b3f082e314a77ec63b0a7214f477e50978a7a14ec2f385e916ca425608c84bea12713c4543509186260b3a846c2ff04853d265ae8f2716a9337e29d853f1953168c2224ca380920ff264fc67703660e5a5e6c6c70cb9197e360865e8f3b07cc7a446dd979a235a312ccdf0ada327c17f85e90dba008c8468cdf0ada327c74d82ff0bd20f6c1ec80330f3a189466c479d8ada32a2312c5e90e0a1e746518ea1025a12a40db80a909de25f45678acd045a1892654c7e50c11328e382879d025a13c42544ca18082093264fccdf0ada17a401980390046327c6509096993f337c2b685e9006600e40119093193e328c17b82450e421f1430386431951327e01c80332126337c2b685e9004600440068c9f21220902847c63f0c05327e8478fcb193d423e849856d0bd2423c1739094a11f1574170831b193f423c64f508d821600e40198cdf211a17a42b68023007200cc0859097a126425612287210f8a15b43045093852a3292848c7210f8a32a484686070c7e32b2847c2671959423617d8ca48dbb1b743e94b25810a11545924ca185de0bfc6504cdf806600e4657802319be33b2217c0850216070422a84f9025e1bf43ba8795085e422e2ab84aa99bf042c2b58cdf1d370a5474d50898ac20a32843cfff0899421617d82950489420e31f84f4a1030bf40df8ea0a0ff19ac280507d8b4a16e283dc2a51fad3a6e17c81bf1d36091283cc5a3089141de145855b1d9541d62d7844a9ef33de412050738aea104401f83e89f970c6c12f47298aee3f2a36bc7290dad41c664284a69fd718dc7f5506f89e6265a836c52d03b92d1636e8b44839308540e4506b822217b4255506987720edc5078a11073a254a5a2c065077a0edc1218267168a0aea833c7710fe941961dd83b706e9418e35d83aea0c3113c064505f8e9a093282ec0110036031282dc01501894166008801b0191415e1dc83bb0bea0c1416f4b4580ca099407f8b44a0ab190430350538bd218222a3c4630a8d41463aa86f4964b13e42174065964a11a403290191da2411a827c0611e121652826c5750b291e0e3c1842ca0971bac03150498eaa1b7a823c3bd076e0aea822c5d70b71410e2ad85b8a083045c172503f8b463b22810d021136d40f61dd83b70b3140ee04180aca073009c1778eb68f831f042cb50379ef2165281acec715dd40b600683dca03716742164ec795f213c44974bbd883e3aea592c065177a2c925dcc56905e22ee21f5c3eb095232163c4877a98e715ac7bd8eb6981715a42cb87cd0f8a180a5e6c4f1119d2f0634f83bb0d5a0edc5e047fb8ad218fc3fd4bc58a6e035c0f84bc186f60dd430d8654977b0eec1de800d04b12ee62f59032976b002c3914ba39cce2b5424488c296ef1a9c10084c7099a1412592cb2507b909861dd83bd0b06014c1304b5396a62ddc63c864118e52dde322864319092d4e5ff8c070c7e302a592c3bb1cee406420f45478b463b1a032c6a704022c945bb8bcd178a2ee45d1806508ae11445a98bb5011e168c22584c90a0901965928b771746134c34f81f9179a151c03282070d5a051c2648bc109ce2bbc5d5c92f09e2195457c4ba3974600ac2348b529747113c1dc83bd08d2116c5a98bb517562ef42cd859d05122e8a5d5cb5317562c945bb806505ce09142b6901a977b02145e68bc5164a2ddc38d8775085e13e42648bbc979b2c942678b76979315d41f24ba780921002592c02d00ca0b9c1de83b7205a2f342b68ba70fa6090c8148ba305220aec5a980ff164a2f225d3d02d179a2e9c2b6806505ce))) (q (q (ReplayFast.packedGroup 6 0x14ec2a38f170aa615445e98087181a0dfc147828105a21cd438d87bc821f14f429f8f48821b0fac055853d0a7e092c2bb85751e9202ac125857716a215d462b85730ae2154c2aa856f0aa2156429d85471e2e128c2b58303215a1a941018531072e3f1c18d8b19177e2ecc5d28bb11dca021c14782fb0076012413e8b29047e009c38d87230e42002c39a86e90f8a04340878ef304fe018c030838301a6085c38a86950c7a181a251c035015615dc2ba8c570ade15ac251808d17663b9401d8049176209f459482fb004e090c39186e900c203b4250c4690189092e05585590606045c5a883eb0d4a1a741258b75006a12845e790c504ce14ec2a38c4f215a31ac1e9856b02d6062c5a68027007a018c372874d049a1ca414c83131cea3f642f38ed917c1128618186a504060c6c2518b82849715645a8869d0d56092c18d8e750aba3c5432a855906360c0c7e386a504060e5c2ac83030a7e14f4793811707d602ac0fd82030946133c5ae81df007205340b584a104e6009c3fd8b6a89470c6c73a8561078d092e2ac830316a20fac055869d0d56302c0b5818b0caa2c7c13e824b1fb20a6486984a1004e00f4031824d0e9a1b92250cb3f212e2cba13ec26704e62ca2125c53b0a8e02ac2b590ad04962efc5db8ba517860f4c2f4859d0f81092e29d8547031605ac055856b215a092c31f8bdd188a317c59f83d10b3a17a4013803d0e31092e0c590ad015614f429d85970f921f343a687c509460c4c394824b135e27e44fe884116562cec13e84a08947128c73a4b1f8ad62d545b58b1f04ce18fc78550d397622f0c84bc2fb2049302e2ac83030ab2302c5a890d2981715641f580ab212e2d541338b6b0c7e302a869c1170d4a1a7401a90c5829a075c3425093811a0a2a847c5a5078d3c2e013803d1e152b4e6298ad3185d2e3629e853f19452e2607f80748dd71bac3be4b878a7214f45bed09312252dee26c8b0a96a3134c2ac4739831603fc54a455987d62d442ac853b0a8e2e1c23484cd172e2e348628b888b3700dc39c455997422df429d83eb16a2151c5c383d1015615ac5bc803708d2166c2ac87c5211e2e4a2cdc53b07d62d442a38b870b3616745bd808d051616e4867c2b701892e362638b8d09f2433a868c53b0a7e023c22650cf8a7214ec5794b7d8a7a14ec2f485eb171a3b745be50cd8bd23162865c4d90f921b5475a50c98296031a862cb9708a22e1a861c01b02991fbe01e87ee87d742c41f550b9822e0532852c46f05e142762bb803d04da0932754c56b1d5142662b5824092bf062c03a43eb87d6133c4af50958b4a0a3276cc59d0f7d2e0e1cb8fc692bf0fac5c3895f01561a743558b83099a2e845c986550c7e13045f984d917192e0e2068b9292bf2e1c1f5809d041a14e40fd8b8321422c8c2328b89020a03bc22988c88f8318fc3e043eb92be0fac5cb8ed9170d2de629e853f0aee15d45bc8f2717053b6622a8ba101561a7429c86ab1726195431f909d0832103459190a117052b4e29d853f081211bc56943eb92be0fac852909908aa1324055869d0d56195485c84c90a723b6427c90c3212a3222861c419081a2cec8508c2aa17314e429d8c5f09f22c4a84cc3eb12be429422a84c9015642e431f8c5f09f202ac29c853d0a7614fc5848af316020f5456e83e10b2230bc8509098a17314e429e853b18fa31ac27c8b0921722bca852c0ab189e430c852863f1889430e34e86ab0ca9429605590a5188942ee59a90a11849429629c8c3d08ae104c84ecae3212b0f5457c4f178a7a14fc2bb8575176e3c9c6124efd84ce165a76cc5390a762c4a644c53915c531fe29e853f17863c9c6174c778062062c633c04700f5315e29e853f179e3c9c61d4c4b8a7a14ec84a4c37822e0b8a251c5e70c050fae4af80ab1892320c04283eb0156320c2b4869d0d561324631865518e218fc2518419081a2d0c8508c3289472e6c1e885390a7a14ec29f8bf309b230cc79390a1178e2d0c01e826d0b2e1f2436984a316252fce29e853b0a7e2c2c56d8aff07aa108c57843eb973600040028025168613248508c6318e230cc2f484d9081a0faa5cdc53d0a7e15dc2ba8b49978e3c9c619495f89a62e1c5a484c7172e02740fd820303b62e3427c853b12be07145bf4b718ad600ac1224b4989a60a545bf470180223c5a250c4a10f7d10be30b8a8c81571c0423480ab098e319c63b842f09a62e6c0b88b49214230dc26c84cd18fe14e429e81fb04062dc40ed8bab8382264a380c0ab098e319c63b842f09a62e6c0b88b49214230dc26c84cd18fe14e429e8c5715de427422b8b7085e301042bc83e88157315c055844f05e22dc422990a485e302ac227853b0a7e3b64625845118fe13048618c7718ce2d248508c3709b24272055cc7701561c0423482f08e031aac34e8655085e05ac29c8700815710bc0b5869d0a721aac63b865501561c065d583d51df502ae6448b71218a31dc355869d0caa42ec0558c4b08b60bc629c853d15dd02ae8508c37085e02ac63f84c118ce1364178846f18ad0bc629e853f15ce2bfc1ea8efc815702148508c37079e00cc217816b0a7a14ec27c8c671dba13245f98b9b05e2042401481c1025e1bf438086d30dde00ec05580ed00e9263e29d853f08de13e44c750c58d3a1aac63b865516922dc4217820d0a72) (ReplayFast.packedGroup 6 0x2b4a34ac53b0a7e11bc2288ae882630c14170412b826204ac173810702121a545f685f505c20bd418d8bfc8e2b0d9c0c946958a7a14ec2f984be8aab00bc0238b8885030a045e143c789f2422c5924281800e10341e38555050118f62638654850314f429f83eb0ab22d5426490b7177e2edc26c828115a115c626c8ad88aa7006c00880c0878f18f45db8007081a1a743558553078e2f1a2a9c63d176e154c00343c7899a19541e384c10ae22fca31ed0bd216e2d541f58127178e14e40fd8203216e2d540ed81c10b2e2eea303c17111bd165e22b83d5131915562aa8007081a1a7429e86ab099a19541e38adb098215c626c8bbe8aab001c20681270a7a07ec1018bc70ae22f3c2aa84c716aa076c5df81c109b226022b8c40d0d3a1aac300863f0caa32222aad0b7176e14f429d84cd178e154c2638bbf09b213e456b45538a7214fc5dd846f08a20f5457543c7979e18fc5e1410f85fe0be4610810f05ea0be45fc800705da0be417386a50406131c26683c70bea2ec4023831b05be09641528396878f049c29c853d03f6080c5f88bed09b20f1c5f390b703b62eac5ab43c78a7a14ec29f84f915f611bc5f5428188de2eea122c3d50189043e17c8c18821b121c4f94007821a001c2ac86a50d3a128a086cb51000f31fc003838302e209cc09381fb0412064429c88ee800f42846068007021e04342ae856b0501001e8508bb3008e001c086855d0ab600bc07f80750ad605ac5d98b51078e00b412282f917a60a3c777428187d60914125c02d1d35091629e853b020e042c25f8554800f315c12290a1000d091629e853b0bd217ac2aa8edd0aa5001e5d98c570ad204342ae855b000a091400383eb0ab2043c62590d10aaa30941e987bf0b3a0f1c5e9400798ae15a401682ff000e092c32082711419001e5d9804718ae09143a582ff000e09640168569054a2f4c63f90330fce1c943de8c0c848b15a43ef828105fe0912140c7df0f922ecc2b4810d0aba156414085710b2e415412545978ad2001463b8c7f080a18fc2cb457185de0bdc2a9824b063639d2140c3eb021e15645d982710e72092a086c10d0aa6181c125904b0ae204342a98607049609c42b590ad0aaa0f4c82580050d2a2f4c140810f216e30942ce863d0ab2134c62b85e90f7e1c6c606828f047d0a0608685530c0e092c138856b215a15541f5802b05011a56086855320962ecc02382310c7a0fac2ac810f0062045c04680208c7b04342a990ad0aaa181c125802d04e215ac140c2430e461c1463f810b14b504368258bb3008e082435582c7021a0cc412f410da0962ecc78a810d1ea509168198c7e821b04342b582ed05020a645d98047054a2f4c122810f0ae700bc07f8078848b00b41224281821a00b4176856b05322ecc140810f054a2f4c122c2910106091438d87350e9609fc2ab8006850300bc01682ed06262ecc0238539184e03fc03a816b06c63ba485b8c57184a1334619845107aa2a0a086cbb307d6156439c810e800b15bc2bb8575000a04341c1904b050215642b9855305de134c62b45738ade15dc2ba810d0706412c0028607049615c61798c0c850315dc2ba810d070600142b78bb305da0bd42a985730495043613985770aea0a042a9863d049615c420c800505da043231ec2e900090a062b880550aea15dc104869d0a7207ec35582810496065c32e81750c8a24fa140c57100aa15d42bb82090d3a07ec355863d024e05c40c8828118ae195431f88f2850318f400285f505f215dc2ba800505ce15bc29e853f05022ecc18d82e1002e3f2a31ec571083204322b8c5750aee31fa2a9c53d0a7e18f2002c5750aee001463f442f8066319a168c2730485001e189831b17ca04241674005885e15d42bb800718ae18fc16886ab0d3a19540028559028e15c2002c42f0aea15dc0038c570c7e0b44355869d0caa00142b781270ae208240fd819106c6428478a8bb2885f00142ba85770ade154c0b8842f0706181e8508bb30ae7011c7e545538d3a001c35285590947133c342442f8aea15dc0038c570c7e152c2a986070fbe1d2c2b78171070642845d98be51e2a042484840078aea15dc00384c70aa9001e251800702d62e1c21740078d2a15dc2ba83830832152c013827304861c8c38286e900c6001c2b94695800a15d42bb85530ade42845d98f15008e3f2c1898be502220b3c3a787050ae72d44255c02d0259128e00285750aee152c2a9856f06120c145bc802d0216128c09686fd0e061d2c390824304e60e0c8508bb317ca424478a44a3805a05ac0b88383214200cc5d98c0d008e3a6c03a80ff021d00162bb85750d2a1554125857304e215641f5810f0a96154c85b8f1709a6315c25187df0fce1e543928243000a12ac27c84cf17351a562b984c90ab118f65f28f27175115ce10481fb024e064c2ba857718fe092c0b986ab0d3a197432285718a7224fa2aac53d0a7e2efc7938c2a8947152c2a99054870714f429f8b331e4e2ca2168c6010aea15dc34e86ab0caa409463f42819e4e2ec2125c53d0a7e2fec7938bac821b04345a8855907d602ac29d856f0aaa15dc2ba8c57021e151c78b824b17662ea4772803b002a012413e8b29004e40e438d8281174a021c369811109922efa140c6a5040616941ca828c849702ac29e853f1e4e423c2ba8be505de)) (q (ReplayFast.packedGroup 6 0x425e66d90971e2144160fa82050209440e2c585d8a203086410a88dea1ff181c54f50fd962e2c1c2458ae2a1f707f4102809b1cf9419e833864a849f010412750f98296078287bc51f0d091d5e30a830e8e8b1d143ab50f59f5a3fba879c489160943c617c8d88a1df386431f8e1aa1db385c72a86411ca537666af82ed1bb142be16990af0729283650688bca0731aa481c87fa9a6334c42088d408dbf24ac2458930837706ec36f50eb9b220bb46fd50e989e621ca6f9c2eb1be5439e6f382ef1c71439658b893d09e22c32871c57b080543862fa82e0a1bf037c23e4e478d762b0a722c4b309cd33867228e47082e10246704e4799d2102c7234e4599c639142088e52a1bb2c647f74f179e2e24ba86dc921042225e286ccfbf05922a9a86bcac31576121c55b44498b4e112286ac08b0112083a869c04d07fd43461648fbea18f025410750c5839e0322857c1fd066142ae00680150191427e6b884511af11ece28a85008a4f149c80645d58aba15842ea44fb8a6e13ec33287b2941f0d3c546495592aa254c1ce8a0e92ab0e9c1cc8954a13b0cc419781631d952e6e1c98b9b0729425e0d7828aa12307f4749508b817a420629581e0a0bf08c411a832e8f871a8c34d86850a5241523d9c7b30f8541562cf85b8a097009c7588b74a0730fb47a647fb8b9e1fea16dc2db072940ce27384e302ca0ffa80fc8150acd40564298566a02707440644fcb868a02ba7e2ca5709da293a7dcc58b0b2226b27d6ce8109d1193e2588ef68c97193c343864a9e9b12c42714f4989623a7279ac2290a913cc60d481da9e4302441454f17959a13cc57c417f815205fa785ca3d149612145224a678a363d32532ca650912299a784c0a512b13bbe00d801701d53ba61698ea29dcb059c19a4ee38d361aa432a4ed9842e2282375c03f203e1bac0304eab825205e2754c04908f905f6755817c9d370b4c7884e9585a63c440fe83349cf7053c18b4e79858e0c5a26ec62109b9399e3aa831882ff04a40bf4e5d8aea31ca5dbc03f176e4132726c48b157529462778a509ab7122c5254ca1804e2dd4208803f1d6132260b383329897417c38d4c138af232825e9c2c91bcd1fa627987e88e3f2f4c52b41cd8056073481d40038056000c0e6c71f0481072e094817682ff072c0f281cc82f705fc0f3817a92470d7c4914c0d809e097a605c37300f9301e400833497fb014c7654bcf809e2f3a393c577213a1c9c2ca4bfba0ce1932372c6e500c12fe61458bf3801e005403d4bed808e011419a4be7801a42ba5f2c34f13412f861ab899a97a713c452747378e6e09325e7c32104bd0f861f084dc978b045c1704bbf9d0e05325ddc52d018d2ede78480609767047425f40b1828e0c42057c6230c99000e0588003015d2ec63f687d6975b02340624bab843e07625d4c04907fd04ae084812a974b00541454b9b812a0a2a594c62f16512e260fa8e788ff340643fc4b87877a3b8a168c56b05a1197e1dc865e970700a48404b79876a2f1227dc1a109f52dd60138ea896af18bc80947d984561f625aac0df1d292cce3628f34965f14ec73d4b2b806e117479044fd89fa112a594c5651d0200841fa84e8964b087c7d64b198c6e3f1228cc51916310c5e3118316963312bc58c4adb95b6405258fce4d1cc213e472e4b19835214121fec05107f92bee0fe81f503b52b6e56d848d092e2c1256dc8cd0916235256bc57b07fd2b4e026820e95a3399c464848d15d5296e52d88d50922232252dc49709262bda506cabb091a2aca4fcca99091a2a5a4c9c2f905d635624c7c21f01b6083a4c5c98b1bfa0bfc6ad498b85de0bb46c9498180ca099c1318c0692673c4c12f81591e6124a67bf82e291bb08c42c180ca908329b406988d686030b2418047fb8b96159a239c0d5091e16f423947c1811a0a323a7c6bf0ca91ca611287e31fee14ec7dc471984420f3234ac61b0cb5181e1a28343127d165e2608c70825717ac167410f800e07ec101853b098e1a540878b6b18be0fac09384cd03b631c40e0812b0b2e337c622459789f211544c5412b87d631c40e08c53131e116c622410f898e04ac08784cd18c5043e269800709b2156408584cd0ab200140038695081a04ac2cb828116de181c0238033021e1c640b583d500f51c66014812d0dfa116c36a8c4918aa11bc1f24607841214f40fd8191168605c41ea89288b2f133429c853d0a7614fc5778afd1612108c66f8c488257001c20686950a7214f40fd82030a76142c09584d90b2e134c0ed860715de143458446078a7214f44c9459789b214e429e909e8257142c003840d0d2a131c140853903f6080c5b283eb0382049c0ed86070e32011c019812b02d6165c03d412b8d2a131c5b283eb038200a4140812b0e061c840878b71052a304a38cc127041207ec0c88b3b02e20f5446e4607824e0704104853903f61c640c8860716751c6629c902f0b2f165c6284695898e001c29c853f216e133434a840d08d23a5c39487191882431c6284719898e13342698e970e52156485b85390a7a14ec26c874f0e3230f427c8b088e9f134c10485390a7a07ec0c8874f166a05c449a474f8a7a14ec27c89332156185c5f9472998c613641ef841f18aa1c6607f90a28d2b133463890b7188a131c62f84f9000e0f7c38c869518a51c6685b8c4507aa) (ReplayFast.packedGroup 6 0x133c6408c7b0a22104c27a81b70932126c2c4858d01da10a45b9802b01460902214c469018d002629b85330a6a1dd43ca84290856155c00484ad099231a2083c4cf020d2fd62098c86931318ac77b41079902418429985350b46116c2648c69233e2dcc3cc84a520d6179c5fa82350ace26247ff8107029646824c4c5330a6a111457683f90c66138a083c53318d241ac5fa8535094a179c253810705ca307c74e81c513111e6629987990f6e143a8d0c5330a6a129c252906b020e179c1718bf4a33f00e422d84c9011e151c59780c8a33b3e4c0105061a33a4184626519d88a24672830d19f20c22dca8cfc457233b133c6405061811e41842a384c9165d418601c906087cf05ac27b8c7a807714dc29a803b00920f9c61c45ed882a31ea167c5ed059d466e0338f069d4b171c7528fd68eff035c3bf5199891e2a125d1cba31599465e1dd862d0d6941d604c9074a31f014c8c75009a012150a8cac2290a85464e0fb8480a323004c00e80c49e13029c784518f8b060ffa8c6c63309d129be7bf82de8bf715b453745f78bf617dc35a49278c5e1ad42fd84ea917f249c45f805913b917c62f885ef0d693d2e10d848d1e953b0609d81491521300e06b8ec097ff300c5ff820ea31718a43138566a31316943e0460d8d8e3cac313860d0cad461e2de848f0bb903de10d80f6a003147c2a04ff98c56195279bc6bf0c2e1eec3a786271e552d4e315852787da326c102848081ef3cdc07b44dd82a213c426e44bd8d0e0eba0c3c6c506de442a099c3ed1fbd007e2db821f01be149c5aa84bd0092007c2e3872b0a7e16c47368bab0062061c03d86ad07760ee40c5813302822f3416e81df0d0637945a98a8c830f00c403d81871ff2158c736452781fe12f600f80df043e166c08242618c1a1d3a00fc5c7043e16c45aa83ef1f26037c395801f0ace107408280b30172151c01084bd165d007e36085c7043e0adc5aa8bfd0b6e037c39585b11cda0fbc1f68f930a7e149c00e844b0a3619ac130820f0d6a20ec00f80ff03bd37866f082ef1c41007e2b2801f196a0c940b4863906e2218c11b885084c32d54597851b0a4e06a41038261200203fc25a8e891e562f0465a883aa30b18ac27451838d9215027b7c57f0d6904fe09f8133077a2a4410781a51edd27162c589c49f0308c415847418b7e17743a082a28eff17047c0877f0545460679b80f49e7716f479d517f828607728bec07900860124240517b809201e2833c35b20cd2fee5fd83aea2f316ac22247e98b221fa28bbc36d0e31301e0b38b191d3a2ff460351758c2e1d3a8b9c15b06f91dfe3bf8746976b043c055423d84ca00f45da823ca2e30d641a08918a2df08940a08ff903b1391e35c8e469cf70d2c73d4f4d8c5e3d32168c02705a1299e3358a668c9f18bc3274c898c6e32225fec58317f92d5e0b08b569f1f019c7c7516d8c3a0c428b5c5d30b8e0af28b4d09b13c9459e70f82671b4d459630e830ca2c709c41318dbaa2c315ec2b3515f9c32099c6d1515d9a360a446e2515b84ce36b2517cda904ce388a513c011002e01ea4adca2f144e256a8acc2671a75455e009801900f52b5e0248ad6a2ab36d41338e52a2a70614107471f8e3e24128a8ca0113ee13c447749978746265a8a7c3ed1631453669582911ba539a671f82671b611216734848515ed452e24889fe9b5f36bc1338e36890b39a42428b048e171c2c1e05149808e44a28a3c6a30d5213ac0fe8504a28b0a446e65143852a0a3c67c82671a1d436e86d89e4a2830d6c49f47c38bc61f0a65eccbd04e609946de513f95260d1c4905113a2262b1289ec9d313d20d744754f1d9e3a445289dc2d319b544e64ff810d821a27b2646c56b082200fc121426b993a09ac64651379342238c1ae89ae997733a41338cba92e3385c66784171c3d25ae4b8896aa26b0a544d5511193ae25341d489aaa037274c4d183a912913cee78e8f3a8f8718743e14f1d9e3a44426e7c087203533e614a828f19f133ae69382911b9d323e1478c8e997b32f41338ceaa2670994681513184563c3a38bc0410e2d44be8968291224144b66468267193932fe65f837aa2570c4465fc31b061d32d68958cb504e2098c65f4cb5996a3342895c26f04e609946d551298afa3b2a893c57d055a3b2a892c46920a932d61338cb4a24715dc1338c7292e709944b95121998a099c6584cb7a24233741338cb6a24309941398db2a23f051c0c850678b1a419a732ce65159944761398ce2a23721e42488884a233338c1328db4a137426c5004cb9a23209bc65c51199b46099466643c592f20f1265cc263197144066d38e1f04da333a86dc8ef09e62802758c6190e9d2a8613982651b3125e613282731b7125ce01e8243804e3ac4121496b92d625e24acc95912e628b41d18aa0944b440486d496b954e0e8c519495992b20ea41ce8a2492b325641cd896a944f0e741d48a26a0cf1aec83383ae95470e8c55150ff802600740644e659cca2b82303c60721fe0d7448c4e4d9566393456151178ad6073288ac6bd075d444e55e84f112410c563118314a2231af42ee5107953a0d0c49e429f86321d1414f4bb189e62aca2eccbb10bb125c6883897107362582887c46b020944360b88d5ea217186432c510984f6370a883c3a9073a28aa05dc0b5017639fa0e6c2910399)))) (q (q (q (ReplayFast.packedGroup 6 0x14d458487870a6e2c041fc88830e561bac258c5330a6a12c458447898a6614d458488830a6e1e2458047878a661dec56e88830a6e2c0429a8b090f0e12043c4c4b10ff51e1e29988830a6e2c0429a8b09040a037c8c684e911a21aa4317849308f6159c21a8af28ef714cc4418537160214d45848c4d207211ec240820501261dec3c2c5a308951dee8c68c9b0d5218bc23d8673886a159a337c47b08fa1aa410284ea8bff11ec23e86a31f5d140e28085030d463eca2f6c1b31ec1155e29a887f0a6e2bf42998b090d46171c3fd8b0d096a124428085138a2a2bba288c66f0ce6159a287c5c70e5513f62b682fb20a510ae36385670cd610aa256c0df090110c629b853515de2bf456c849109262c345aa88ce885714c42bf8b1b0d690f9e354847509d5030e88d887280770a945fe40238046113c0048533007611a4232845b16d231bc621842b0f0e1e243dc8511093a070462e84c9172100ee0118413089e0024299846908ca116c3d687a70f561dd43ca87b7093a00ec2158c47187e144426481c1170900ee299850f16d9008e60f80230012030c28584cf09822b241f387ad0f4e1e5424e8b631d2e10743e9803a87cf2b245b48b9118ba3a5c24e841d0f3e144c01d40c38012030c019902f083a0f9c27e8b69185a155c3bd87790f121e443c2849d18ba17b47ef8fd917b610c462185a30a8e023c25645ed8bda114481f8c428bdb14dc299879915d113f600480c3205e10741f380330a6e14cc31f87ad0f4e1ea436a88770fc2155c2648b5b17022ee45f18235024617fc27e887b095e151c5748451184513f63fd847b0902023c27bc0e70041030e00480c30c7e1eb43d38795093a13dc26a8b6310ee00e475d88750c4a17b41f883ed07de13f42b3866f1d8a140408a8097004117b643d8ec90a02140c35081fd09cd13de00480c30f5a1ec4392863f099217b45a784f7163917b601b8e97083e17b443a84b7096a12bc43d83f10ff6041c010487b8a6e14d457f918315f921d629b85330a8e31342a0869b0d92402458145ed8a6e14cc27e83ed095e21ea27ec53510fe460c44040c3801214d46378b69167a00dc74b841f0bda132427e84511886151c0479079096e12bc1f8802110fe14842a1822d018517b662e849d0f3e1c9416882fb182d008e60f8023001240bc20e85ed10ea0f9c2608ac990ee1e9c3d68c2d1872317243bc6d50f2a155c24e8c2887cf30c41f38c6e90eb14dc29985350a16115c26a879910ee2ba45768af32072464c2a147998a6e14d425a84af10ea2bbc57385430ff6464a2f6d02f083a002426784c90bda115c3cc849d185231741f3c55707ce1eb2011cc1f001214dc01184cf099217b422b8799093a2ce462e80ef0f5a126c3c887aa8c4b16842d185008bdb31bc63087ad0bda1272011cc1f00460024312803b0fa61eb46378b91098213dc5a58c5c8fa71e9c3d887950e4a12743e984c109ee2e523e9c4f7171500ee59e8b410f5a13043d3803b16711896285845709fb14dc299853509aa13f4312887515de2b9c576854107de12d47db86eb8b46159a312c5370a660fb42578ae889fb14cc29a8bc8804700242998535083e0f7475d800f00461bac31284fd0a16115c5e484d48c4b189424e879f0a271c9427b44fd813a14cc29a84fd15922b3456584af0a263182375c53516422e0413980ef0dd513f664284530aae1df439287d3172a2e2c27e8b848fa713dc3e98b1d052a2cb2642cc3116b630a422984fd1845320620e902e98f7178c35a4c698a2e112a218c5370a66021c2ce8430989b14dc299853516120fb45804c398aae1dec3c4849c983f101420b8413205e2cf25fac049083a01ea5e4cac9095e2b2a5cfc033083a45ea5b9c4cf17312d2e01d871a8f6b0fb45aa47ad8a6a420a3c9c08f006a03123c7c463011e031227bc2ff05a110ae29b85330855129614c82be893b17a42998535094900ee2f485330a6a00ea24cc08f004100ee3ca84a4801300245fa8c7a801300ec2278009173e12645a5849d18f6129c6348e970f1e2dca24ec499169600245cf849d18d231ec253c53502e213dc25385ed8f2a1e9a24ec499169600ec2278009173e14d42f6878f16e600dc2608c7b190205c422884f7189a1eac2d185471d92023c3c884b7095e12723c7c03b08ae1e3a2f6c5d70bda1e3e2608c8089fb168c27e45ed8076113c2288ec318991266643803b089e00245cf8033205e107424c8c3918d2155c260877919021e4422b845116e6313404785a30a8e3b24256c4b7095e411424ec5370a6a127407680c304462c3443f919c8933107461c8557190a129a1f3c7ad0ef5041e044808f0e5500ee2568009173e00ec5a581070f261eb429a8c7b02e213da083c03b169612b429b85330a6a126424d85d701da03bc5b98469085216e4290866915e61464577403b990e12b4083878f0daa00ec3c987ad006614d42ab8c39083a0f9c03d45578a6e14d45e44107990e12b429b8499006600245cf8535020e107463d8c390aea0f943be877b0e4a1eb42ab858d09e9155e0168eb705f2307a215c085085512b625685ed169512b62028009173e00cc08344a78a6614d408584a6820f14dc299859b07ba2dcc232845b190231340e080850a2210ac3ba87b48013321c8308107189a00243da87a70f1e1c6c29b85330a6a) (ReplayFast.packedGroup 6 0x3bda004c4311f46008c29b8533160221f429a8afd04520f9c1f9851107ea002425784cd07b214140d6c1b103590fee017849887cf008c29b8ad510fa14d457e85331602002425784cd07ce2b448178e97220a1e747bb43e7895e0f6c21c843b0c6607f47e642298a6e008c43e853515fa14cc580800904522b542ab84c7205e133425c8fe68453008c29b887d0a6a2bf42998b0107b2110a061c21d0321008e1f386c108f20f9c248822900460fec21f84330012030c2b3843d0cfe3eda23cc3e708f208a2248c535087e21fc114843307ce10c47db843d0ace14243608b0c88f314547dd422987ce1b0c11444758a3a4652114c53307ce08a423a853516121a6400484791272131c77b44798a660d7c4fd447587ce14cc29a843f161211d41fd8adc88eb08a423a87f10f8e10fc1f386930a661a2c3609103162111d600486010d221a2c32484130c8d10fe36183e684530f9c21f86d1045211d221fc3e708f210cc34d853311062c4c3638b5316222b74248849715e6234406f843f0ce61caa114c33708f21a6429986c9158208a449d835913f908a60ae8229232a064c2628ef688eb0f9c23a84798a6614d458486c9161511d623a83e70d3600242998b1316a6194c56e8c090826300223ac3e70a661b243668b1507f62b7c248849715ea3da446944338c2600221f3c3e708631a0c00443e789fe1dec00485330a620f9c441843308f20fe423a84310dd511e627f800908f217cc3d344798a661dec1f3888309fe1fec24082050866463437544338ef614cc1f3888309fe0024219866f08f617cc3fd44338012184c3bd83e70a66220c3fd83e70ef614cc27f83ed15ba0fe4441872b01be1eaa1f3c4ff07ce12bc28143e789fe1dec21983e703fe11e47e084a687cf19ac27f83e707da1204257914687cf14c400484ff07ce10fc3d443e78be614140fe820107ce17c227fc77b001214cc2988535161221fc27f86130cd61fec7da843d0ace144c240857f16ee1ad2289c5350ef600242998b0909fe19ac0ff84c70a09142629985351612173c284843315de124424a8ad9119e0fbc25645098a6614d45848009098e140a280c3690e3113fe3bd85350a66145c58444eb86c23bb225ac1b30cee0e52258c3731d05129e06f820b040a14c435a84b107f20fb42538510896313ac27f847a894f21e4439849310211276450849513fd10fe2e783f9090110c62f885f30bde081c27343fb8d361a6429340238aba157c1fc843080131dec28083fb096214d4004802307da0fc443f84b7096a0f6401087fb087e038c39540238a6a12bc43f84b7096a0f6426087fb0bfe120421f84f6801314041fd84b10046002424e84050a6a31d420f8b4718ca129c1f683f107de2e6443f8511099e00e42818505087e06b224ec4050a6e14d420e8fdf186a319424e87970e760f9475a856f1ea62f2a280c3fb0962008c29b853515fa21f42848513080a12bc1ec844307e6144463a8b4718ca14042538b728a27142429b887d0a6a2bf41fd84050962008c25783d908860fd41f9851118ea2d1c63284a71732133c2828097035b06b4010450987f612c429b887d0a6a2bf420e8033088712bc7a68fe709ca1a8431981fd1d02159c221850887f712c429b853507f62bf443e8ad50a2614642ab902f0a2a12bc25cc6330873144425c8567087214022abc557080e10545984557985a102c59e45198a6e0fec289853515fa3f9c25844b989721e1a289c53707f62b5443e853515fa155c28985190f0f18bc81945578962008c3198c75082a2d1c81780330a2a3f340fe843a8a3314dc1fd887d0a6a2bf425883ff0a22159c006851307ba10e43d94513895e12c21fdc4b10a2612bc1fd44318ff611ec240843d040a10ae8c6856687f7008c63a84b1085610cc29a8ad90a2610541fd84c10bfd0fee258842b086614d456c887f0a26008c1fd8401009a155a1fdc5cf07f61cac5a380e300663db2215c53515b221fc258802308622bbc3c384910926156c2ae85cf161a10ac46745138962008c29a851910fe2b642898433087a10c457784750922124c58688cf0f0e1574215c42b18ea3fbc74b902f1dbd1e1e81684008a2714d428c8ad90962144c28481ff0aaf155c39545138962140c29a851915b21a8c39580df119e124c289451989621e9c28c86a90d4611d480384e68a331e9c1fc84b10f12081439584330a321e7c288451989621e24102872b0866008c63a83dd205e004c5a3841508662b340ae892b0f0e3a5c8178519220a260c46180a516d22d3c0b88b1c8f131e9c1fc84b109ce1a8431787890e561ea621e84330ace1e7e00983dc8f1307fc23b85088963008c29b85330a6a12c43bd8b091602220c3d38c4d07f22b743cf87890f52139c06f862f0f5723442b384930b6a2bca3cfc77b0a6612c429a8b090a6e2c043d38c4d00461aa434d86550f3d1ea63bd8533096214d4584853716021e9c1fc888300461cac3c484e70c5e1baa3c4c533110614d4584853716020fe46268add0a62081c0ae84e11dce24e43c48b128f4f139427182050d5212023cfc53316262b7429a8b090d523bdc49c878989e631d23c3cebb007210dc74044b189621dee3619000896314dc299853516122c04441877b15ba1e1c1fc878901be2344249849715e62c4425887998b66159a3c4c7890a66)) (q (ReplayFast.packedGroup 6 0x21662b185b890ab172415881f70a91210e07485d3087120de00e801315ea20dc060885921fd20de42a884315da20da42ccf6910b12bb61188aed19fa099c6954af58a422162576c23104660a44574cd9710af099c6e9485590862bb442b839b15d22152579ccc506fe331a576cee110b12ba611a823319b52b9e2e682b095bf1aec07b4ad7938e196c316837495970d8438c47e98d421a643f483948ec3185c296814b06ca1e34792830e8ccb03fc8b746498c46053c38487550fda05e473d8649024e3fca1c3c1a10cca0e1c14b873f0ec12b26350874e958f0e541c885ad21252b0615282bc94cb15dc2b58efc943718a42c24717806601e22bcc5790e2d28166928e35038235ca4fec25f0789271e363865492831b2c49dc22b079924e63518684925f19b4294878c89f7188c1a2864883931a84342419f833e14341d481c887630ec435c84fa9257086488a44fb8b7a13ea491c795175d05fe1d5817e91a70d4c1af8a8c91a307f40c946598c5a1962459c295051e342a455c46b0191080e10186b491130bec17c8d8e910709946dd488184e233a243dc6a10d2e196227ec6bf2215093e2bc824e896313f425846fb8d72035424785bd0b1a1bea43bc32304bd21d613991328fd307cc1e647e784423c3a3f2cc8f19251f860ae84e48fbb1b0c75947d383fa07d40ee47b98b8e11ea241c0e909051ede10e814103b91ece8598801023e3a4a09cc1a3027207723d8c21d1e611eb670d82f31c711eae17d84b08f531a0433d86b48f4f29fc27989128f3f0d9c65547978afe18ac5d347938b8e2b5a3c4c34f067a271a3c3c59f0b421ad23bbc35713751d6e6c782ef1ab11d1e17b82f31c811cee184837c8e7318b47fe422383ae088a091c54d02463a7239bc62b1c891c16354869b0cb9110607184408e0718ac31b83788ddf0a2c14386db8b5a0e5236bc6d900151b26231903e8d4f0214056469f89122aea349c3f31e92159a348c3f30d17193c2b3467f891227ca25dc3f302c212ea339ca65116519be6d3863f1b5912ee27384bb0acd1106220872a82fb13c40a8817d09b9191e2e390e28c1318ac32e45ff81be143a2fdcb790e8d17ce8a28d248ba30d24538456f82b630322abc5570ade226c02f88888adf017402d88e28aaf268c455805911f9153631b8ee48a970fb4256453784ce304a29acf09115514c604c85af051513f617782fb05fe3552258c4b105da0be46f644b19afa0bac6ae4307829e412473d42fd8d9612c20f4c2731941042660a81f904020c1c5c781e905fa04240e184cd18d90bf626681dc82130bf408483b9076e258c4b2839b20d10bf618382f9171d07a61838b8f18f20bf4353869f0d0a07a429884fc83d31a9c34f81e90d0913f62608c5a860f133c269823f8d4e1a7c342410980ca081c10581f904020b9c0848bef2062316c60a8537171e0c0c1838bff18f2098c27e856d0fce1c9429a823e8a6f04245f7903118b614dc6368c150386042c1738065040e082c0fc8201005a04bc38187050e421f9427e8c7920ae2ffc1318535201d14de29b8c148a6317a42984537899a14dc26681e998f204245f7903118b62d9c2678b8f00522e0c381872103d114de63c810917de40c462d84cf171e17a417385318ada00b45a241098a62305429a806507720eec1de837f140a042450d4535851e14c68148bd88a4f2ed42f845198a7a3e0a28acf7f05c9072605481c88a270aac765451189c2100a0f4c56d210903e610f81dc81e703cc0f480f88a1324f449784871261140e0fc820703211406134826d0c990b6e33882da859f0a1c144801b059d13fe12d82590ab62e9225cc75b0fb9129e3658500893306a4533851b03ba077c231879289230a1c04890c688f309243f442cf8ab61584171909c82f705ec10c8fa482230444167443f8d524524199443d86b6248a21dc94106b22b1a21cc2331f0110ce58c8bfd19110fae316833085ab0b5419642819f160762126c6d704990426124899e801715dc2ca400198aa02ac21d8281186642845a180070ad6042400585390a7e105c00087ef091e12542348aea8503002c85b8c49087614e429f8c5508de292a000c00b216e312421d80050b2a1f243e886d50e4a09045ba800116864284619877708de3152084c43b01560a04139826704e200b45a18bc708723012005c43b16de00ac1408479001615ac055400b96de021421f8b43005610ec12083eb0016320c219843b0056090439087c505fe1822005c723214230cc1e7843d0212002c0208bb4887f10fc23cd0b1189110fe21f8c830ada2dbc015843b050202141e88479005610ec120871b0da604241f5443f887e11e629e853f007a00fc5a4443f96de10fc23c8c4908a6315223cc44f19bd10fe5b78479189242d45ef8083098e318c1e9843e88f32dbc1e88085087f10fc084843c887f00ac21d86db0dde02b40778c54887b134c5cb443b88762dbc14a8c1a887710c4269803708d207ec1018c1b03ba0a3c064808d17bd10c6352869d0d090426085810908610a06055827104e6099c6028b43176a0a04641843308720bfc2fd863f18e110e65cb83eb0e722dba219c5eb0bd210c65f890ad18c509fe218854d0a961cdc13f4431848210c438d85510e6a09fa218cc4b04810f9e31584e28453183c2b341b1877a174435a40238be6) (ReplayFast.packedGroup 6 0x17b63d7816109c90e560d98677193e0e5429881e30bd920a68b98334904f08747a2814311a1209673e819090470144569468983663dca238c6c5214d03d67c581da81ab035410d80a71eb6108c07a868908e21bca410c247176a3c4a40fc6b90e81146e0d4851b0f6d206e2948684903302cc05c8e7c902f12bc7e68517212120565fe847f231d204e24788a0901f02347ec90cf20f91ebe2718b190c5e0b8227ac5750826164c3e787af09e92036047803708ba031459585a3003e16e23a4c7490fe9202e04590c4901302d4082457b8af63dba403c71f046e20165be8a8c9007117c654479f90e6221c276887e8a67099c6b5452795424482288c073205d13ae13882631a060a446cc44a584060a446ca82671b91080e67d82671a3d0806100820289330194293448595a22e8a220c0d51e950ed62bf8510860f05648cd42d582be0b52130c62704c10bf62e58440853f0a6421c8a9083e3121473241b984e6412a00ec2731919006635d8fca802710e4009829f037209ec4bc80188027007411a823319b614840dc8b010026007429088708027004c00e82fd017a07c217ec1b9003208cc1189142837300742908850833b037c395401983720072009cb21053e1294360801d08720064009819d100a201c1cf880922ee2b2c03a880b049221e443e419d803a06740dcc5211075067600e84a50d82088424c87e7053e10e4118823305fa067412483070872092411a823110a6213c29981a1037245dc42282c905f2050c6a241b98872034c1da8019002601d40dc8814833b10e40698337076a08d411884eb10a6213c4238533034215343cf884d033a2052275c39f09d645dc3cf885a89d70e7c21c827b003208c4119801300ea13ac565881900b232c4133885c89d710e40698337076a08d4118837910c22a3440b854d0a66068410b805910be13c40a88fb085fb007414f801900260bf441b84a700ea13ac423839f10b513ae21c8235046209242758845102a0b2402c8cb289d710e413d839f10ae205a183ccf90b6e464214fc01d046a08cc66d852110d906e610b830706fe215a0cec4f102a2085c02c8fb0803b0a7c00e8f690372067441190ff15da208200ec1b908720a6415f819d100608d41198cdb105210e400e80131046030413d882c837308d41198cdb104a067414f856309d63da440681b91055203611a823319b62c4a275c2350466336c0ce84eb162620aa275c19d100608d41198cdb10520a7c21c823109d62ccc4078827102620cc410419d853e06744068f5115e520367b481f18ac606e615c85b8833b067411a823319b610e400e8013100e203406081b8833b007400980ed033a07c4060881b106a06e421c481b9086203e14f86c310b107c60ce80ed046a08cc66d801d0026030442482350466336c41741b984f6203a0cec19d03720e741d1884a837308d41198cdb033a2c4c435419d846a08cc66d8825053e3bb419b82130872034c07682350466336c1da80190462004c2758837166601d40ce8865107221bc40d8623049201640a78319164e1d6437c81f1037203c20cec0ed0032004c14f8b3300ea20dc2758213087208d4118819d074620c4434883f103e20ce124805910ae0dfc6594831853e13ac42380ed0032004c599807510620dfc419883510af10e41188233049201646584833966615942b1855f203d20c62b285630abe407c21c80d3076a08d4183800917d10a7e14f8850894b129421c429f853e08d41198cdb087209ec436482f95da20e214fc851046a08cc66d886d053e0e8c4bc883a853f20bc11a823319b610e442b88310b7e2cc41cd882510562ccc41b913106c2204c41983371042209c124814f0c460a7a598c9791041215e11a823319b608c415c882b1626365c42b8820905f007400980c1101e20ba416c2331a0e16dc053882c901f10e414c82330746341c05180a9101e16dc15f423d804e08f2590c43905320aea58ec21d22fd2bce21c829905792ba63668f4692f308c41198ae8910b07d41e6479f846a08c43cf487d846208cc1478cb090f308c4119828f1541219e2a482be90bb08d41198af290ab458c8b34843846232da41bc23506de2212412c825106e21241d58828906f0e7c1d08822904b211442e83a31049204630b865a887310e442a883a8873215441b8843046a08c411984390b920ac415a81ff040a21e4408887d10a221c410d89790dee1db41c8886d07360f0419b8341065a219a4bcc23112f2246a588d15919fd204641b8439056e21544084879906e10e415b8855102220dc421885510fa122443c85b70871221630d830a887320dc21c8b1d110a2c845888b31046a0064118823300260f1403a818b06da0dcc1b38b390b1a38dc6f88dd71b0e0bb414788449673159411a85630abe21a480a8a8d10de0e7c5e94b31803208c40098cb900ea2cb61138f0e964321544088855106e210c247887c963b10e41624b1b8b7a3c7258ac4bf09a910e642a885110aa20dc06e84390f8608dc4314b01873621b2442c88510ab20dc42a8b0101ba10e434d8f4096272c4c411839d10912c4e1cd83a910512c0658988370da2215458082c496273d1c42a4b11846a08cc1c8839303fe1a8c21c4b01846208cc2e486cd056207dc79f48598032004c759807490ab20dc118823310aa216257ac8752259))) (q (q (ReplayFast.packedGroup 6 0x1544216400584921dfa000c005000e000434e853d0d5614ec29f84f92142200c23284c1015619540878c59184e30f46298c510c7e13645788b0b08462bfa087c69d09f21aac0038001000a1954232803307ba015429c853d0a76082411e8073206a04b413e8b0907a2108c08743d1800e000423282090a7a14e434e84f90d56001432a803307ba08f40399035025a09f424380ab0ad614fc29d880308de13d431f8c4e84fb14e429e853f15f904b6003800108ca082429e85390d3a13e435580050caa00cc1ee823d00e640d413e84c10a7e14ec40190a1025a114c5b284d916b908f6104869d09f21aac00380010caa02ac23285390a7e428c11e863f07073f8c57c427d800e000400280ff0a5a10a211ec0070002001426090a109f208f461d42098412001c00080050066130462f84f918fa119426785590d5e00b407f8429175a06dc60c8bdd1d423a643de4209800e000400290a1185e14fc29d8803188a11bc232853916d608245754243961a122c57e423d89b231aa096c00500aa42ec26c8c4080c740ac5b840058d5e001c000853d0a7e018c59f812d000a08f407684cd18fa15b44b98bc31e4e107a11ecc53025a2cfc0038001047a2dac12190bd1889090e07782430d5e001c000853f08ca13344638c7d08de15b44b98c7e847b314c59f8007000200dc23390b7099a428c2cb8c45099e31f462f8b930bd2042c2b683d1004e1abc11e4243804e1abc0038001089e428c266859718fa317c2b683d30bd208245b58037216e31142678b93021608f65d68c1917ba167404387bd051e1c6c11e87bf0da60f8c63f4209800e000429d853f08a6200c62241fb8e3a1b648264005967e04b405586af0a7214fc00286a504e60b442b582430e3a03b436c85950bae1f3a096c405084a02aa031c063025a18040fd856d0d5e001c00084cf09822c8c59d802d0bd2042c10484a909b20e0c05580050c7e09f463942098d5e1e543ef905283f7001c00082090d3a14e429e81fb0d56101426781910caa3fba096c007000213345a640639086001c000812d099e1f2c42288470a7a018c2b8893680c72084031457182e2212a031c6af000e000426084cd18d62e8408584d9004e05c4031412d9042210c3578007000221342788571098213346358ba1021613640138063825a315c37f86e700c521363e58845108e001c00085390a7a24d40b884cf109718745d0484992461bf2423c20903f6447a422c6af000e000410485390a7a07ec5468b7d099e0642421c8210d5e009c05580050c7e09cc63947cb90421a74355865516a205c43e54821883202aa3e5c6af01562ed41688eaf00c51abe27c86af18420be42b88ba08d5f0bec3574063804e00f413280628d5f0bfc5bf8571800e133c00044f9800e1a0c00043c78eea1e541e3442780620532095c12b0f962082003c0070155043e85890ba800f001c08784250826103420c8b37171a309a212cc53082e1024212410f884e001c29c853b021e2b740b584c70a7214f435786171fdd043e21380071086049c0878267041207ec2b884f92142064447545718a76278a27cc427000e131c35784f9185642c42b88c508d5f42c435744f989f2109c003810f04ce211426c90b11849211629e89e090872d442134425884a2cfa003c3d5000d15c629c853d108611bc62285711881210e29c853f15a920fe2db8ada904315b485f47cf95b6314a359c58b0b1e2542212cb8d185d09f6123827c800f14e400384251506142c85444258a72001c2128a448d5f311427c8c5e8bd703fc2f3c02f20b601e2218c01500f1109e2858430884b08dc4f6420d8ac216e2030c7e70851001e66f85e708aa114405580610d5e083410485390a7a1aac29d853f084a001c1238b61184e4284629907d17ae0ac42dc91750ab615842018017215612fc7c48e8918a21c7c27c842704f62aba213c53d0a7629ac48584f114d1109666f85e708aa11441e880ab000a1a74355853b0a7e2d842cd840518a61f3c62c86550ad218fc3598c51099242b42ac8beb0bd62ee43ef87bf084a109c58146b38a7a14ec35947cf976a2d442638c5109f2042c26c90711d691ba620f859a8d6713e45bd45e78bce30f42cd845716bd179e2f38561187a115c5af86b3083a309407f883e8d67018459a8c3d015614e429f841f07be001c13691388bcf16e4030c0ab000a179c29f853b108611142eb8c3d08ae2d7c2cd84050d6603b407f8b3504e6009c2b580608d6714fc29d8445006e203c5ea859b080a02ac29c86ab21461acc59a841d184a31148ba84d91fc6310431f84c7189d1ace055856b000a09cc2ca87d10e4a2dd41478c0e80c316543e786e900c21a9601e803f000d179e2f3845508a2166c5b045e788aa11441e888430bae142c5b08037101e2f5c2ce8845006e203c5eb80ab000a10142b585950f921f443df87250bce2cdc5ba828f1821179e2f386b30d5e1a9434e853d0d5614ec20e80ff002641742b384bf0b0a314441090cc908b02ac352869d04ce043c34248438ab615842b18f2a907f14f429d90a320ba12fc62084d9188920e6006905a906f01941338c1c906b33e46cb829119f91fa61b087e9215e0cc434b88849067179463d48318b6a462a417c00f002a025403a818d22a520b60178fa690570ae43ed47af8a5240d233bcc9f05c9) (ReplayFast.packedGroup 6 0x4c251c5b110dd06d65ca80fd0206178c00985b109460eec318853b0d5619e43358b9917e6289c0da820909ea0c4418e830e9733128c1dd85b1002618c4355866b0bc617dc80682b70a763dc42f28b4d16422e5407f82b917162e5e6548b9717fa2c645cc88b3916633aa5ccd03512d6257e4af8d251a461144694495f8522257a5cbc41d0b09128e2d880ff0bca004c2518b9720520ae4415837b16b22fdc1498bd0894740bc15c83d30b6217942f182b7002601a412c8b9706f61e642c2861d0d42128c1884b978c322d021e9c5b10bca178c00983d301963cac1bd820f0bf217bc185483384ce45320d6c1ad10652e5607f80130a5a2c948174b938a5a07825c8c6790ca92e3e2d8918b1d612e361878fe505c92e2e1f78b54970b23bc4eb83431395221621688849707057475d8190970308945bfd10503212df64fd850d12992dee20f90dc817702ec8824b7997fa107a5b9cea51fae2dbe00a84028adb15b44384b67880a107c6678e211c3e39dc2b4802710e2369a2f8c80b0f3910ae2f8842a924b234c5b3834d06aa24925b3cb6715191e660198bf48c5f3a047d6918d0c5e1e62594c16116512db67a6856716d718cc5764b6984e2098c6df4b6786be0d6c4874b65877208221a2ce7306892d8e028815d08052d862b58972826b44141bd8377044a064409a810496bf156c2014b5d8ad6009c5ae487184da21c209ac13500723fea5aec273176d2ad62048c948f070f5481a43f587ea00822cec10110d600041da457986be0d6455a40878b3a021c237878321490f3e1e7857896b716b41074921a2822482002c42300092cf61dc838b16792d5e1438a9109212d4e2a6918f16312d4647288e906a223ca2e8d02d04b10d161a28a8d06b617421c7c38f04012d3e2b88539061d2d362d880cb16452d2e4908bb115892d2617a82f71b112d1e3188f5c968b08140fb8192968702541464b298966139225dcb2909762d5a326c6b90c99202e01a880a9683462c32a4b318d822cc41074b3f8a2e3a4a59ec2091677046c4274b399fae169479086ae966f165c0644b358b6a18c2548c01515212cc62bd840109c318bc7954437886e1caa23bc4e108ee0822593c04f04b12c8e318820e964318b41b284fc96271afc2a84b0b8b920a6421c83bd0d8e462c1074b03884a097a109c21311412c0610784250c62097a57fc323041d17b60f185ec95e71464319856695db0fcc2c24ad59a6232624f1ca9313c62b12569c5c9053210e41de83d2911b347431f8d1e87ff15ec1ff46318c6a18c42b346dd8dba2232122c037048916ae2d5820e95a31944329820e883310642068c94955f16942b34a91803605a24f1c34b1241138602884e08c83278c3208e430c8638fa320c6410c8a3902014c0291a4924a6029892894d329a466e8a9119ad29a65348e2d081638da534ca9114d100a671a8e2f1ae600a47184a918812105c66a4a6fa316195a535c0a9014e2252534c4111c51278e7028e030c7e38024f0c6850d4226de2c280ca93231a8427e498f811a2b1c14340c1811603024bcc6390cbd21de2c0887692bf37342298dca926f332c8868e008653091c03285390652197c2b34935820e3c9a499c08b202524a631b81670b2e3fc2406c80d0d91249e12f8f8b1cfe0822491c1ff121707dc0ee48d1997e0df2463c411176d22160b4820890ff381417f8d5e90a7214c71c43d3a3160f4a43ec67d0ae1128601b84a090f306340c2859690e706340c2820890e300f42bb904e818b165c062486fa3162f32436c117004121ae08080fb041121a60218ea890cb087c0d381da824b07fc102812490c30ee416c859700411e9e3d38a8c90bf3f0c423485d823605a242dc56d005a423242ccd6509a6386a42bce8109c91a9e01586a6909b2134546444d9d8a1132429c2ff1ae5214617f8e40909f14e417046fd891626422acca7f150a122c54543c78cd6083a097d0470ab100a608581c100520f1c37e812e909b29fc2768a86909745a411b88468eb71d6c17f82ed1bf1211e7e28a3c908b06bc0d580209087228424689f289c313847d04833812e112a417c53d215520b67fd810490470eec0ad82089043089406e8208900712b48be47ff93fe279424588a1095a27ca3f4c2d30fd11fe614f82b0809f013c02582088b9707fc76b8e6d0b9612023efc4c7099244aa3e7c38b0411057e7fa815f097d1f2e2438a4a8f7f00c434e47bd8cda1a123d4c6d11e191e5604a82088f0f16341af864a839708541a781ca8eff08847f246ff84123e2c34e41238c6e059c603812300423fec0d782088dcf1aa42bf819d07fd0d1673989b7151a0d144dd40018002208a369c0011f4d1ad6000882c8af700042bd46af800220ba355c00110651a960008a6e8d3b00045df465f80021e1a2fbc0010f51124600084908a2b000428a41b1800206c22f8c001124d170e0008928827f000409f4597800243522b8c0010be115660008eea8aa300048cb453f800224ca29ec001131d14ee000865e8a7300047bf44f980023f8208ec001023913d60008faa895300047d4442d80023a7a212c0011e250f8e00087f887a7000477343d18002170a0c4c001031109f60008e86847b00043ff420f80021ad2104c001041d04b600085f71765043e018895e8157000411886790cfa16d47898566800f)) (q (ReplayFast.packedGroup 6 0xd6c546439588f20a8a002c01f02220adc0da8a17073228ac78283951e16001223cc0730847004c40c440789de293a151cf51036a0ae45198f510546108c08882b9056e06d42e084070a02241452b8a09147a25ac4b086bb08f20e9c50f8ee9142d14062e081b5057228d42804407854617040da82b9146a108c00f8a57147a16442038e188b83108c5cc42a39ea20ae40da8a3310de108c0da82b9146a0adc52b8a09120a140435d82190f6a0ebc52587670b82035c76982a3048e09246448a1e906f285c1d3896088470ae40da88371ea221bc15c837b123e18dc1be811108461f0c29d896a884721bc4e782b906f6247c31b83bb06fa06d436087c30b6e007c1078f0b0cd645e452b8a4514a6292c51e85910846392a4e7c86f123e0ae41bd816707760df400986c10f863c7c5a6491f9ea221bc19b8501923e0adc0da8a571412241452789cf0d76086431083af0ed61d9c3d187ed1da6137428083df18062d545254a078d822d32441ccbb04e6220a4e7ca57120a293c35d821902a23d9241bcf5114651f7e0238a1a8f2f19e41074793843e02f4082474b88b60f74335800f0f09119e66c8e3f082e38ca088cba30e96044403680730b6e0f72088c111036a0ae42338a35056e1e6409090171632247c700474b82221972233c11108ce197632e827104de337232ece0304e6332a233c1110d8e0adc0908f530c521972090c9cf04e2098c6d9411188ce04443c9833705720adc0da874b048e2ff45aa8a6902411d2e0888cb68bff1aec1e1446782220adc5d54123806e119c4994121948228b45038a390d76300c76a83c2822304845aa8793036a0adc7a8811102462c644238e33080f16dc7854123a02e28f46d784071cd1044609080ff0f2606d415c807306f60df41898b1905ce247c71f8e691a4e2dc418d871b1bd21d2c08887df1c75048602482b717fa040c3c981b500260ae47a8812106fa0ddc039806d077639a40918846824310747a882b717fa03f40818793036a004c41b8e691fda211c1b1818b0f3604845d4855d0afe3bdc08e84c71fee0c3c0d782e4824317fc1fc80971fee047c090830f1dee17bc37547939ea21e4c15b81b5175632dc5fe8a6914791e4e5c7836b056e405c0398f51036a20dc7348daf0f2628f4203c413080e38b23c9c0730d8e1e4c3cb8b919722083a0d5c1ab1fed2eae20f8bfd196d2e3e5c783bb0c5a1b1c2fc8654971f0ae40098b8f06e92e967668846974706d45d0cf5113552e664c0860d802618325cbc823012e3fda5bfcead1c3d018e015806296e718c42c24a3596e628d41ac890896e70d6c1af88fa8e8b092418c874518052db6123825b084b01942124b6781b2036c7e84b638a9a2ff47f543d18ab6158431c83d090333a2440c9104800b291450489ab143e292c0028a5296c3107c5b18190923f06d47a8871e8af315e448f835b12592bb63188e94956b31dc89541b58b6e06d2205c295156a34cc69d840b19392ad61398ab5192d2a861168104939f36741338e0292bf004c0ef81e100623e2a2f8c2911981152614a828f1a190f4e70082951a3908f60fe809b1cfd06d62f285e3056e0ae400981b507a60eec4af81010b3615242d88b4d1e6e18c429d86ab0bee19e43358b79080a03ec08083bb002603b42c28aed07ee04b426a89b30be2208c11e82e712d632dc8a88e3f1b622d8466c495f87a60eec0da85e3056e0ae4009879d15423aec1ee8bab001e3f5c2d88f511e0618c435585f70cd61e144b5895f159a273c5fe8a68954306d488283d3077617942f182b7002616c45a686310a761aac2fb8f710cf219ac8068b7915412cf61d189649543157443a8aed06660cd476e89c7116645441b18c3709a9273e43a89ec92db0e6c1d4896c936702cc05c84a490eb32dc415d12f15420a4c43a43d3836a0f4c41582251679245e7818515061d20ae2d883d3036a0adc15c801316da166c2e883dd1da23d4465a800f0c1a436c7eb882b12e2245c4e489d3136623ac4f482190d760ebc3b587551cf60b1c84b8b97139d2cf62cd8ebb16fd0f4e0da83d3040e2cf478383d320520ae40da8b3d16ce1ab42f2865d0fb52d9e5fb828f17a12cf65e0850309a6051c81e43d3836a0adc1e982251e6a2cf478381fd220a2c9c7ec8cb51e0606542698fdd028e270a59ec3d3036a17942f182b900263cdc59e86790cd619ec0658f2306ee089409a80fb025a051c26a4b3d802606d41e98f3705720ddc2f2841f0af6051c59e43d3836a2db41e9841e92c70e6c1d4896294df34541488dc28c1b16c42f2918b14de17e633c86aa87a7179415b82b90026175c0768bfd0c1a3d4465a882b07a60fcc2bd91510cf22d9a1e9c5b10bca178c00983d301963cac10785f90ae2146484b8de516e626e44dd89b1172f0e6c884460d8b6217943068a6f0cf215ea5cac3970356213c1c94b8b9ba20a446944b6d8572004c79b837a836b14440da4b3d8bca178c00980cb1e56083c2fc8756836b40bc5ca81b5077603fc2f285e3056e0ae4009886f0b622d343188b8b0d5617dc29d866b201a3dc45cb486f80263cda252c3bb1cfe0084104811f066906d681781b501fa040c2f285e3056e12947eb8f71012a2cf478844a5836a03fc437882b1ea20adc80b82b906ea178c00988b30b621e645b684a522a121be15c81b506ea) (ReplayFast.packedGroup 6 0x19741d28b4a937b34dc497c2951c651cee3d3897116fe26f2329c5571996334c17d8a168c37125445b46118ff611ea2fccac11d2905ee0bd83e3877a0aee5d782ba857b37d41768d8a82f70f8c1be837b02f601f400282bd01fa2fcc8ab861d0f862ad415890951d2a2cd481745ad9dfe11fa1f1c3e30c5a45d21f1c17b17e60dd430d807d0f86289c07e8103000a0af41f1830f18ee0ac484a892f205d14560d3909487c71afc792851507c6083c158862b07162212284c6df02521bf221ecf250d0905ee0bd8799087a001415d85ad06f61c0400985f9064618c42d28ae700660a7a21ec50906f605ec1be843d002616943e18ba2887b05ec284873b06fa0dec162806901fa0af43e182b1174210f2284c6110579129628484a48c2305ec3288653053210e430847df9bce0bb46b946118cbe2d922d6c651006601d42d686110bea28ea2d6c075008e1c0414f8013146e2b4415885ad0fbd05ee0bd837d15ae2ec2576c2fb21e1247e01785550ff11eee24a90f28d3f1a7c45e4365923e1b720bdc17b06ca2ec415d85e306f61c044108013006601d414f804705621694576828c8d8f0a5469c436586ca05ec380801317621b1c3dd89c71e2a00cc8c582bb0b4a0a7c5734bb182f60b125d5ce5704ce36da5c8c62b0f861afc5c84b15890e2a120bdc0ff02f614b44c9417b800a05ec35ec3d520f905ee3cc8bb106f62c640818bb106fa05ec7488f950d3223c216bccf108a635c20bdc0fd0f322ec41be87c3090201bc034801302062eac010837b01fe015489d817b061e0b5c18e831f0fc617dc58a417b87aa001419b81270992133c7948ca902f625ac7198e2f1a4a38d422a878282f705ec86b8e470d7a2c5a5d8c00501fa01a477183d5057a001415888770bc12ebe00282bc975709f408d830e96cb098415e450980362d9410442d785ae1d5a0bdc56f21ae05ec2844ba38cfa19e45754ba1863644ac3ab80aa922f41d423f429781520a5a2b7d03521ca14242438917160d046e08d856e97332dac0654a518b8a1612481c23106421bfa474c62d0ca90ce6473833911d113ce4de835711d513c627884f314a22422279c4ed09e6240a520c9a31482163451f4b8f9ad60bb46f1478986a61e225b8c56b1ef609025b2c335035e42ca2d3c5a708892d7650888f706b2266a540d0e10bea273608f811b16ca0b7a4e2ca8d138a26f42c68a80938b16444e248fb91a60cf44e6434d86a60d3447d491586a60d3419d891496ab26bc5f088e28caf1afc32b4b51951a270c1af8912878f1b141e345ab8baa15c22d3c5a70b551b7e36f893c969327ac4f7848f113d283e5459199116d276e5f288e2924b29942b58f788eef24945a8877706ba283a3bbc77713b52d06589837496771544581426184c228dc15b4a5388fe204a51dcbed06e923f63298a528bc31afc56986548857178421544f1947623f42788a40933326642984b259a6e392422a8e50964716345834af78d7e1a12575c3bb1645280e71a8d39037e36124eccd3f037e362a478c7c30bed10f61dd887715a644aa21dc43b11e2280c4ec443b887a10ea4cccfdf1d1d26564648aeb091e2bda4a7c3d51489000e2b580028dfb260c37e89948fbf004c03a87df0acd0ade35f82b68d671acc4cc8591129d204e4ff881313e52bf63fd848094070d7450145798af244f2579c45b205d2b4e33e8ab98cbe16e253dca47134a16345244a538ca2197c11440d5891203524b1c4871e750a060098280827f087409f495592c6255251ac57f1d0928b62088b5c85731a6415c4963874a258a50dc5b115a5278e1038b3a89f71aec27d41318bea04c239bc6c50f7905860b08736876b01441da49cf8b62004c2b34425848e1092303c60721e9177e35c85de8c6f18dc603472784da1c9a4c9c013164924c60098f8e924311fc5fe491f89123f8c498891789e22bf2443ce171a3a114c708483785f20bec6b64821801e3a2a40eca35226d1abe04886ae8f2f2d248084431801e10c23a4c7970e9111e640e882106a211e44f8482193aa0d5455c481d937e11e453d48198ab61ed600a8eca8f2f24841ac835f15891d264eb8a0106ba23ba332d05f1ec5181e44390e91039170630389e28adf047c104453d932635dc1768de8803b38fc66c801d1c55146674084e68a0318ac7fe444d8d823cac0658518880f2bcc1074399a31645d21cac56f044a013c4108eca857308c4350863107c50ade8c5879716810a8e0278eca836b11342b3418f816602e40104111943e092450440c9947a101c4824005836a2e847a88004803f073c3ce4005857206d45198111036a032441b80c9072a0a8c1128111056e06d400f80050776056c50b839914563e240d38f0509f214f478580d901fa41dc1e240c98f8606d415c811110de03241ca818f147a25ac4b08a570a7608541ad86bb0b22187c5fd418f872a032443782a3044a06d400982b7003e0504332818f147a282452b8a1f1496164412480190e92300a1cac0c905460adc039841f17fa220a064c86f054603240da88470a0204441ca88368a0308940a39005026b16dc81740c990de0e541518111036a0adc039841f17fa32d441b86c100260ae415b87c30b6e0d8c09a8fd9006e416406481470c3a022c2818916872b0a8c0da8395108e05740a1852d1d1203fc0f04479869a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb562e9834684eb05c413a42d185aa23aa13ac10d026609d42a782d111650b6e4408b7e85a7004c2b742d18b3609d4002801305a20aec2e485e509420ca422642d1856a2de213ac5d7021a04cc16885ff04ea0aec14c82db12e21f6c64485c919c20fcc158860b0d320ccc19783fd05a616b2305c5c907e60ac464480130b4a2bac318874b066611fc1fe42db8af20b6a13ac2e70d9e1c644418275056a001445984671d4a210c302c2951a6d09d644180050bae22744a480a31a82340413a8c988bff0b442cd434781d20ac216dcccf1b4e25c470f856b0e4d0b564e4834b13d10b4609982e7021a0b443a4813305aa043420f85e3056a1b3c00988b3079a3dc42d281f305b6159c2bf853a85ab043409982e705a2001401b834705761f6c2e482d5053e0ac404684a0868f00143678719068d0fce64482051db618d4199434787aa031a168c4050bae333c6d391011c3e09d62b582d10aee40da135d0a51c2109a61a3826b04ea09a4681410d82e2043400983e307e645447f78cb50bc617942b7c41f0b062d3473b454f854a13fc15d87e905122064143444d802a107c323893487e7113451b84c90a9d0ca620f83f31cee0ca4751444d996a05c486d83e3021a004c2f18b6b0899153e09984c706210d961b290348a03279447784ef13ed13fe15284fe89bf083c2bd863886a70aec16280dd05610d1e68f8c9104da33ea10bc221058905d608d82e4821b05c40868133042e1d241a38175127e0d2448c87e9123a1f9c32e83a311bd05d60ba817306a50d1e1a3893f069224643f4891d0cba0e8c0a588de868f0d7c1a38a9f0fd22ac43f389970cb9085e08684df127a05c449f858d196a197414782951b92423c68f405980b2085c37d44df89be04cc1888133021a05c465a84cf0026052c2648a371fde43941ea85b9041a19a42d1847122260b14512892b09861db42b787c71e3a176c2de8b2289bf18740994355981a13a21a9c27119590d36305854f0c090cee4908f26821b05c48a88a0111de04343218645069605d40b98cad13960d34676410d93fe23bc0b88a0122a2436c099861d07aa27b419d91310f86275c2a5821913e6043458d433b91420b1405387e7018e05e20b8c695026720440b8835302662dfc0b889aa826720440b889ab0e3e0d4c099800506760d541ea817f09bb291419fc8af0912292a0bcc88d1a4105c60b8817911dd05fe70c8273199905e611b891282e320440b888d302f20d5c4e14179902205c44698a0082e30cec408813302e205fc6678e1f04e6001470b841f07be3b6445089c302f227dc1f689f3091211ca0bcc15109ba1e943b8870d02f20be409485ff129a1f9c4eb417f999e387c1398a0082e304cc408833f02e204cc408833b083e05fc65a8a371cee097426f8ea30a7620020b8c5010266204419d8005114245441aa83d513e627b42448e19199a18fc0b888588a032044546823710222802219c2fb1bfd0cfe3bb88d322a2270c19f82b508650d560098f930b8e0fb42408b2901c60f64010417f900e4542099c133120a04cc52a881102660d4c0bf8b7f135505fe408813306a61c7c4d58cb5146e295c2c6835519a104ce0bf8133122507d60fa8f0f058904ce0bf8a8b102205fc54681330b1a234c70f8cb519a2201451b835582e213246b5417f846e04ce4e1881106aa270c099817f13ae0e94700417f8266270c3f3894d07563802099c81113860d5440889c322a20cec099914f08662c641ef817f11de27fc4eb89f3074a08644b1847387aa27b20bfc2b3140227fc4f986b9114211cc3c587d5230d04ce408833b0266270c8a88a0111de27fc4eb89cb0d720e942ff876b0ede1d543898e7b058e0b244e8866d1faa25341ea89ed033e05fc4fd850b095e06cc28241338266270c47787e7129a0eac26989368267140440889c322a20cec47789ff13ae0e9410c82bb07aa27b44b1813313e5140640889c314021f9c4a683ab0c810cfe28088f3067e239a280c35711f50ce63c4833885d30ba417b8df886b3168c2614341922a0d64487834112190d661ac834714e113ce1478e0089871fec0ce434d89963a7219ecf9d19690cee19e887b067a26ac19e8a1709860cf45bf834d0c2e0cec365865889870cf428080c8867b130c4e184f31022130c86d833d0e8d13ce40884c321b60cf45a544c3902208dc3d384c316fd0cf6408833d21b627942798970867b204419e823709871e9c440433d90220cf45bf8fef098628dc65a433d8ca60cf443dcfed06a6333c5bf887a867b194c19e88f7110213ce4e1835589e623ba19ec33d0ca623dc4b8433d8ca628ec19e88d3125a0d544884a3b8ca623dc5bf89e491ef23dc86d4a379d3a39dc27184e50b0230321f1c3b707c5220613788808ca7185c329499d886609645fe825b02ca463247bc2370f4d21ee2ab89af134600147dc8e1e89e70d5c500435396aa234c484835511ed0cf627989e886770cf41a9833b11f10cf6471833d13391cee06e8f208ca728ec43d873b146e28ec329887b174128ee43d8ab51fda1d1c51d4ab596a22d943a34a37800a21ec55a8ad716963fb48988a3690f721ec57b4ba196962d9611b90da96bb1b3c38c4b4b9c020bec7104ad78f4e271470f4a37946e436a55ad1310eed28ee47b88d31335276e08d82e2869b2d741a689da946f) (ReplayFast.packedGroup 6 0x3c8409b9096823f0b8416f811f1e0517ce3c285f29123255453b8b3d142122360518a1490ff029c44842af855e3c82403c80710fe00d45d681d7113a074c82182c520ba0edc3f380c5111a0afa43fc807058a088425081a520d920de457849514a9201e5c98143058a1f9c1bc822107c60afc5c9820d002614b47358e6f0392201c0ef8335034a094c1288149124d15262a48b8a8f0b0a541478d08868f32a43c285d3068e005412f47ad92a220dc43f479580d60082219c6990f290bde21982f70f592566876895921dd10ce21987ac92b3190c3228e5a92a30bd417982f71af90a0e1418e109297389470e863f1c4524fe6c0845319ed24f64b2835d11b1222608d82dc90a3222442845d98b1a1762209c41308cd092e6c18e4f021634dc1258e528417082c358872a8827104c20a8cdc92730fbc2e7847a926b24d416f49378b420ee47468b95126b0eec18f865e90a321446bb44018e5611f42e78400921b243453f492d89ee1c12494c91509ed24860238716923b38cc71b863f1c71246672c863f1cad233623f8bfd1199245607187fb0e55225644a8985091e25fa489c02d005633ca461ca5b118524460e18a048b330eec2cc490f81c61202486ca8b092e22da485c3b905b910de01080e3086d23ee2bf8f8c849715ac12543fb81c60fec23e48eb81de0732226c1d3089917f616e85fd072d070e0e181c519e5172e24085cb12151f7e3ef82f905d6355a461c8eb15c2125446148f790b2101a2eec6b90bb90f1e1db83c70a2e0722479c951014a228a46acba306f5057e2ae8edd02bd233623e847b01ce44a227bc4f713291eee0ff81f703b10e3618e831f04030e3410082088d2739dc3498f2689ef1eec466848711a9127624e89ec81c7038c27b48eb94b62b32473c705186e1f3a469c48101c61e12454d105044a04145b38190913b1a6c49c46ff9fde220a12bc01303c239bc73581491fea095c37f45858d3616120e4c6990391223e87d8190905320a41bb485390a632da273c79509cd1f3e3e790e68bb31ae42ec864c911b2f3c3fc488181363a0243dc63f2245097673b825d15d521760658684871b08241c689da90b31a8c5cc485385d60bec66482731bf920764c48e9d06ed206634c88188bb716342ed48198d421aa420348139cea0b840ab8190900f07847808c368fd32f144f181908f9f0bec6f947c78f8e0bec1758df88f8f39041778de88f2b1a8435486ad080d1e2e4e682e08f133f7c73b82d48e8f0d8c1b0817a89070b5473b84828e4f15ec2b3461b8c362a0a382caed10a5186e30d8a8a8df7074c062469f8ab6157461b8b46853f0a7c15d467f92da2a8c4ba4675865e27b213ac275115d19a646480a31319197608489a48cb32be42768aee812302443ca4653817e02dc73e4647822e170a29ac53512f90bf617e8b6e8a6b29ac29a41098212252c051889e8c1b408c5ad87c08c17171c083432f89262282196c84313c908f6197832d0c6208142d1823c8bff081411e41db83ee3b040ed456f90fa19e42bd89ce8a7f255c05288a889e721743e7444d8276073c0008020860f0c1c4f6442b8c26159a1cac3a70c810d7e185904106210d5634f8ab686832c641aa433986820ce4810433d9402275c1a889c2860f19fc45042839c2618fc70a42078b1e296202cca4700b2290a0cbcee1058904ce06e8aa080c301847cc8132826f046c170413380c23bb428f8f9f05890186408813300c226aa011c15d080e10ac354802322c101860308195028e050c10381331de2004c09b83071e0e3f440ad819706be3f7415d82831e05065e0308195028e081c09b8f0702b60d140ae8143032e04cc778867d1ce20cf4788916912e225647004137802601840ca8147026e050c103819702660e541af8de5058a0aec2f185b10d82213c5a6863104a63d521cac06109a606521afca8d128a26ec1d48640867b00141ea820d0b72156c4bc4207965a01820fcc2270d9e0f320cbc1f9040e065a16dc251057504ce09983e300c20b6c3828ef9196a183416283070d7e2cea16dc13307c6018477882270cea1b2c77c853f196904ce16d82bb196a0a94009813300c2065401c859b1d76116c87d8f071f210b6e0998061044e3b3c0ca82db174a051c169c237109904ce65a83e300c23bc40998395050b160c20f413382660aec65a82ad07c60b142f282d284d30a14158417187aa410a099c0610cea0cf2030c35f05b604cc34a817104d201847f6871f1356295416283d5148a0aec030881d196a0ab42a587cb02fd05c6099869500c226ac0b880610e3e26ac65a899d056622bc1348a551fda0f54522849502fd0d7e03089aa84d309a403082db135509a6099869507c601847f689ab04d20aec2e485e505a632d2134c0611fda0f545228005115e26ac38f86cf056a1c644ce80c704d209d6052896082e3295c1af890480c305c4030410d9fbe204a030c10d00c204cc13a854f116509d608682db00c209d400988b307a6169483e845b137a113489891050fb60cce3188332889b294c15f43fd9fae22ca194d07d20aa0ac2084c0a9014e223a080c2bf22620aea030c275021a04240998329046200dc2cd8469101a08341fe8061020244c4261841f0fb624a4793406180c20b121fec54f07e713cc6e3432984ea00dc2349055101e0d4c3f39131018d)) (q (ReplayFast.packedGroup 6 0xba44e285591ca50ba61748de0884711d4002812b00e601b407c822503261354188815b03c6057432d816b0846213427344238cb6135a1ddc3bb145d04ae030806d884603fc211806d00ce04ac0a18225050114461f182088847108c095450395062c54545412b8256062c00981450a060f544548183044a0f8c59b450d96fa27b2281c12b0316004c2cd88a8897f2a74245c48b15310c4e8a589e4833f260c559819f15b90566821885c82af041406e82ba82570c4c1128013025600dc41280b5165606440ac8157200a00142cd820d20862452259c5fd102512ae43b8328894b26bc7dc89a2862704ac5c042bd948a1f2c52a412b80e604ac0d7c465205d04ae095836306da03e426a8225035e12cc3fe87c300260f8c0368ffb1fee089400284ab0f3506be095800506c60db407c84d5030a1f0c1f181af046608c41a941af857a01b4033822501fa0aec08e82091fee12fc04a855d04be1fe2095c0f909aa01cc0368067044a05ac00284a5002604ac1db8367045e078c25884e7109a12cc7fd8ff70f36022c04a889d12e210dc2ac861f0be6254a095c013094a03e426a818506ee1664189812b00e601b411284b31ff63fdc3cd897d035e200431b847f16a5139e3ad89c51cc636347968df6825708947ba80f909aa01cc00284e70a0627144268e631b1a04ac6fb450389ce01cc00284d78eb6135c4c544e7846a0af476e44ab812a0d4a252c0f9086b2b243c642bd844a12dc3f18ff681f3134c07c81950a22185c30e8195044a064c7b4815b02ba055c039800521c22cb41a282bd171e135c29e43bb84c636f215ec9c5109a387a0d5c1af035506f677b87e10dce139a07cc4cd09a606f407c81a51dea03fc49841bd844a3dd430e86170a06133426384d3000a06f41dd8377103a056c0c8806700da0af43cf884d09ae129487542bd86ee001440482bc877706f400286170a0608947ba86130c3a133426384d302d60edc36289cd057a0eec81784ab21d6135c77b87e10d421aa43198ba9033a10d4009802289af45a4501858d13f912ae4e2884d1b22397c6fd84d70216212425543bb800a134c26685030c2e18740de8613139a0af41b382251eea40143cf91690c7232f415985d0857b0af44e28e60837b185c28182251eea184c30e84c709a614341bb881d02b60644817806700da06f43cf84a50f3e0ddc1dd80ab166a20a20dec3770c0200140de88090a7906f64e28a8d1516270c4b38a7d1b1a06f4833450d8a06131c26982250a1a3bdc3f090050092278c817450d89a6131c28186170c3a08947ba87290d8a00142668613139a27ec425850c94072b8458684ed162d27f62c78ae28c73134c1128f5707b618e2286c22510c6259c544884d0a1a3bdc3f0815d200a139c54186e78c662ea402484350dcd27ee29e89c512ce2a246c681c1163e2cac6a04729899a131c2698b771d2607f40ff8ef500261ca24e6c367044a273440949e388b61b9a4e6c3b7044a03f409b4809846a129618d831f01fa0eec25246399012209210ac21512c5140e30b84d300e63bd430982251eae208c802850307aa001431c49c99d7a0c7c25a4111822226aa4dec01b096614622f6cb190bd9075606381d50189242e2d88b73132918e6821863915a50bfe69e82ff19e5213e485884e8df7031c01a86fa8e4f197c393440787c6101a4bcc3b11069251e1db836112f118d604480ea836318d40d8439f87560e7c4a343f1801a005c1f849bb888a22022c2c6990b090bde4ac82f7151924f649e8a8c936732941398d7a8497092c719426fa2e244fa0bfc17f04de09c46734125856204943fc49a98b5225446f283b90a71269e1f78afc8127024c57e48eb9af6353c6528cf10ad623aa4cbc88109c90bb64cb81c105d9267675b856b206d0bb61768d12932f0bb46f54915883e245420149958776281a417c82f107116a67ee87ac84d300142dc40e181c209a2157c5a9055d21b611a886c8c9308cc557434b869619224c4c21f1365217e42f8fec92fb08945cb4975a0522ce2430c23510c11e0e3c18fee8b3b1ab42ce4971a05e2e0a23bc6ad08ed256e4ad8d2c92db0f5407449699efa077c0d2909492cb1cdc7b8495b852237524a8c7ad178a37921f8c3f1121d244636289e0910307f4102888090670e844cf48079f16077a33fc3ab12aa0e7c4b44677801e430a0a4c1490276008230fc911140507d62d28f2e81d307d40748b33058903a68218013100e03a2241c67f12b50f1e2d290971ee1065e05289a481d3065c07443b1a28620ca074d07d041a07d41878951058a0d844b286c5076e410c00982bf01d213dc2f985b920aa032c32f86850c3e18e42858a4514aa0f641e384c1146e0ca43fc80e505b21c044fe89a7135e26a41d8899e868f3fa45c640e9876e410c10682bf0792120c074811b0cee0d1a4b2d05d018e3e241724917922e0b5241bc8371489254618881f4925b1b0c87b41f58026410c0fa8807858a1b14267885c840325144cd83a3137107d61008807018e410c106801303ea0f642dc907d0196168c16283b70d8a0d9c11386850cbe223c2608639083a1f820fac1f50326089c16249278be60f144cd4201858a3b84100861b100e031c83e87858be6285a100c2c50d8a083425887ad06f20c7c18e892d076e0afc1e485d301d2080216fc5a51ee2) (ReplayFast.packedGroup 6 0x3822020cda322be381c68d8e191b8a15ac015804101060a44120827f0e361c7414d86d50e9a1b6475a824f14ca41347df84b90bb90b3e34b86a3079a0d4a0b8d019020601a4002817115820a942a79077012213fc1e68f53064e0cac34b855b17360b3a0b8c74902e2204480c8231061a019c07f810301fa01a4037800510920acc3cc8fdf16320f542dc86190b4617fc1048f8b1096221c38f90e514de17cc243812a90971e0c2418e008e93040c7ba4619908a3c0a304c067000a410c232844f0f0616320b8c06904be00140b844fd84be15740ba430d861a0ce619b9130861b019c1868f990e910c3619b8067020603f4034800500260f8c35f87390c120ce427e87c30c4e18641868353023613cc1724619866e1afc39c8b3b13220ce2186c06707c6040c07e806900de00143e1861917220d4c418802104fa0c32424cf0f057520ce4e186d180ce3afc36886cd058920c6548809084b71a8434c842504b50c7e34c831f109d04e629686c50442052c30e8acb027210f2416c1f9057d0d6e35d835b17f51bee10286fb018a00bc7ab44f1908e1f7427848299d761352413c8d3195120662d1845b1d760f740078c6909a9138e40c84e2903b0e0c1aa835b060d043616282bf1dc20432409c7471e29202615f85a51e42041411582ba900f012420e80769003116c2dc41fb8ad609cc5ba841103f5195e316865680f301e4033807a8ffb11a486447e590f2208234ec06702f60b9c258869d0ec73c3400f445d88ba3a5a39ac7350ec5172e2e58ec88fb30df474d837a8f17086c07846b180b6227a33bc58f143105260ef81a5029118de35486b115a622722fec3c9041116364598160877728bc13883ba89af0a446e444d1996e2bd443a8cbd038a04f216fc2df085b06f41e34413876e019c01c869c8723019c1be88e906e90e361d383a5027904fe018813f00e906060ff81a70b1904fe0c0813e86070e343c5416183c2070409ec77b12c1046602a8060822b04541ea81130fb200e411583b700ce0014181869d01ba037c08c813d046e156208cc06700720c0c0a68119076e08ac34e80dd217205843ec80c9142e134c3e34303845e007a09dc4d30f9d045600980050796134c0ac401f8072004c115801f002a14b4403401f87960acc08a801f07fa04ec1db84cf09a63df42e187c7142d007e00f84cf09a610d403389931fdd045626784d31139007e0a5801f01fe08ac181811512bd0c0e00f82b304560edc21680450092069c8c28302803f00e4009813b0456007c059882c803f00e4009813b1ff608ac1db8e81003e0822181c0670c6e0de20b0c16116c60de209ec5f30bfa19dc7eb4113899e044c01c8005056608bc4f289ab027a07fc06c80db01be03ec43686ef0be60f5489c413d827a00e408984cf045e2794009822b076e019c34e89930166113407f841e827b00e41b0836f027a104c26783030796004c7fd8309072208bc03390db056608ac0829017002621643424303807204f4267822f05660c2418183cb135613441c8c0ff072113461e388b288270d841b784cf045e26ac03391510072004c09e8ffb05660c2411583b707960e4407f8885082602544594391802600141c8846902b113164ff86b91401045603384c51d3a0de4365862b09a21952089c40500ce133c269822f022a044c5f980ff0566104e1fe89aa8227101401c81130276166c1c8c22b002620b208ac06721b614043658ff88227101401c822b0226004c2cd882c8227134c11583b704fa044c08a8117027a0acc11583b701f6135c1c8820114d22ff420984e68fc73b844d547cb80ce3c3438f479f9fae21d2245c36902f50d0e0028e4d00ce001436f8343220e122c54b475b80fa0182394c02b04811b9e1b0843c8db7004400b80788d670db403e443d887a0c3a075c04301d51a7e1fc868a8cff13044cb425b8646096a2f8c7e5052a17c2027c04f10ed19c62a78882844b133c112463995b22a5c8688aa88c67256c31f914c8293004c0a445fd9cde3c0424841c1838233d44ec41c19aee349c0e08e3c8bab004c418874e86b30d642dc450980ce0014284439f91121e2c0d38671073e0e5a2e8c9191ca116b610f879d03b1166601b893310d505a60338005057a0fb438f405180a205a2169c4111a5d06f618e81bd041104ae169812b12de0e6c4bb412b87460ea4552406d92aa01b409588908b1b2d0c15844e78f9e249a26bcf210db61242189c31313d912963598949130e16344c244238b5a1e2210ac94913be279c4e9901b042a27721cfd093131e15843c543958cf219f426f420184020e7c419894285d30acc4b242d3946225741ce8a28844b004c0658af6840f0ab457f41bd812a0e2c84489da823f17d408f4137823604dc2ea884e835712945208fb9040d064e50a89bf14ba29cc12488348257288c1d0895681f300545af406d8cfe2242033c067028601b407c80ff032903e603680670a5a209a039ce7d1fa2064a033c12b00e640bc294812b00e6108c0c084c900ce3bdc34c80130379019e0958423028e01b407c800500e6196c23a806701fa116c20081ab046a1e7c17441ab8256019c03980fd080201b407c80050cb6060411283e30412051c0d582d31f8e30dc34f856106663d4c15982f71c9a156437e839521f90b4e32d82e922d20b4c42342e98cb6))) (q (q (ReplayFast.packedGroup 6 0x35b46a5804700ea06340c282af06060aec15582091f1603041778cf6855f0afc16282af1fbe0baa186c0330006011c03a8f35129d0bbe6c982df04e235b4019800304ce352c0238075031a10746c48b9d05de3cd418182bb1fbe35f414a83d509b90c0e15a8367202d0bbe04082c5055e2334175cee106da283a16fcd93083a35fc6c48405000615ac167d04d0bae0432164cee114010abe17382bf058a0aac15683cb010e12c2136c4171b1100f66a58d890592113c16f8037007a175c2cd81b9901a08342dc80df0ef6158c82e8928807b352c6c482c9007a0b7c01b844f004e105c2b5887101da2eb41678d52807b105c2b5802704da00f40dc82af21310b7e20b856b004e33dc49f80ef10e2175c04042c99b12105c6a5803d059233dc07781b905a70a546be42c99a96362401b8469101a203c6c08d5305920b3e1478d7c859311a420b802704da00f40dc909901da1c6c21487750a42373c23684dc855f1c7424a86d68537325c1698d3a852715dc4ce427f8a7e02941ce88a684fb03bc2b6424f916e123454241c38386078409e40078eea1b5401f846f000e0fa2120c1d71d7108fe11e871916ba1a6c3fc82be847b0b1415d85c9056108d65458005116d07363e08b4303b106fe10e801303ba078477a808b034600bc3ca4171854e0aea0b4c47b055e11f20acc1a7043a1edc2308fe48107000c06f879d00d305a403283d5000a004c0ac86c5041a01a483e889d01063c9c1a9416980ca22740e4801301be00142a5881707aa32a483e83d9110226f47fd84e901360fd206fc06f01b3019411f8435113a0724033800501b21b141bd837d07aa410c06f8bcf11a2202c43540df86a63a548c440d980ca0f54009800502b101a6002835880cb01bc034867b0a52000c0328ee316263e72032c24700ca1a040028ab9015b019c191825b05660dea034c0690107000c20f406980d201be001806080d301bc3e18529010601a43e1800520fa0d4a034c8f10f8614a428f8003000a08ac159836106de41f40348081146a06742cc810501b202b44d591390be502b6001879f110605a41e24083800a0edc814835280df1a04037822b072101be33d868100ce41942bd8529000a01bc06d80df08064154381820e80df019c83285290cf61a0400280690026000c04083d9020a130c39389330b3901a6294820c80832a0429e40038006019c0bd80ff0f320104227806900de3b84002808120fa437c45982bd22aa26aa00fc06702f603fc08180fd003e104a037c44f00ce05ec159800520863d4a034c067000605ec159806901061d1c12c8067000605ec041836f0082113c3cc8013079603fc0378005015a02043e185b9208608344a3861d0cfe2442056c041089e001483e408380ce000c0bd8ee10f320f2c041836916321f2c402823722a1020e020844f00ce000c0bd8ee101fe1e641e582b3076e040c07e806900de00141bc80ad010605c47718481010e1a74281878482e3019c001817b076e01042278379000a19442f0411d8c3e04f2056c62b0c7a0f9a043c5390605010604380408107004c5ab8831108a13cc377406380ce1e640df90de80830104033800302f63b8407f879907960acc1db810301fa01a4037808310ee3d4c80b86550e8e2c6448186088083019c001817b0f320f2c15983b7020603f4002808121be16ac02080630107019c07f800302f63b843cc8013129e20d41d8811d0be5018e1e3830505bd01067a986790849000e186806701fe040c20280410006018c3cc8e0d1bb6381c68b8e090056099c0418e0f099a382c2a1845708e5025e01582912075020e177887a80c7000c0338171061a1e646cf400382e20c3400180ff008201bc00980871b36368c6d58cfb07be00140768d9501060a44040823d21be3684229846f00c6287416486e080070f7c0208171061a03fc08180fd00d201bc20280031a362d6410180ad012e3464852877d0dc6304c14c83c6815b03fc1868041000605c41018103000a02b208ec3d5053502b66828d111a2a0dfc14780ac800701041868405000604740dfc005010104766ef80ed1bba114c852846f0ef21e4424d4003800a1af400140978b4a08cc04c85311dfe26640108fdf08be047484340818b462002001c3df061a040c07e806900de03b42028013012e37145e88dc91b860a5412782eb04ce09040318003010206fc010827d1a99025e1ef8171061a03fc0768405012e29bc6ff8e03024215ac12782410399025e149837f012d02b61678393133d025e0208171020600147cc82cf072628aa020c0670f320104043c0050d7901060b8830d01fe01a4037840504fe0104043820280830f54202830d02e203fc1638041046a0a6a043c0ff058e010408180fd130208d408d80210102019c076802b010e36ac6cf8d951b4e15d414880ad00c61bb417386d50bda0c9c6d284d907ca11bc6d080971f32221439c8782864f019c26384c10cb6150c3c140878056019c07682671b92383470f8291010e02b470986ed0b46116c36a8f991d6a0e64763429b81fa00147cc820d15fa44e213fc44f02e2040c07e800506522122127c02b04ce2492120c30d08ae05c412782670481093e6d484cd0cdd0906186845704821014127877d0e4a09fc2c4872884ff00144d6424f800a0bc424389ac8483382c2668e0f0c7e) (ReplayFast.packedGroup 6 0x19c0bd8bf3144e040c18881892129025605d85a50e7641f40af806704661f0c03085d5012a19ec3408aeb04120dea04ad07d02be07241438095200641f41ea85a500ce057c83e85d500c2072414382e9012a1f64144837b01761f0c04c819d0416436c7f7826d196e094c8c78340850f057c83e85d500c202ec03382868417057c0e4806120fa175405d8067041609b4143cfd7212a0acc2fc837a84db057c83e85d500c2019c04a82e90fb225aa105c15f00c202ec17380ed0b4a38fc7208cd90ad207ec6d8846712e502ee10582b301760184121c06706e9082e2d2873b20fa057c15d822b221e259205dd0290b4a3cbc05d913104560acc21640bba0fa08cc59a80bb057640a403385a504660aa41528333066a0df435f8b130cda425400d85c284130acc1158fd90209072e0bd85a50006019c1598bf8831308cc213830b071613d20afc15f0006019c2d2823320fa3cbc07f90290c2e3da433c867d02ee19242bd8afd003e08cc26984c709c63fbc1254177a05221f42fa82a9078d057e03385a50466185c030815f05520acc46a415f8b4a3cbc03086170cfa19e4341907d1ed240a403382331fb20f1c1458f710a6217d41c58305001e006c7de8f05085602ac0c482e10af62c643088b7b083e057c12581c10df905967708acc81930204261407b9ab6295200fc003003e00cc033807b003e0324033879909d1032600f8003000a07c40339157019101ee0b2807a819316d4219401f803e000c0648343000a019c36f8e4d06ba43f41a78b210ab1032619c801f80aa001400180670dbe032400f8e4d02ee08642778f4f0e121dac4958055000a000c03386df0192007c7268177043213bc7a787090ed61c1c3d08151160a12f41f0417780ce007c0bd80ff0006019c00286df003e393410c80c902a207c402a81cb0dfa087c121855904161dac3848755041205dc093865b0a56219457d860f1f920b8c1f586388487019c00286df0432090c06441cb8006019c002801f1c9a015436f8219019205440e58559048709b47a787090ed6082e4958ae08193090c56c401f81fe0014001801f0ab20acc651806701922fcc105826d8d2a3fba105ce1f1a3a38242048a3d05223f5c6e340c9800a000c00f85590566019c1b7836117e63fbc80b83fd035604446dd401f800a000c0f880c9017a007c0939080803f019c00180c917e600140f882b3017a328c00f820b0efe35ac6b08cef050e10246a682911479082e03380031282134c7f78b4a803f0b9c00f80c9000a000c84581f081930b9c11583b70006019c0028509056603fc07e8bf30f7e082c1368501046e0322136c0fd05661b2c173822b076e019c0028941091604dc29e420b9fde36341fe81aa839708641d3870b0395082677d8f4e83f70f8c79782a520f613fc15d8095064217f2016c027005a329a02dc05b0b9e082c2af855b056d05f657186bb1565016e0dc85cf0e5607dc102819108f60fe42c1819d127211fc02d888310ce3fba02dc1fb0372173c39581f7040a064423d83f9033a24e423f8867066e0f7c4f289f7140223bc0be805b114105f676c817c83f701840dcc5cf08f606745cf410da05e00cc23a8076812f2a341a48a74810b00bc07f878e80a7373c3c08096807b00f402982c8807b00f40868cae80a700f4657810d010a019c01e8caf1b1202740298d811b260b4c20487991afd021601e8caf1b120214104405380a60202042c03d195e364c13389211a9500f66c9826d00a600f40408d80807b364c0428b750e461bc401e81b919ee10841578d88810b364c01e81b919ee015402982911aa60a944044007810a009407780070dc906e601b80531b12166c23481b880a70b7c65782ef1b260b7c6578d89082e17940298cf7000a175c2b581fb0b2a1f2436a830d1afe28b483984690852122475f89ec861b364c16f8caf007a0bc62f180130b06265473b41fb9b260b7c657803d0aea35fc5fe846903f5014e6c982df195e175c01e8d8901de28b46bf858300a50b7e0028d9305e2011c6a5826705bd0bc608682ea85bf08246c441fb800a175c16f8caf054a354c6be828f1b2609cc0fd8d7f1cee44ac4cd84b106361eb2177c2731b250b7e08685e680a7364c02982df080a105c65782eb806601e216fc2eb00a60b7c138827304be35b46578813063604342588a1285d70a4401d8d5285bf15ac39487230de20b7c157c09d1b0224fc15786a701de32ba16fc2310196168c04085e504b90b4e21082af1a9633dc6c98267021a0b4c4d142af9b02043402388cd00f22054007802f1afe41ec67b846f1aa60a4451c4209821a08245cf82ae8593166c67b42af80fa35fc6c9840908ea2792104d02f021b10746bf8d8f1b12000c6c982091ada196c1388645021a228c16482bb1fbe27d423784891b0227c450084591f3d08266c4841d0066000c6c98b9d0412043416282670792352c1578f1a841300cc0018209056a35f416f8d4b008e0c0c03a42df85be1f4439287c90daa10746bf8d89080a364c2b58267214a0bc46c0846d0a621b246a98cf7051e1ca2104c2df0f921d3420e8d7f1b260aec14c82090a6e352a104c17b1e6a06140c6806b083a0aec7ef8d890066000c0098b9d05560a941048d531f16030467b8291067e0c3216fcd93083a3624019800300262e7416f827104ce)) (q (ReplayFast.packedGroup 6 0x25488b8d4e8057009401581e119e2001c6528d7b0076000c019865d04ce35240238075232a19a4522402b800e32946bd802b1abe00ec202841d099a35bc2608d77007a35d426c863f013235248658a6481330f8c0238a3710ee2bc44e385e0805700ec6bd8007194a09c419b802519e200ac202841d099a35bc3d686411cb900ee003902f194900961f18007194a35ec0178085004a11ac088808b1abe00ec2cd408b87c604da01dc20504e210746b98d711ade11f423789ea804b11a40038ca501fe3a9c063808b03ba08744104007800e33c44068d7300aa166c2348025213e26cc3bd89ec804b01945dd40079af609cc2b5809d00aa35cc20b80ef000e353c475829108ae03640f487ef1af2168c0408d6f1a92179433d825c800f05dc01e8d7b1ae6105c012809d000e113c06c907d0a62175c1528102800f02540fa8177007a35cc0778d7b082e09cc1518d71000e35bc01d907d08ca227404c872b037500ee6bd8d73082e009404e85d70076040a151c09508b6227a0bbcd7301de35ec20b82730ad6009404e8055031223ac0bb8d6f118e001c2eb80811ae106266b98457031105de1f1867902ee19f42bd864882bf0f8c0af42a18b220d6a13ec98320de237a134c56b05221ca2034c61d00d108ae2998d4683ab011c63b8003021d06ee56d83d509ed0666071847c832f05ec1e486d280bf22fc02e805f111505be21182ba82db3f7c15d414f8436188c1ad414d8442076209bcea701fe1f92091c00300e9046e162806702f5045e0bd818d1d21044e20b827c822324cc43581d4820b21dc2fb410399e235ec6b9827d1a9103f61e481990011036616b8d7281af41d425a8efe8177012420e8078807f0c845934009812a035c01f8f6901fa1e747818113210202ec06c80090402040c2f985f1229a105c4f24103817626aa07ec0bb01ae025400f80fb8be626aa05dc03f0226036406b809507960acc1158005076e02ec07e80091ed2044400f83690be604dc06dc7df142d02ee01f80bb01b629a47b4811301ae16b406c80091f2e26cc2848a7e817700fc7b480d701b202541598bfd0175036e07d803f0b6a3da411580d7020a036c3ce811301b2025400982b3076e002405d8b27224e0c6c2058ba30962285a07dc03f1ed2036451e809501ae1e74781803f1ed2044c2d680d90206260a01fc0052086044c06c80d7012a08ac08b81050f3a16b416f90d31e0600fc3d480bb13ca0804534403f800a410c11580d7022e041416f80d9012a03ec1b780d9000a410c11580d7022e0414869905501da1ea43ff803e822f0364817411381b2035c1e58113023603f418f836f022d046e0029043045604148698bbc8227035c1e5811a81b3035c1e580d90226046e00484650619044e06c81130456035c001879d012a0acc00283b720860a8c1e28ee102350366770800301ae08ac3ce8095056600141db80d907aa046e8219139057a0a8c43a40d98006035c2d680950be604f4032861e8013035c04a83cb04560dbc1b0811b08ca3c6406c81e1135617cc2a4801f020a03341ea801f0be2002400284c500ce436c37e86df21fa279410884bf082e0ecc0a7834b0376453208dc113099e036208bcf0d0223007c01f40fb9dc202ea06cc36106de035c04a83cb056608ac1db8f1901b200fc00f879d164e02ea01fc0d7012a019c2f98fed007d02ee00280bb10ea01ec1e240d98006264c3ce8b2709a1035e23483cb000a035c07d861d1e1a036207dc00501ae0d841db820d01f602541e5822b0222044c30e830f023605d421e81231e05035e002905501f60f2c11583b7010e045c08881130fbe035a08bc0050f52140c89c82370579036606c81f081af03fc07d809507960acc1158067000a0edc08880d71335044607f83c507960acc1db825b0cbe11a413440d7a0aa021c3ef8cdb138223944d889b904f6330c6e682a11b8235440b7816d070217ea01fc3370566001401f836f06c2045c0a68ee11412292c0888a5701ae207a0a6c9ad149a282c52c8a21029e188c3a2411780ce065c484403f822e00fc3f14117800a3b8452a403f9dc2019c08b814d06f20cdc1598a171412292c52b85bf01ae1ae42ed85d90e821f5c31082470fda293c3c3854d0c0200fa0a6c33705660da47708a091496044450f80d718061d040a78326807f00fc382411780ce3b84482403f80260f2c159822b00ce00141db811700723fec0a6831f007e04da193c7430d0e399a0cbc067000a03b40cb8907120223d447c85df0faa3b4c3a987f6863f08ac3b18412861b045449d403f8166073c73f886a800f00fc00342bd857a001426e430b9de61cd41d6420b8ac2082a182c09512e90bbe009861880cb1a0c032404f8d5a013a174c6a9063d0b86019880685bf012c28940e18b9a038204ac0050129095e87c825684c30ef413042d3844225a2164c59f126d0abe01783fa851700d4226428984621a4a12ec23104b90a1e17388e684db0ee45ca4233802618ba105c565097508262b0893483971b042b7419791c6019c44d41898d0635e20afc09105150426084813d032e226a049c44b01261112081c3a3155102ee65b882b14790266291822f058a02567cc815f012a02ec32d8003205241f4033913117e6289c08190951e0a02640c487770f5a2b5a05dc09500ce072a04cc0032052) (ReplayFast.packedGroup 6 0x14c15f4457889613da029c0951b8e046466780ff1a3a000c0768e17205e2bcc232844f1c223e54029846d003d115626e860b106d0b3e167806f08b9114e3d5830f1519017e45f805f0d6223b2226c21d02864012195c0ff0655112e040905508f50fe617383f90f5910f618387b909390cbe19789e487eb19e433e826707e910d65a0837c885b13a422189ba822739046d88e3f1a4e044c66c4409932a286c1bd43df8d861a0c2a043818d0603a2167c0370f1d076e1b680b0837306543ad419983fe076a01ec061033206e401e8d66837306e402382cf0bca0e0433c812c870306e416785e507ce3534155838119de0f7c0dc82cf000a24821efc247093216dc11883df0b461bac15c89a707150f7e1488d65000a011c28784dd1d660f7a1c0c1b9059e001402385730aaa13340df8428859f35ac1f38d4d008e0e0416782c5081233bc0428d65119a0cca204c6791ad6091c11882910cfa12641a18aeb0b46358c0558a7b0d0611546b442cf800603fc16743818cf2011c33e8380845719e433e81e8833308ac0cc43e7812a41ec15283e7104100f6216803c859f33bc14881aa833335946b58199081202ec6b041999aca00cc167843d0006107400983d5086a33bc406842920ba14840cc8306887b0b3c2cd8cef086b0a546af42cf934635ac2b58d650066000c20e8013059e1ca46778469101a10a482e852103321372167c41d1ac2000c6b5856b1aca1c7436c82ce885b18043d683110c0235ac32d902486673b840dd407b80f628f216dc0950be509be04080cb061907461378b84817b02f40e440b983a202e40598e7f0665063e006801505b619920a4c21f1f0a004c0c7814903c1037e30b80de8363172436081b1132910ae10883571d55109e3bd898c8833462c157440f96d2456c713415b844e056c38a404b809618d21e6c4191a66103c64e43518cb22b32127c013086d08fe294851f0909085e1278a7e832f238446d835111b104b62128eca822b065c33c867d017a07a4341812d0026402c0f0821f03d21f0c15d81150799065e33c80bd061a0afc33c867d017a07a4009900a825b19e433e80bd03d20c3489240bd817a1a0c11f40bd89a6109c2a386a90cfa04b410f819d017a00241e640bd825a1aa40338197017a41f433c867d0c2e085c1ffc35307fe0aea10bc413025b065c05e8683124619f4162883904420f3425582be817b1a0c4918427032e17bc35480130cfa16d459a80ab017a02fc219812d042e3dac0ba87c1024a0afa10bc0bd04423e42096c2170259109e2f786a900261a0c5338b2f0dd6168c2bf84cb03c2118c2e5442180ce050c0f087d3037e20e42b98e88847f134c0f041978bde1aa433c867d0d0600142db89cf03961094088c4d303c2248c3e9883920ba12842cd8037034a0234088841f032e08fa209c0ff00c104fe09f82ba88170dd41298352880722bc51e849714a9100641f848487ff081c1bd43fb95920c343138629139d0fe604384b087eb19f42da83270acd09d613a8a4487d7029c09e43e981be166a05ac0b50f3a026a1f3c82d05750f9604a835287c7086c8c040c3843a019c061806b00e2031401d43e1805e074409743df806601d2150c21b05410e2e0f4866b0715058642f8160877b2bac427426384c6457a101c3bd0405098e13182711b710ef613182711a05016647f8a4900b222b201fc3e3007d0ee61f18872832f0f8c0cb417587c605d21dbc3e309f90ece1f187e481230f8c04843b187c61bea1d6c3e309c506f61f181bc810f0f8c043439f87c60e7a1cac3e30729081e1f18206874f0f8c444428b87c60a2a12bc3e304ad0e761f188f687270f8c32341cb87c6072a062c3e30189008e1f1802287230f8c26f438b87c6169a1c0c3e316750d761f18ad286b70f8c47e42b787c60ada1acc3e3169d0d2e1f18b3086930f8c1ff434387c62c0a1a0c3e315a10cfe1f1887c86730f8c417433387c621aa096c3e3025902ae1f180aa80030f8c000432b87c61ad2193c3e30af50c7e1f186ae861b0f8c35542eb87c61a9216bc3e30cbd0abe1f185f685470f8c248426987c6170a133c3e30ae1083e1f1879a83eb0f8c29c41f187c612a20f4c3e3041d06e61569148806300c46338003152906261f18b0082ef237412e416980ce0afa09bc253057504461f1821d0b2e00ea082c1f1000a1212077c6150acd03662478a46817700cc05d409988d2203a01dc21d050100ae7ef853102d1009629d860c800f0f8c6bd8007194a009401d802b013233c406c827104ce35cc22b80811abe35246bc85e3008e041201dc025089e00ea04cc025000e32946bd8013000635cc6bb802b19e2036422b81890b4635e401e83990a5a18fc479402b800e32946bb8d73004a113c20e80031af6004c042808b018e417441c909f1abe148415784cd0c8a196c7f14025804a0f540154025800e32946bd802504ce352402382ea804b00ac0128cf1000e3294009809915e635cc6b8908101de16cc08887b903720b843458ba6822300cc6bd8103017635ba081c40908de230451c80a312fd03be0158025000e32948408af31ae235cc04c8cf11af6004c0778d4f03ea16940818d6f02d2102423788951472028c460410380920b840868adb0d3e1002077c29104d2445c38d87751b9e12342478a3e813300946788d7b01da)))) (q (q (q (ReplayFast.packedGroup 6 0x171c77740098012018c07e411b8236166c07e411b82360022090d14d051e0a54687411b8066019c5138bf300260014010808110d1045e18d81aa80f33b8408b86cd023501de004817a8053026c5798033005221a403c40298052026c08181af0b36048c08781211c6e134c0f0861f023601dc25241238052026c081902f1f36046a090c09b0206043c48e8e330136040c71b8029006602ec03c8e29008e10346d7811b13d201de0048c0a8053026c0818033005202ec03c8803008e0484408877b00ee043c71982f70162436a014c0130136040c0d78af30b361a6c44e85410c26134c26387fb021e00a203bc09b035e2bcc2cd803309a6131c014810f10d206743958b4500ed00a60038dff05ea00a2087c01f15b5040e09a809b8066004c00183d5083a1dec0878179035a040c26684d3098e026c091817d1c5238c426c819f022a10a20cfc1e10c3e3494213813d014e225a0bec3d50c2e0e0a091c03300060f5420e801302f206b408184cd09a6131c04d810f0ef618ec091817d057a0d940df81f9103a0c1c06382bb02420a94537409b8026110c2728857075a32a40fe82050fa61694063809a82470f5408184d3099a004c019841d000605e40d6877b011617942f181e10246067c26e811c833f17cc1838267139e19e421289788247178c2d28305174618740914103802600cc20e800302f206b4087877b07aa067c15e81f30706190404585e30c661694182831f03f6242c15a909506f60ddc08181b51e2107ce4378178835b171c0d6419f82f2175c20e84051c6e38a448e8e390aea15a42c987cd0f8a067c382834c833f132471885e90c0505e6001877b083a0f542259043037638dc714857503e6082c063813d02f203a41128913033d05e62668178833f38dc0019043080a24740748b710cb6067c78a8dae8417045429680bd0e9e03a20f9c77b000610741ea844b037641f42f984290116045440880e8821f1dec20e83d5000638cc22b800307aa10743bd8e330066004c2f181ad057a07cc08785a51166031c437808b16ba2074005410f8bc638fc719843d1cd209c402382b900160abc04581fb021e16320f9c5a31d92266445941ad87aa3e4c3dc890f0b46209c0d684b7167d06d61b6806b0026211416c829f077106ae035818d04b20aac1dc8103076d067e1b5848a830f001c17a8dd882fb37fc3228e3682470ad41bb4113824601e205acf0f03ee1b1400980b5057e174c408896d0cf20cfc0898ba3080e0e547ef41138b4a168c4668ae6816b2cb408c875b0056046478781f7057e0f54194402b823208c436282bf055a05f4023802b0b6a062405a80ca805705f415f82a520863c54089802b0fce031c7768b2d09ee01f401885f307020472089c6c5040e0da41b38679022505f615f86c5030e05f42d085b505ae018410388771cee003420f83dc830f02d415f417d8b7208c406586c5057e0ab440d8267015505e6269861e8233002489840b58566410c05a83d51241044e4b6807c816b15f42c082b3055e08bc2c180b5083e2b6a05ad0430d8a15f42c0822b084a19b412982b3054a0abc117855d016a061c1af896d0792044c4d584690be502d62be858104561b14212866d0aba0a1c157822f138616042ad857d04560acc0bf83c9016a044e821825505560a94129857d0b020abc1178adb0d8a1094336822b076e3e5c3e783bf08d2116c2f981130356061c33b8a128227375c7258df106fe0c2a05ac28505be004c06585670b7202d415f8f91055a119436281c903d102d604a83d708ca116c20f80b50392082c19d410d83c2322c213410380d601c442240e785ae3cbc048909505520e3c2884075814224bc14a811280cb139c26e8875060d014e05283ea808714a402180530d06196c296806500ea14d475c8179118a2b9456784951a3501d6032852d0d06196c005805300ce44c428f851702fa3fb40cf8f1680cb1a0c32d804300ca03a2021c0430b62004c33d830d0c621a0c2db868100ea133c18840758bc600143bd89a9116e2a0c0538a1680e7109c43f813c808714b40028eb90086004c2f184a30ef616dc0028d1b0d0605e41c183f10b6219ec340818904062802021c5b1002619ec1868433094616dc00280530d02002c3bd884706a2010c2968a6b020a3ae468d4053880a1194024d02f00c1010e00985c7080e2bac7f78517165a0aec48b82a50f1100ae316835d0cad002e70b8043005604646678053001640bc4908ae922ce0cb2005c119199e00cc0298405083a1dec704800b008e012403a400b9c3e15ac021802b0bae014c70b8da722ce002c18387c908b61b54135404987aa0464667802b1e6a010c0298e17057a0c1c8b383e707e5010e0158119199e00cc00985c70092010c00a801b086e320448740498232333c01585c70066014c00982e10e02243a021c119199e00ac2e380330026010c24081f701ce01ca021c1190176333a015c0430232333c22c805300560b3c434871680570464667805308b224840218e171a3a00ac6e382d505220b04770840280570464667804308b2014c70b802b009204341e98402808704646678459205e014c0098e1f1c2e2b6c199810d0a4a147400a80430092011c5f385410a86382468e869b0b0a07cc08182c11c220ac42d781b488b3014c3bd8e1703760464667841d1fbe) (ReplayFast.packedGroup 6 0x171c127403f83fa00fa0acc5a503f505060a08158821b019c086401b801e006a0b2c0ff0765053608d86b2827f046c60540fd800a03f2099c89d13c104b60db827e824b196c17b412383ea1fa2088c50b038504360fb83b082070f3456a40f785ce2542072c5a5059100be21886db005e3f3c09785150ff10386118855d04be15842fa8b4681bf19d44f240d982ee245a06ac88d11690326064807281a3014c45880a91131032602980a9114901de3bd8a0080d319ac28b847080af015c06880f680b318ac40b403b899e12c2013c05910de01dc02c800500d2004c013803b01921dec20f8033020606b418384dd01aa0a5410180d9046e1ff454140d98f5a0c4404240d580d21dec03b8059000a004c013803b083e00cc0d683070206032426681110776109c21481c50405032602c800500d2009c01d807700261dec20f80330206011c0d6811309ba07e41aa83a90736109c09f821d155643047b5403b973e0182013c0590026179401d80270133160c5fe80759cee032c103402780d200ec3bd8059000a2e7c20285d7002617942f185b103960e7404c8a450192220c44f80751932349c6a08d011a86009c17d8292819340d47c384271192028c57a89ec813301a43bd807700b200142f180c7006e091404c84551f12041c00d83070ce6149c13d8aaa807701dc02c80690026107c0198103035a00ec009800500f21a843bd84dd0bca178c2d8890b073a032434280bd0c3a109c1d58a828193001426e808b0a5a109c1d483ab06aa0ad4182819311662ccc3d740798bc626dc186403b8116011c0ea811310ee0c0c01d830d0cda120a03bc0590b621794064807704ba035203bc0590bc6179400985b101922bac15b807900d2107c04580d906ee0de415a818b060a01da06cc05900d2107c081803300f2022c2f185e50b62004c0648407056e1dec30e8685099e1304296830f04961ebc0ed81b50905035602c85e30bca004c2d880c915d6101c18682b7000a2e7c0e5839111f60f1434287cf137e133c1ac40c980b2004c3bd80050d42032c0648a51173e0f144f640c98cf2199c33d866b0d4201642d8807900d2004c2f285e303f605dc20f88270c22022c01981d509aa10b403b8edd061d02b630f81e10be604f2046c839011621dc1e2407980b2004c251877b00f2134c4ac8af880f3016400984a3000a02348b68077018e045417b407780ee1a0c03c408d80d201641ec80990026128c2d885e50bc645b40cc82b5054a11e41318d1b1bfe0a544d24079822a048a03bc5f30e0a2852034c0691d7640bc02c8005037101a603483dd001a3a5c81780590bca001403b82b502ca3b8403c812d012e023424240978be60f144d2408d80f201a41ee800d1d2e3aec81780590026178c04684cd098220641a587b8811b043420a858c80f33a5c75d80590026178c00286a10e96032c15781e1084e187c02d848480ef01a41ee800d1d2e3aec81780590bc6001415d80770d421d2c157847f03c20434213805f0c3e1f74242407785761794002830d10ee08f416a81ff0f760d241cb8483196e29a44ee406987ba003c8178059002617942f185a51fae425415a866d0362101c585837706f61f741a8867113d9016683e8013041a410c82a80cb00b2019c064811905760d4c04680970f3a04cc03b810500c201a421a407780b2004c10680c90232415483e8353011a01e404b807700c1025e001902e80ef019c03b879d02ae3c0c10f84831f2d02362cd83e90826037c056835c80f30164009820d0192046403389ef134a27544f588ed0b7a086403c82db1e3a0cdc20940798ef644e202cc0810b7241f415f82c508fe00ac07084a100b226945a485f280b30afc162808108fe00ac2dc80e1094241f402c8875078a22b406c8a4280b316e416286c5057e020423f802b065207fc83e8f0303ee3c3c07084a101ca0164104905503e200cc03c814d024a06ec21384c10c3d0166599836f00b221d401981128037006c04687f8810b06fc53e8a830bae08d443182bb010a19b433580cb14f22a241cd80d5150a108c1298916810b2a0c2f185e5037e16c415d89c30bae08d453e821b014e001443181b11616101c53a8097151a0ddc543906300861dac3aa8155048e0eec1018cb504c611440638085022a0a0a0dfc5d7046a0ad452f80d30bc6270c2f28a83014e001443185b1037e0664333866d0cd619e4065867b14f22a2413d83870746259c11087e71f0a0b8c0e4836704ae1284045859b020e149c144841e83930cdc4e18a7504920a743a1875502aa2a1c7fc83791e4625c20dfc2b514be218c2f185e50b6206640df8a7904f6270c1868aeb231629d45b680970492149c41a808b1b2906fe3368aeb04d906667b88fd7078e19b400d83bc81cf0b14362811501cd05a60a1821d0a5a03b40aa82470332045416281690d8a039e0e4889d0fa6248c07382b083333efc16381af14f2055412381430a5a03b400981bf0492297c15a81f3142e086c1cd83c10ede1d9c3ae820b03321ec411e8a8904f23d62105c24701da027410580cd231208f2105c6f904ca03c20dfc521037d07ce86c8a7c837f274486889c2835f18740a5830e835718744cd419f91c20d3c4bd417d80ce046c0bd4179895a007a09ac5c90b8a171c3da84488247187c21340f9888a03e422340fd8b92)) (q (ReplayFast.packedGroup 6 0x1e028877b16fa01a44e18007075626aa003c50b00a21dec5be8059089e015c45080a500aa23bc03489c30d8a19ac063868500d2132c0ad80070d12409c1764059889e1b14335883b1e5241fc28281ff00ba184c76190790dd6171c193848080ab01a44e1816b00aa3ffc4e883a100d2270c335816b00aa141402c807706ae066c0948213038e1c3c3a8866b0a0a07f47ff89d120fe01a44e1883b00ba18043d986130602272c76186250dd62e8c09a8ff480bb19ac362868480b319ac3c6405580d2270c335805480af19ac03388ef00ae01a44d589c302520eac02c80558f1a23bc25789f702a201dc02a91510f4a1c342154059935602a403388ef042219ac7ff850513a2066c0e387110e7e0a5c13d82b31369015e03388ef042200144ff89d71356444479e80a912c61dac3b7876913e61e8c3aa87130e7a0a5c13c8057033606cc0e389d1024e04a413d89c3136a18743e182d5048e016403b805509a9016633586bf00b215444fb81d102aa272a02bc00513fe3cf43b587a300ce23bc3358e9300aa1e3403b4055893e12bc26d89f680a31dec4a640218e0220840198047004101362ad82fc809702f48ba40358286052c025803506fa21bc16240358096075c0a58013039e050c01a9003029202cc19c8e7f06e9012e0e981d71f0a052c1118013039e050c01a832b022a01340448ec101c63fec145804b083e01541e289c30f9e01442f6850080ab0cb410b8adb1106214c367805505d2195202ac37921ba2c641ea836480a3395417d8e32809b04540e981cf02860cac0a58223002600d4288804d06f2059c73f8321064a058c18e8989016e023c028805510a645443e34055900a186c441850f060d01461e287cf138501360e981cf0a2204540a1832b03ae3e1425386cb1ff20144374401986c60dc41b686d100ce029c00c89ab037e28cc4578a57029e287a00cc36d0da2019c00c88bd0032050c10e80551fca027403384050376069c1b8836d0da2004c5628057141a124c24b8ab71586050432980bf0f7211fc287804d10c22b1a02bc9d700ba164419b80f30dea1cbc13b82470789006602a836d003205c47c4401980ce1b4419b837106c6029c02a81a70286087402b801900ee017420281bb1fca004c27c865315f2124c67140198436050c10e8fe5013a069c36890630ede1be400c89cb00ba0a840788621019a083c54d40198436418c3b786f90ed61fb43aa86bb09f60064300830f058e0c5c0f7878b082e0f8a02bc8d7114222e435d859100321fac3fa87530ee20ebc0f38e791e2101560538363066e1b44033810f013e1aec02a80570ed61fb445088b90b22006202bc3c3073622ea02ac09f021e029c202836306da0cdc36880670436418c3b38ed300aa015c54789cb13f20a84211868f14c2034c79c40578c460a840b7884280ab086c831876b0fda1d543d186bb0da2015c057862300320a842c389d1107a054c050805508223d7c22689f68143188c10d90630ede1be43b5875515be1dcc07981ef019e02841268318815f086c83187670eba1dbc37c8a8f13960e6c02e82a115be03cc34681ec813f0d8c1b686d100ce02bc04f80670da222f4368805d13ad02be202816f1419027e08780a706c60db419b81430da2087403389d7117a2a4c2c8809f04ee1ccc39687310df21d4c3f880f3062a192c04e82c70c021d5c1a3409f821e0db4368836315262a9c03388bd066e050c10e8247013e0b2c0a98169047a02bc0ba409f8da20db44eb809f048e029c20285a500ce0a34218888282eb029c6f740af82ea15840e6409f8da20db41b18a9313ae09245318247066e019c45e810f047208ec553814305aa08f404f80af157505a63ac86f9034102be1668661015e05a40d0c0f3013a1eea0b4c6f30eba0e141478388815f07ac0f2831720a2246a04fc6d106da2a9c04f81a10a362afa04fc6d106da275c1b18a93154e019c123823d03fe043c2c880a70c4622f419b8143043a05a404f864d015e192c56186b70c0214bc2f181d906b20c3c82e82e4813f1fcc3f687650df2106c079809f052a0f3c33181a882d307fc3db410f86c60dc41b686d100ce2b1403b810f00ba235a087c337021e01dc46b8a9f1562123410d839b160e0f04211876714da2104769824904f60a72087c077066e06dc46b40a786c60dc41b68337038a043c053818502d106de558821b07360f043b786f908821dcc583842314d906a637a875f1e8603ca0a9c2cb02a60c5a0b4c143043a01540338405037605a4033821d028610140dd86db0c9e070a0b4c2e70da2087403381b702d213b40e48abd155a1dbc3b38adf07361be43ae80cd01e6144414881a91eb22c220b4c6d1161e2b1454f8ab104360e6c1e0876b0eaa05a2053c40502861b4410e8067002640140c8909b17120d440db805d014e03cc37a86f70eaa1db40e48b0f158a2a7c10d8fbf07820b1c30e8452839313b455e821b20c5043e202837102861b4410e80670026043c802819117120d4424981b791ae13b4467410f86da10140a1821d00ce06ec0e482bb080a1b44087806708621b6c0ea8033212a06da0eac405124107261b1836d02dd071620281430da2087403388470c9e113436d81bb03870b940d741bf9356164452b41bb9ed60f847f241b992b201da0dbc5c90ff1009636080248327) (ReplayFast.packedGroup 6 0x3200ec0170589003600b88c3020a171c0278013205e0f74000800d0d8216c400e82b70312101c37f401d9d76032c3a5805a802f007402682af000a0254004811b009a0d4c00e805d00ce05ec34c86a110ee0c8c1ff8341001a005400b82430c4e22ac3ce839705ca133c187401d8012046c033804d000a02541a9807306f60c8c15d8253003a463c009826f03390076004811b00ce01cc1bd806505ce01740bd80ed00f63e6486e896b003901ee04a913a80e701340398af7009a2b24039c6790681019600280950012046c02682bb0026019c1be840b06b6019c0028009012a046c026835306ea0c8c3a7837c80bb087c004811b00ce05ec2cd8156809b002408d82bb01ba004c033817b000a013410f87930c6e1f0c0ab80b906e9014608a889c809b0144004811b05760ab4033817b009a32dc8b58005078a393437e83a900f50136004811b22d61a6c2dd82bb01ba019c0bd8095000a0cdc02e8051144a4154026806900f63c744d0404d88d201342f9405180121a8c34d86a902360aec06e806702f60014028835d125901760028009042a2794028c22d221e3c62027c0df000a0c4a020c5b108310006360804f06c6010400882bb0bc60d644e780011fbe108c336832680031b042db804f0082019c00880010bc60d644e78371018e16c4028815902ee10942c0867b0a8a10042f9816080a3019c06380510a8a100430f83c51299014603380c70cf60c9c02883c502120a6c80d8d2480a3019c11f404f8b6216dc360801100260aec00c804f0cd603647ef404f8b6216dc36080010022019c00982bb003219ac33d866d0a8a01b42008e351f2e143200cc1b116160dda000c00100a2017402086d1043a004403381150576178c7ef8105009e1edc00c82af03b202344f2404f8bc6004415d85b10026013c485807923160dda027c2ab009e208c3a7837680bb010477a405180823bd410e801300a22e24288405180823d5a000c04100220aec2f285e30b6205dc0c08051043a00041a4867b1639014610e8f571d12143c2408477055e1f4a026c5f1082e0482020c5b71d75004602080110076132426785b710510106269801180760ad41b68367044e013402083c71e6a0044026803b00ce004c0288f570bc60cfc08a85b703962bf408280c70be501462db80508083019c0988a810db63d5a008c0110d9e3aca008c37306ce0db401d8a17009a089c008884700ba0814020405d86e600ec008884706ce0db450b804d056a1b3c1138073023e14f2008c06700760044113815d200a004c218917b1f5a4634270404d9e6a0db401d82b50d9e0dcc113804d03223d5c802803f0bc60172026c22706e60d9c1b6803b00223cd40378065009a0ad43678067086204bc8bd83fd03fe178c11983f9109901be50b84b110a2078c42387e101764012032c01100760f7202ec3f9109a220c4e14051807640ba026cf3506da00ec15a836706e6089c033804d0bd6031c41c810d200a09641cf84b1109a220c419404d9e6a0db4008803b056a0d9c1b9822700ce013402c855317ce030403f90050326096425984b1109a270c10b9118809b019c05b84a0802300cc2db801100ce01bc0634011844e051480282b506ce003412c8011001e00ec367836d06e6019c1ed87dd0bc6009c7eb884f009a0cbc43a84f11105013627383c50fbe17cc0d5403b87b20f54041836d1e6a0ad43678367044e004c01d818b030a0c0c014841d0186178c1828079035a1a84136805d0402450c15e80da8077020c1b68f35056a1b3c1b38373044e004c2f181231f3a107c02683ef07da032c18683910bde1a1401d8050809b107c1ec8013011e013441284d31fa20fdc02b404d87aa019c026818309a60244032404d883e0f641ea8013200a064402683b503320e2c447408f883e133c157857f16c1020e03384290942178c1ea8143018610840b28107083e0ed4157407385460f440af406f8a5a3a240a187d280bb0174175406993fe3b8416280691f2a27fa034c51f13fd017616e80fd074d01660b28fce801301bc04186790d0619f4001809500ce001420f83270102002431b8341033a04641ff40098026019c2da8469045203bc004837c80af004c42e40558ef62952028c5290a3e021450b403980e6032406a402580261b042d8867b0bc60aec5758b0b068a0ddc02140078a16001c012805500a208843f3803503be06943628143017a004c29084d300721a1416984c90a3222cc564915080a3001c01282210a1607740d189230fce1b1408a889d07f21b9c0284055800e14844d54025800e0aec012821f00ce0014227850b029218dc7c2805500ae09441f2405786ea1d841bd4055804a104c2858025000e052405e818f043e43e47808051022a16a2012c0070576142c16286c10b92015401280bd03c243e473781e90a760e4c333805100ae0dd408a80f680af016419a4051800e14844e14025889e417415d82c50b9202f4012891f00a2417415d82c50b9202f429d86c1004a015c134891f0fa6248c11e805906ea018202cc5c9053210e419882530811015e15d82c50b921b0405e81e90cce14ec0d7814b22da0b94491831b047901562858007089e1082028c03500c1001e00380510ef6142c5be805711420294335883b089e444406382c50d821a143c6861d05760cf40d883771a29))) (q (q (ReplayFast.packedGroup 6 0x21415e40098072005401b8081001200c4000847f22ca1a0c08a83c70ef610a400d80ac8073005401b8009006200048b28683022a10a43bd8a0f0d7a02b201bc01507aa0004004877b0bc61794133803122ca045411589cf0072031c2c082031385005600a8035800216dc0244015802a13342cd80310002459408a877b121a187c4b34015806200048b284cd1f2a019c2cd8001022a185c89887a70016070400a4031800200c401a81868063134c018403585e60be401e403180023792017c58b0b1e01da016c063003d00ae2db8009000202d47c84025803a008e26980010cb606e200ec01d000205fc131803109a6051c092401d804600440008263004a00cc023811301c20a9426680ad00ce0072012c7970cb625641888a8c80470044000803304c6011c011811303f20aea011c033202e011c089806702b60b0a00ec1150156031a00dc3d50c35005649e819706ae067a007c015001e044a00cc2bd0069005e3088afd1ece024a008c00100c1003608a80c680031dec00b800d00020b1404088cd0055003600080170022006416282bf001a0f54074907d20aa00cc1b987010ff1003600080170022006415f82c50792003403e814d027e062c1b3806f0e0a271471b828f052a375c69d82a9005d00660088001001a005c16283cb003245546d7801b011641f45889143022a09d200dc0010cf2005c00682c50022004c1ea807d0db6053409f8367031643842da87df0046213200cc0170002003416283c9057e004400c83d500fa1b6c0a6836703161a0c87080e70fbe016400d401980020034008808b20fa03ea008c001001a005c1e28011003241f415f8ec30cf20ca4341811503fe031c0848507012e2df469c4019801a00041e28011003a083400c89c3002e000416283c90796003414387cf01ca19b439b8e751fa609040de80fa803b003438289c30033005c00082c500d200341b78077135625b44f2858b1c6e04e414a80c71a75004600683c507aa004423489e514d244d40814011801a0f144d583d5001a0f140008017001a0afc162801308ca11a42f985a505520b4c15b83f500ee247439b820106da0092000c5b70032003400085e500220f1400e802d006e010415d825b079200fc274803a8083003400c80110bca0f1400e82b50082081c81683428083003400c8011006e00b42f283c5003a0004350803b16320dd4758837a807721bc7f74037a23a394a016c00d0022006417883c4803b004c04c841e8023007400c800d002200042f28017002601f420e817b104200a40458021056a3f5c8a1807902221a847ed401d80320044000800d002e004c72b8bab04e60084672401990de003400880770032174400385b713d90066000800d003226ac01690db003a38ca016c00102f6178c0e5841e80330064184800d0022000400b82b5005a208418284a1015900d60f0811c805b00641b0800d06120b9c00880010bae005c0168025080a3e741ea8027000e395c1498db6804b436c6718e330aae00762cd8604803300340088001002e006403e886f21b6394467180070b6e017a00dc61f1289006600680010032178c2f28017002610740bd88210e0200cc48782b5079212840758fd7010e17cc4cd813b0fbd006600680110bc600042f28013083e16dc2d88177056e009c1ce800722a23942008c4cf000200342f285d7002616dc2d8867b0d061c142f1830d00822bac203837b06f20ad41ac825b072200440458305098217cc38f824a802300b41e29151078a394c67082931b69000600083d5002214b421040118002005c013801b001a178c00882bb0bca004c06385b1003a00641cc841f02ee072c34883c5122e03e403b8b7d12322c9200cc5b1002619ac8538018803b000400d85b10bc6004415d8013055e19ec0208683099e18c42198019061e23ec20f401b800200341ea8017031a01c40c280c5004e004415d818b00d6178c0098029050216c400d83b9054e0aac2f982ef027a26ac0968b108037062c035807103fe21145a1806d0562187402740018b6e40bc000400d803a14b4026801d0036005c0068013004a20e47ec8245006e00d47c5808902ca107c5fe823d07920772012c04d004a007400d86c10096045402887bd03c243e421082bb0792015c1c9825706f1009600d8017057d007600683d5002e0034214801b00260afc2f1801d083a00cc18281ad057a22cc15d85e5007600842d882b7073a0d9200ec017001a006c21482bf004e007420f82bb0bca00ec0128af51106014c00985b1056e0e7436e4025801a005c00d82bf057600ec2f28013060e0fb41f780cb03d216c415b81cb00ae26544e7837911f6133c3ab401d801a2de400dc01d0bca00942e4800d002e004c20f805b048a006c2c1807480b70094006841f002e013400e85e50b92004c2d8826102ee0e7402d8b871dfe41d406b853b139223ea02dc47f057a0c1c65b829515e901361ea800c804b00740268017001a10747ef805b08ca0af4013835502f6005c20e8fdf099a062c03880250a5a00a4187839b075206d409584891125016e006841d1fbe01340bd806b030a062c038818d003a005c00983d5057a03141aa80f50d82062c0098029074a0ea44b3861d0266013e08b830e803b0074026c017056a020423f8332801b01342db800c809b005c56d8f3308b6) (ReplayFast.packedGroup 4 0xbc008c01d0022000c07f82db134500160008811002a0acc002800102010056002805500ce01a421d8001012a457407f817e802700946798d37002634f400e885b05fe1c843e280011a36190c1a64013804a33cc0008d1b05ea004c00e80151a6e05cc0008d1a802b40742b58d3a8027042c2638d34801715e40338035058900262e9843e800f002c01a84d30012001c2f285e3006e00142d886790026107c30e87010779001e01a8f350bca178c00582670b6e001c01b8005002600042d88683022a2cb4263801706aa107c014861d071a0052005c0350b6e001c01b80050002002c79a801b057a0c1c11b80b10029002e3bd83fb0042006401185e3006a16dc0038037000a004c00080330036002c1c183650886209c14184510086252a010c5b7004d006601185e30b6e001c01b8005002600041fd80191dc20ad40108701104200cc4878fd71d4e0af41c18031060d008e01a8037083d00663bd83fb0bc6004c2e08019026e265200cc3fb0b82178c01b80131215001e00380370b8e12040fb80011e1e05b2003c035000200e433c86c10b6e178c19f89cf084a098c0028115018e0f7c34180110046009c04d8019000e1b1a01cc0010cb6256400e8076806f000405d80608063103c42a820309d618fc26b401b8026107c01981ac802b)) (q (ReplayFast.packedGroup 3 0x4003865b000a1f9c0048959001b004400740098032109c52480a30011002e000800b0fce001c0024003800e0004006800f0c2e045434180031d76131c817861f0496065413e400d800e000400b80048007000c00640198006034200bc00301690056001875a8023000c074400f8006230a005c003018d002600188ca800b0b14001c00100c2000c0be80050cb6185c002c005045a002400a80330006019c007842f0fb6199434c8e9080133b84002c0090006019c0168005003a00bc86d8e5280130054019800300ce0044005800f085e02ec08980451dc2007c0bc86a90012181c42a82d0802b3e6401680051c32) (ReplayFast.packedGroup 1 0x3bd80030056001c0028001165a0052001c00b0006001c000865b0012003400940098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27988 : (runProg 6 (evenMask 217) (s27988,get4 s27988 0) p27988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h98 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u114 := (R u118 (R u113 (R u98 Z2573 98) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R (R Z5308 u48 48) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u97 97),(R Z6475 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2965,(R (R Z7638 u94 94) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z194,Z4686,Z194,Z194⟩,⟨(R Z1048 u17 17),Z5548,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2028 u104 104),Z6699,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u126 (R u118 Z3217 118) 126)⟩,⟨⟨(R u88 Z393 88),(R Z4944 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1311,(R Z5828 u48 48),Z1311,Z1311⟩,⟨Z2342,(R Z6927 u108 108),Z2342,Z2342⟩,Z3415⟩,⟨⟨Z593,Z5151,Z593,Z593⟩,⟨Z1453,Z6135,Z1453,Z1453⟩,⟨(R u113 Z2635 113),Z7151,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4122 u84 84),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z787 79),(R Z5349 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z6532 u94 94),Z1871,Z1871⟩,⟨(R u63 Z3024 63),(R Z7681 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z259,(R (R Z4780 u48 48) u84 84),Z259,Z259⟩,⟨(R Z1153 u24 24),Z5653,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,Z6735,Z2095,Z2095⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z450 65),(R Z5008 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,Z5959,Z1375,Z1375⟩,⟨(R u106 Z2387 106),Z6981,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3493⟩,⟨⟨(R u15 Z634 15),(R (R Z5197 u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z6168,Z1506,Z1506⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7335,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4247 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z5380 u86 86),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1913,Z6608,Z1913,Z1913⟩,⟨Z3086,(R (R Z7726 u94 94) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R Z294 u86 86),Z4860,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5745,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6782 u94 94),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z497,Z5054,Z497,Z497⟩,⟨Z1399,Z6015,Z1399,Z1399⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7028 u108 108) u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3536⟩,⟨⟨Z689,(R Z5227 u84 84),Z689,Z689⟩,⟨(R Z1627 u24 24),(R Z6274 u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2826 63),(R Z7416 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩⟩,⟨⟨⟨Z164,Z4402,Z164,Z164⟩,⟨Z969,(R Z5439 u48 48),Z969,Z969⟩,⟨Z1959,Z6659,Z1959,Z1959⟩,⟨(R u63 Z3137 63),(R (R Z7843 u108 108) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4919,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1285,(R Z5783 u48 48),Z1285,Z1285⟩,⟨Z2235,(R Z6851 u108 108),Z2235,Z2235⟩,Z3326⟩,⟨⟨(R u79 Z551 79),(R (R Z5084 u48 48) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1421,(R Z6076 u104 104),Z1421,Z1421⟩,⟨(R u113 Z2534 113),Z7109,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3594⟩,⟨⟨(R Z722 u94 94),(R Z5271 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1770,Z6348,Z1770,Z1770⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7573 u108 108),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3994,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R (R Z5323 u48 48) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1824,(R Z6483 u116 116),Z1824,Z1824⟩,⟨(R (R Z2990 u42 42) u62 62),(R Z7655 u108 108),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4735 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),(R Z5577 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2034,(R Z6708 u116 116),Z2034,Z2034⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z414 1),(R Z4950 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R Z5853 u48 48),Z1330,Z1330⟩,⟨Z2347,(R Z6939 u104 104),Z2347,Z2347⟩,Z3434⟩,⟨⟨Z603,Z5159,Z603,Z603⟩,⟨Z1473,(R Z6144 u104 104),Z1473,Z1473⟩,⟨Z2658,(R Z7157 u104 104),Z2658,Z2658⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4142,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R Z5355 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1892,Z6579,Z1892,Z1892⟩,⟨(R u127 Z3049 127),(R (R Z7698 u94 94) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z267,(R Z4788 u86 86),Z267,Z267⟩,⟨(R u88 Z1159 88),(R Z5668 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),(R Z6743 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3257 127)⟩,⟨⟨Z471,Z5015,Z471,Z471⟩,⟨Z1382,Z5968,Z1382,Z1382⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6988 u94 94),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3500⟩,⟨⟨(R u79 Z648 79),(R (R Z5203 u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,Z6244,Z1514,Z1514⟩,⟨(R u113 Z2739 113),Z7339,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4266 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,(R Z5388 u86 86),Z922,Z922⟩,⟨(R Z1920 u97 97),Z6616,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z3094,(R (R Z7798 u104 104) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z298 u86 86),(R Z4872 u48 48),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1236,Z5755,Z1236,Z1236⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6817,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u106 Z503 106),(R Z5063 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1403,(R Z6020 u116 116),Z1403,Z1403⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7057 u94 94),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3543⟩,⟨⟨Z695,(R Z5237 u84 84),Z695,Z695⟩,⟨(R u88 Z1649 88),(R Z6282 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2841 127),(R Z7431 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨Z174,Z4462,Z174,Z174⟩,⟨Z978,Z5494,Z978,Z978⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6671,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨(R u79 Z346 79),(R Z4926 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1290 18),Z5791,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2240 u108 108),(R (R Z6875 u108 108) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3357⟩,⟨⟨Z562,Z5127,Z562,Z562⟩,⟨Z1427,(R Z6083 u108 108),Z1427,Z1427⟩,⟨(R u49 Z2543 49),Z7114,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R Z5275 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R Z6423 u104 104),Z1788,Z1788⟩,⟨(R u49 Z2920 49),(R (R Z7583 u94 94) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4034 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z5329 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,(R (R Z6508 u94 94) u104 104),Z1828,Z1828⟩,⟨Z2995,(R Z7662 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z232 65),Z4754,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1082 18),Z5598,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2042,Z6719,Z2042,Z2042⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z426 1),Z4969,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5863 u48 48),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6959,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3455⟩,⟨⟨(R Z613 u108 108),(R Z5168 u48 48),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1494 u94 94),(R Z6151 u108 108),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2667,(R Z7167 u116 116),Z2667,Z2667⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4178,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5365 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z6587,Z1897,Z1897⟩,⟨(R u127 Z3057 127),(R (R Z7712 u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z273,(R Z4797 u86 86),Z273,Z273⟩,⟨Z1181,(R Z5703 u48 48),Z1181,Z1181⟩,⟨(R u106 Z2112 106),Z6764,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z485 u42 42),(R Z5032 u48 48),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1390,Z5995,Z1390,Z1390⟩,⟨Z2401,(R Z7004 u108 108),Z2401,Z2401⟩,Z3512⟩,⟨⟨(R u79 Z659 79),(R Z5208 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6252 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 (R u118 Z2781 118) 126),(R (R Z7348 u94 94) u108 108),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4298 u48 48) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z960,(R Z5406 u86 86),Z960,Z960⟩,⟨Z1926,(R Z6632 u104 104),Z1926,Z1926⟩,⟨Z3101,(R (R Z7823 u104 104) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z305 15),(R Z4894 u48 48),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1260 u17 17),Z5762,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2181 106),(R Z6826 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z519 15),(R Z5071 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,Z6032,Z1407,Z1407⟩,⟨(R u49 Z2514 49),(R Z7075 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3566⟩,⟨⟨Z706,(R (R Z5254 u48 48) u84 84),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6302,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7440 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩,⟨⟨⟨Z182,(R Z4538 u48 48),Z182,Z182⟩,⟨(R u18 Z985 18),Z5510,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2001,(R Z6676 u108 108),Z2001,Z2001⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z374 u24 24),(R Z4934 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1298,Z5805,Z1298,Z1298⟩,⟨Z2252,(R Z6890 u94 94),Z2252,Z2252⟩,Z3378⟩,⟨⟨Z580,(R Z5134 u48 48),Z580,Z580⟩,⟨Z1436,(R Z6092 u116 116),Z1436,Z1436⟩,⟨(R u49 Z2595 49),(R Z7120 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3619⟩,⟨⟨(R u15 Z741 15),(R Z5283 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,Z6436,Z1798,Z1798⟩,⟨(R u113 Z2943 113),(R (R Z7615 u104 104) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),(R Z5337 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1838,(R (R Z6516 u94 94) u108 108),Z1838,Z1838⟩,⟨(R u126 Z3004 126),(R (R Z7670 u104 104) u116 116),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4766,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5628 u48 48),Z1129,Z1129⟩,⟨(R Z2051 u48 48),(R Z6726 u108 108),(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z441 65),(R Z4987 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,Z5890,Z1366,Z1366⟩,⟨(R u106 Z2381 106),Z6974,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3467⟩,⟨⟨(R Z617 u108 108),Z5190,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1501,(R Z6159 u116 116),Z1501,Z1501⟩,⟨Z2673,(R Z7304 u116 116),Z2673,Z2673⟩,Z3701⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4206 u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u18 Z876 18),(R Z5374 u86 86),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1905,Z6599,Z1905,Z1905⟩,⟨Z3068,(R (R Z7717 u94 94) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z284,(R Z4834 u48 48),Z284,Z284⟩,⟨(R u88 Z1228 88),Z5723,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2121,(R Z6772 u104 104),Z2121,Z2121⟩,(R u63 Z3269 63)⟩,⟨⟨Z491,(R Z5047 u48 48),Z491,Z491⟩,⟨Z1395,Z6007,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7018 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3521⟩,⟨⟨Z679,(R Z5223 u84 84),Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6266 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R (R Z2802 u86 86) u114 114) 118),(R (R Z7380 u104 104) u116 116),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R u118 (R (R Z2802 u86 86) u114 114) 118)⟩,Z3746⟩⟩,⟨⟨⟨Z158,(R Z4354 u48 48),Z158,Z158⟩,⟨(R Z964 u84 84),(R Z5415 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1955 98),(R Z6652 u104 104),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z3120 u108 108),(R Z7829 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4907,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1267,(R Z5775 u48 48),Z1267,Z1267⟩,⟨Z2191,(R (R Z6834 u94 94) u108 108),Z2191,Z2191⟩,Z3320⟩,⟨⟨(R u79 Z543 79),(R Z5078 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1411,Z6054,Z1411,Z1411⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7102 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3578⟩,⟨⟨(R Z718 u94 94),(R Z5265 u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6330 u108 108),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7567 u94 94),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3829⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4606 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1023,(R Z5528 u48 48),Z1023,Z1023⟩,⟨Z2019,(R Z6686 u108 108),Z2019,Z2019⟩,(R u126 (R u118 Z3208 118) 126)⟩,⟨⟨(R Z379 u24 24),(R Z4939 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u18 Z1305 18),(R Z5812 u48 48),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2300,Z6917,Z2300,Z2300⟩,Z3397⟩,⟨⟨Z588,(R Z5144 u48 48),Z588,Z588⟩,⟨(R Z1444 u84 84),Z6108,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2610 49),(R Z7124 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3645⟩,⟨⟨(R u79 Z745 79),(R Z5301 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z6452 u94 94),Z1808,Z1808⟩,⟨(R u113 Z2953 113),(R Z7626 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3978,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z5310 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1817 u97 97),(R Z6476 u108 108),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2986 u42 42) u62 62),(R (R Z7640 u94 94) u116 116),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4694 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,(R Z5555 u48 48),Z1063,Z1063⟩,⟨Z2029,Z6700,Z2029,Z2029⟩,(R u126 (R u118 Z3220 118) 126)⟩,⟨⟨(R u88 Z396 88),(R Z4946 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1317,Z5830,Z1317,Z1317⟩,⟨Z2343,(R Z6929 u116 116),Z2343,Z2343⟩,Z3417⟩,⟨⟨Z594,(R Z5153 u48 48),Z594,Z594⟩,⟨Z1456,Z6136,Z1456,Z1456⟩,⟨(R u113 Z2636 113),(R (R Z7153 u104 104) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R Z4126 u86 86),Z35,Z35⟩,⟨(R u79 Z788 79),(R Z5352 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1873,Z6571,Z1873,Z1873⟩,⟨(R u63 Z3025 63),(R Z7682 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z261,(R Z4782 u84 84),Z261,Z261⟩,⟨(R Z1154 u24 24),Z5654,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,Z6736,Z2096,Z2096⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z452 65),Z5009,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z5960,Z1376,Z1376⟩,⟨(R u126 Z2388 126),(R Z6984 u94 94),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3495⟩,⟨⟨(R u79 Z645 79),(R (R Z5198 u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,Z6234,Z1508,Z1508⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7336 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4254 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5382 u86 86),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1917,(R Z6611 u108 108),Z1917,Z1917⟩,⟨Z3087,(R (R Z7731 u94 94) u116 116),Z3087,Z3087⟩⟩,⟨⟨Z295,(R Z4864 u48 48),Z295,Z295⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5747 u48 48),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2168 106),(R Z6786 u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u106 Z498 106),(R (R Z5057 u84 84) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1400,Z6016,Z1400,Z1400⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7030 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3539⟩,⟨⟨Z690,(R (R Z5231 u48 48) u84 84),Z690,Z690⟩,⟨(R Z1628 u24 24),(R Z6276 u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2834 127),(R Z7423 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩⟩,⟨⟨⟨Z165,(R Z4406 u48 48),Z165,Z165⟩,⟨(R u18 Z972 18),(R Z5460 u48 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u118 Z1960 118),Z6660,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u63 Z3139 63),(R (R Z7847 u108 108) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4921 u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1286,(R Z5784 u48 48),Z1286,Z1286⟩,⟨(R Z2236 u108 108),(R (R Z6864 u104 104) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3328⟩,⟨⟨(R u79 Z555 79),Z5103,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1423,Z6079,Z1423,Z1423⟩,⟨(R u113 Z2536 113),Z7110,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3598⟩,⟨⟨(R Z723 u94 94),(R Z5272 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1785,Z6415,Z1785,Z1785⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7575 u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3998,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z754 79),(R Z5324 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,Z6490,Z1825,Z1825⟩,⟨(R (R Z2991 u42 42) u62 62),Z7656,(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z225 65),Z4742,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),(R Z5581 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2036,Z6713,Z2036,Z2036⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z415 1),Z4961,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5855,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2348,(R Z6941 u108 108),Z2348,Z2348⟩,Z3437⟩,⟨⟨Z605,Z5160,Z605,Z605⟩,⟨Z1490,Z6147,Z1490,Z1490⟩,⟨Z2664,(R Z7163 u108 108),Z2664,Z2664⟩,Z3680⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4146,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z792 79),(R (R Z5359 u48 48) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1893,Z6580,Z1893,Z1893⟩,⟨(R u127 Z3050 127),(R (R Z7700 u94 94) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z269,(R Z4789 u86 86),Z269,Z269⟩,⟨(R u88 Z1161 88),(R Z5676 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2108 u42 42),Z6744,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z481 u42 42),(R Z5017 u48 48),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1387,Z5972,Z1387,Z1387⟩,⟨(R u106 Z2392 106),(R (R Z6989 u94 94) u116 116),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3506⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,Z6246,Z1517,Z1517⟩,⟨(R u113 Z2743 113),(R Z7340 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4270 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z939 u17 17),(R (R Z5393 u48 48) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z1922 u97 97),(R Z6620 u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z3095,(R (R Z7800 u104 104) u116 116),Z3095,Z3095⟩⟩,⟨⟨(R Z299 u86 86),Z4874,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1247,Z5756,Z1247,Z1247⟩,⟨(R u106 Z2172 106),(R Z6818 u94 94),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u106 Z504 106),(R Z5064 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1404,Z6027,Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z7067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553⟩,⟨⟨Z696,(R (R Z5243 u48 48) u84 84),Z696,Z696⟩,⟨(R u88 Z1650 88),(R Z6283 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2846 127),(R Z7436 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨Z176,Z4470,Z176,Z176⟩,⟨Z979,Z5501,Z979,Z979⟩,⟨(R u118 Z1970 118),Z6672,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨Z349,(R Z4927 u84 84),Z349,Z349⟩,⟨(R u18 Z1293 18),(R Z5792 u48 48),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2241,(R Z6878 u116 116),Z2241,Z2241⟩,Z3359⟩,⟨⟨Z565,Z5128,Z565,Z565⟩,⟨Z1430,(R Z6084 u108 108),Z1430,Z1430⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7115 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3616⟩,⟨⟨(R u15 Z731 15),(R Z5277 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R Z6424 u104 104),Z1789,Z1789⟩,⟨(R u49 Z2921 49),(R Z7584 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R Z5330 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1835,(R Z6512 u94 94),Z1835,Z1835⟩,⟨(R u126 (R u106 Z2997 106) 126),(R Z7664 u116 116),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1084,(R Z5604 u48 48),Z1084,Z1084⟩,⟨Z2043,(R Z6720 u94 94),Z2043,Z2043⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z434 65),(R Z4975 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5864 u48 48),Z1341,Z1341⟩,⟨(R u106 Z2375 106),(R Z6960 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3456⟩,⟨⟨(R Z614 u108 108),(R Z5179 u48 48),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1495 u94 94),(R Z6152 u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2668,(R Z7171 u116 116),Z2668,Z2668⟩,Z3692⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4182,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5369 u48 48) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,Z6588,Z1899,Z1899⟩,⟨(R u127 Z3061 127),(R (R (R Z7713 u94 94) u104 104) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z275,(R Z4809 u48 48),Z275,Z275⟩,⟨(R u88 Z1216 88),(R Z5713 u48 48),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2113 106),Z6766,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3262 127)⟩,⟨⟨Z486,Z5042,Z486,Z486⟩,⟨Z1392,Z5996,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7006 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3514⟩,⟨⟨(R u79 Z660 79),(R Z5212 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6260,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 Z2782 118),(R (R Z7350 u94 94) u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4306 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z961,(R (R Z5408 u48 48) u86 86),Z961,Z961⟩,⟨Z1928,(R (R Z6636 u104 104) u108 108),Z1928,Z1928⟩,⟨Z3110,(R (R (R Z7824 u104 104) u108 108) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z308 15),Z4896,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1262,Z5763,Z1262,Z1262⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6828,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3317⟩,⟨⟨(R u15 Z524 15),(R Z5074 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1408,Z6038,Z1408,Z1408⟩,⟨(R u49 Z2515 49),Z7081,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572⟩,⟨⟨Z708,(R Z5258 u84 84),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6316,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z7441 u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨Z185,(R Z4574 u48 48),Z185,Z185⟩,⟨(R u18 Z986 18),Z5512,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2002,(R (R Z6678 u108 108) u116 116),Z2002,Z2002⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z376 u24 24),(R Z4935 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u18 Z1299 18),(R Z5807 u48 48),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2262,(R Z6894 u104 104),Z2262,Z2262⟩,Z3392⟩,⟨⟨Z581,Z5138,Z581,Z581⟩,⟨Z1439,Z6099,Z1439,Z1439⟩,⟨(R u49 Z2596 49),(R (R Z7121 u94 94) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R (R Z5288 u48 48) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R Z6440 u116 116),Z1799,Z1799⟩,⟨(R u113 Z2946 113),(R Z7617 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4074,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z5340 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1843,(R Z6520 u94 94),Z1843,Z1843⟩,⟨(R u106 Z3007 106),(R Z7672 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z244,(R (R Z4768 u84 84) u86 86),Z244,Z244⟩,⟨Z1142,(R Z5639 u48 48),Z1142,Z1142⟩,⟨(R Z2052 u48 48),Z6727,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z446 65),Z4989,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5943 u116 116),Z1369,Z1369⟩,⟨(R u126 Z2384 126),(R Z6975 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3488⟩,⟨⟨Z618,(R (R Z5194 u84 84) u86 86),Z618,Z618⟩,⟨Z1502,(R Z6160 u116 116),Z1502,Z1502⟩,⟨Z2700,Z7320,Z2700,Z2700⟩,Z3703⟩⟩,⟨⟨⟨Z88,(R (R Z4238 u48 48) u84 84),Z88,Z88⟩,⟨(R u18 Z877 18),(R Z5376 u86 86),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1906,Z6600,Z1906,Z1906⟩,⟨Z3071,(R (R Z7718 u94 94) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z286,(R Z4845 u48 48),Z286,Z286⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5728 u48 48),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2125,(R Z6774 u108 108),Z2125,Z2125⟩,(R u63 Z3271 63)⟩,⟨⟨(R u106 Z492 106),Z5049,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1396,Z6008,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7019 u104 104) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3524⟩,⟨⟨Z681,(R Z5224 u84 84),Z681,Z681⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6268 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,(R (R Z7389 u108 108) u116 116),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4370,Z159,Z159⟩,⟨(R Z965 u84 84),Z5418,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z6654 u108 108),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7831 u104 104) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z4910,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1268,Z5777,Z1268,Z1268⟩,⟨Z2212,(R Z6835 u94 94),Z2212,Z2212⟩,Z3321⟩,⟨⟨(R u79 Z544 79),(R Z5079 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1412,Z6067,Z1412,Z1412⟩,⟨(R u113 Z2530 113),(R Z7104 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3579⟩,⟨⟨Z719,(R Z5266 u84 84),Z719,Z719⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6331 u108 108),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R (R Z2882 u24 24) u54 54),Z7569,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3830⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4630,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1025,Z5533,Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z6687 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 (R u118 Z3211 118) 126)⟩,⟨⟨(R u88 Z382 88),(R Z4941 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u18 Z1306 18),Z5823,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2319,Z6920,Z2319,Z2319⟩,Z3399⟩,⟨⟨Z589,Z5146,Z589,Z589⟩,⟨(R Z1445 u84 84),Z6112,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2632 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3647⟩,⟨⟨(R u79 Z746 79),(R (R Z5303 u48 48) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1810,Z6460,Z1810,Z1810⟩,⟨(R u113 Z2955 113),(R Z7627 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3982 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z5315 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,Z6480,Z1818,Z1818⟩,⟨(R (R Z2988 u42 42) u62 62),(R Z7642 u94 94),(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4710 u48 48),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1065,(R Z5562 u48 48),Z1065,Z1065⟩,⟨Z2031,(R Z6706 u116 116),Z2031,Z2031⟩,(R u126 (R Z3226 u94 94) 126)⟩,⟨⟨(R Z401 u104 104),(R (R Z4948 u48 48) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1318,(R Z5832 u48 48),Z1318,Z1318⟩,⟨Z2344,Z6934,Z2344,Z2344⟩,Z3418⟩,⟨⟨Z599,Z5154,Z599,Z599⟩,⟨Z1470,Z6139,Z1470,Z1470⟩,⟨(R Z2645 u116 116),(R Z7154 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4134,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),(R Z5353 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1874,Z6572,Z1874,Z1874⟩,⟨(R u63 Z3037 63),Z7684,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z262,(R Z4785 u86 86),Z262,Z262⟩,⟨(R u88 Z1156 88),Z5655,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),(R Z6737 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3255 127)⟩,⟨⟨Z455,Z5010,Z455,Z455⟩,⟨Z1377,Z5966,Z1377,Z1377⟩,⟨Z2389,(R (R Z6985 u94 94) u104 104),Z2389,Z2389⟩,Z3496⟩,⟨⟨(R u79 Z646 79),(R (R Z5199 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,Z6236,Z1511,Z1511⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7337,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4258 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5386 u48 48) u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1918 u97 97),(R Z6612 u108 108),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z3091,(R (R Z7777 u104 104) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R Z296 u86 86),Z4866,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5748 u48 48),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u106 Z2169 106),(R Z6790 u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u106 Z500 106),(R Z5059 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1401,(R Z6018 u116 116),Z1401,Z1401⟩,⟨(R Z2503 u108 108),Z7055,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3540⟩,⟨⟨Z691,(R Z5232 u84 84),Z691,Z691⟩,⟨(R Z1630 u24 24),Z6278,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2837 127),(R Z7427 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩,⟨⟨⟨Z167,Z4422,Z167,Z167⟩,⟨(R u18 Z973 18),(R Z5477 u48 48),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6663 u116 116),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z343 79),(R Z4923 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,Z5786,Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R Z6865 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩,⟨⟨(R u79 Z556 79),Z5104,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1424,Z6080,Z1424,Z1424⟩,⟨(R u113 Z2538 113),(R Z7111 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3613⟩,⟨⟨(R u15 Z726 15),(R (R Z5273 u48 48) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,Z6416,Z1786,Z1786⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7577,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z5327 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,(R Z6500 u94 94),Z1826,Z1826⟩,⟨(R u126 Z2992 126),(R Z7657 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4747 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R Z5582 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2037,Z6715,Z2037,Z2037⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z421 1),Z4966,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1338 u82 82),(R Z5857 u48 48),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2357,Z6942,Z2357,Z2357⟩,Z3439⟩,⟨⟨Z608,(R Z5161 u48 48),Z608,Z608⟩,⟨Z1492,Z6148,Z1492,Z1492⟩,⟨Z2665,(R (R Z7164 u108 108) u116 116),Z2665,Z2665⟩,Z3686⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4154,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z793 79),(R Z5363 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1894,(R Z6583 u108 108),Z1894,Z1894⟩,⟨(R u127 Z3051 127),(R (R Z7702 u94 94) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z270,(R Z4790 u86 86),Z270,Z270⟩,⟨(R u88 Z1162 88),(R Z5694 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2109,(R Z6745 u116 116),Z2109,Z2109⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z483 u42 42),Z5019,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1388,(R Z5987 u94 94),Z1388,Z1388⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6991 u94 94),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3508⟩,⟨⟨(R u79 Z657 79),(R (R Z5205 u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1522 u62 62),Z6248,(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u113 Z2744 113),Z7342,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4290 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z940 u17 17),(R Z5394 u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1923 u97 97),Z6627,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3096,(R (R Z7809 u108 108) u116 116),Z3096,Z3096⟩⟩,⟨⟨Z300,(R Z4879 u48 48),Z300,Z300⟩,⟨Z1248,(R Z5757 u48 48),Z1248,Z1248⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6822 u104 104),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,(R u127 Z3298 127)⟩,⟨⟨Z506,(R (R Z5069 u48 48) u84 84),Z506,Z506⟩,⟨Z1405,Z6028,Z1405,Z1405⟩,⟨(R u49 Z2510 49),Z7070,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3557⟩,⟨⟨Z697,(R Z5245 u84 84),Z697,Z697⟩,⟨(R Z1655 u94 94),Z6290,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2847 127),(R (R Z7437 u94 94) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3797⟩⟩,⟨⟨⟨Z178,(R Z4498 u48 48),Z178,Z178⟩,⟨Z980,(R Z5504 u48 48),Z980,Z980⟩,⟨Z1977,(R Z6674 u108 108),Z1977,Z1977⟩,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨Z353,(R Z4928 u84 84),Z353,Z353⟩,⟨(R u18 Z1296 18),Z5802,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2250,(R Z6882 u116 116),Z2250,Z2250⟩,Z3372⟩,⟨⟨Z567,Z5129,Z567,Z567⟩,⟨Z1432,Z6087,Z1432,Z1432⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7117,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3617⟩,⟨⟨(R u15 Z732 15),(R (R Z5281 u48 48) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z6428,Z1796,Z1796⟩,⟨(R u49 Z2932 49),(R Z7587 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4058 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z5331 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1836,(R (R Z6514 u94 94) u108 108),Z1836,Z1836⟩,⟨(R u126 Z2998 126),Z7666,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4758,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1093 18),Z5606,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2046,Z6722,Z2046,Z2046⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z437 65),Z4980,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,Z5866,Z1363,Z1363⟩,⟨(R u106 Z2379 106),(R Z6971 u94 94),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3463⟩,⟨⟨(R Z615 u108 108),(R Z5187 u48 48),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1496 u94 94),Z6155,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2670,Z7295,Z2670,Z2670⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4190 u84 84) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5371 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1900,(R Z6591 u116 116),Z1900,Z1900⟩,⟨(R u127 Z3062 127),(R (R Z7714 u94 94) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z277,Z4817,Z277,Z277⟩,⟨(R u88 Z1217 88),Z5715,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2115 106),Z6767,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z488,(R Z5043 u48 48),Z488,Z488⟩,⟨Z1393,Z6000,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7016 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3517⟩,⟨⟨Z669,(R (R Z5218 u48 48) u84 84),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6262,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u126 (R u118 Z2787 118) 126),(R (R Z7378 u104 104) u108 108),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3742⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨Z962,(R (R Z5412 u48 48) u86 86),Z962,Z962⟩,⟨Z1933,(R Z6640 u104 104),Z1933,Z1933⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7826 u104 104) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4898 u48 48),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1264,(R Z5764 u48 48),Z1264,Z1264⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6830 u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3318⟩,⟨⟨(R u15 Z531 15),(R Z5076 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,Z6040,Z1409,Z1409⟩,⟨(R u49 Z2516 49),(R Z7096 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3575⟩,⟨⟨Z712,(R Z5259 u84 84),Z712,Z712⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6320,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2855,(R Z7443 u94 94),Z2855,Z2855⟩,Z3826⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4598,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z990,(R Z5517 u48 48),Z990,Z990⟩,⟨Z2015,(R (R Z6679 u108 108) u116 116),Z2015,Z2015⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z377 u24 24),(R Z4937 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u18 Z1302 18),Z5809,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6896 u108 108),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3394⟩,⟨⟨Z585,Z5139,Z585,Z585⟩,⟨(R Z1441 u84 84),Z6100,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2597 49),(R Z7122 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3642⟩,⟨⟨(R u79 Z743 79),(R Z5290 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,Z6447,Z1800,Z1800⟩,⟨(R u113 Z2947 113),(R Z7623 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4106 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),(R Z5344 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u98 Z1848 98),(R (R Z6522 u94 94) u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u126 (R u106 Z3010 106) 126),(R Z7678 u108 108),(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨Z247,(R Z4774 u84 84),Z247,Z247⟩,⟨(R Z1150 u24 24),(R Z5647 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2055 u48 48),(R Z6728 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z447 65),(R Z4998 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5955,Z1370,Z1370⟩,⟨(R u106 Z2385 106),(R Z6977 u108 108),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3489⟩,⟨⟨(R u15 Z621 15),(R (R Z5195 u84 84) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z6166,Z1503,Z1503⟩,⟨(R u49 Z2719 49),(R Z7332 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4239 u48 48) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 (R Z885 u17 17) 18),(R (R Z5378 u48 48) u86 86),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1911,(R Z6604 u104 104),Z1911,Z1911⟩,⟨Z3082,(R (R Z7723 u94 94) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z288,(R Z4855 u48 48),Z288,Z288⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5739 u48 48),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2128,Z6775,Z2128,Z2128⟩,(R u63 Z3273 63)⟩,⟨⟨(R u106 Z495 106),(R Z5051 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1397,(R Z6011 u108 108),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7021 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3528⟩,⟨⟨Z684,(R Z5225 u84 84),Z684,Z684⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6270,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R Z7392 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩⟩,⟨⟨⟨Z160,Z4374,Z160,Z160⟩,⟨(R Z966 u84 84),Z5422,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1957 98),(R Z6655 u108 108),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7834 u108 108) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4911,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1282,(R Z5779 u48 48),Z1282,Z1282⟩,⟨Z2214,(R (R Z6836 u94 94) u116 116),Z2214,Z2214⟩,Z3324⟩,⟨⟨(R u79 Z545 79),(R Z5080 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,Z6068,Z1413,Z1413⟩,⟨(R u113 Z2531 113),Z7106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3589⟩,⟨⟨(R Z720 u94 94),(R Z5268 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R Z6332 u108 108),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R (R Z2883 u24 24) u54 54),Z7570,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3832⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4634 u48 48),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1027,(R Z5538 u48 48),Z1027,Z1027⟩,⟨(R Z2025 u104 104),(R Z6688 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u126 (R u118 Z3214 118) 126)⟩,⟨⟨(R u88 Z385 88),(R Z4942 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,(R Z5824 u48 48),Z1307,Z1307⟩,⟨Z2326,(R Z6921 u94 94),Z2326,Z2326⟩,Z3412⟩,⟨⟨Z590,Z5148,Z590,Z590⟩,⟨(R Z1446 u84 84),Z6120,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2633 113),(R Z7127 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3651⟩,⟨⟨(R u79 Z747 79),(R Z5305 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u97 97),Z6472,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2956 113),(R Z7631 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3986 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z5317 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1823,(R Z6482 u116 116),Z1823,Z1823⟩,⟨(R Z2989 u42 42),(R Z7653 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4714 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),(R Z5573 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2033,(R Z6707 u116 116),Z2033,Z2033⟩,(R u63 Z3233 63)⟩,⟨⟨Z406,(R Z4949 u86 86),Z406,Z406⟩,⟨Z1324,(R Z5833 u48 48),Z1324,Z1324⟩,⟨Z2345,(R Z6935 u94 94),Z2345,Z2345⟩,Z3432⟩,⟨⟨Z602,Z5155,Z602,Z602⟩,⟨Z1471,Z6140,Z1471,Z1471⟩,⟨Z2655,(R (R Z7155 u104 104) u116 116),Z2655,Z2655⟩,Z3666⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4138,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z790 79),(R Z5354 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1879,(R Z6576 u104 104),Z1879,Z1879⟩,⟨(R u127 Z3045 127),(R Z7686 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z263,(R Z4787 u86 86),Z263,Z263⟩,⟨(R u88 Z1158 88),(R Z5659 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),(R Z6741 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3256 127)⟩,⟨⟨Z459,Z5012,Z459,Z459⟩,⟨Z1381,Z5967,Z1381,Z1381⟩,⟨(R u126 Z2390 126),(R (R Z6987 u94 94) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3498⟩,⟨⟨(R u79 Z647 79),(R (R Z5200 u84 84) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,Z6242,Z1512,Z1512⟩,⟨(R u113 Z2738 113),(R Z7338 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4262 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z917,(R Z5387 u86 86),Z917,Z917⟩,⟨(R Z1919 u97 97),Z6615,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3093,(R (R Z7788 u108 108) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R Z297 u86 86),Z4868,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1235,Z5750,Z1235,Z1235⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6815 u116 116),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u106 Z501 106),(R Z5061 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1402,(R Z6019 u116 116),Z1402,Z1402⟩,⟨(R Z2504 u104 104),Z7056,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3542⟩,⟨⟨Z692,(R Z5236 u84 84),Z692,Z692⟩,⟨(R Z1631 u24 24),Z6280,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2840 127),(R Z7429 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩⟩,⟨⟨⟨Z172,(R Z4454 u48 48),Z172,Z172⟩,⟨(R u18 Z974 18),(R Z5484 u48 48),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u98 Z1968 98),(R Z6664 u116 116),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨(R u79 Z344 79),(R Z4924 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1288,Z5790,Z1288,Z1288⟩,⟨(R Z2238 u108 108),(R (R Z6866 u104 104) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩,⟨⟨(R u79 Z557 79),(R Z5111 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1426,(R Z6082 u108 108),Z1426,Z1426⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R Z7113 u108 108),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3614⟩,⟨⟨(R u15 Z727 15),(R Z5274 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,Z6420,Z1787,Z1787⟩,⟨Z2912,(R (R Z7581 u94 94) u104 104),Z2912,Z2912⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4014,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z5328 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1827,(R Z6504 u94 94),Z1827,Z1827⟩,⟨(R u106 Z2994 106),Z7659,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4751 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1081 18),(R Z5594 u48 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2040,Z6716,Z2040,Z2040⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z424 1),Z4968,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5858 u48 48),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R (R Z2369 u42 42) u48 48) u62 62),(R Z6943 u116 116),(R (R (R Z2369 u42 42) u48 48) u62 62),(R (R (R Z2369 u42 42) u48 48) u62 62)⟩,Z3454⟩,⟨⟨Z612,Z5167,Z612,Z612⟩,⟨Z1493,(R Z6150 u108 108),Z1493,Z1493⟩,⟨Z2666,(R Z7166 u108 108),Z2666,Z2666⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4174 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z794 79),(R Z5364 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1896,(R Z6584 u108 108),Z1896,Z1896⟩,⟨(R u127 Z3056 127),(R (R Z7705 u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z271,(R (R Z4795 u48 48) u86 86),Z271,Z271⟩,⟨Z1171,(R Z5698 u48 48),Z1171,Z1171⟩,⟨(R u106 Z2110 106),Z6747,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z484 u42 42),(R Z5025 u48 48),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1389,(R Z5988 u94 94),Z1389,Z1389⟩,⟨(R u126 Z2394 126),(R Z7002 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3510⟩,⟨⟨(R u79 Z658 79),(R (R Z5206 u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z7346 u94 94) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4294 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z941 u17 17),(R (R Z5404 u48 48) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1924,Z6628,Z1924,Z1924⟩,⟨Z3097,(R (R Z7818 u104 104) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z302 15),(R Z4890 u48 48),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1259 u17 17),Z5759,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6824 u108 108),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z518 15),(R Z5070 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,Z6031,Z1406,Z1406⟩,⟨(R u49 Z2511 49),(R Z7071 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩,⟨⟨Z702,(R Z5248 u84 84),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6292,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7439 u94 94) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨Z180,Z4506,Z180,Z180⟩,⟨(R u18 Z984 18),Z5509,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1978,(R Z6675 u108 108),Z1978,Z1978⟩,(R u127 Z3162 127)⟩,⟨⟨Z366,(R (R Z4933 u48 48) u84 84),Z366,Z366⟩,⟨(R u18 Z1297 18),(R Z5803 u48 48),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2251,Z6889,Z2251,Z2251⟩,Z3375⟩,⟨⟨Z576,Z5130,Z576,Z576⟩,⟨Z1433,Z6088,Z1433,Z1433⟩,⟨Z2594,(R Z7119 u94 94),Z2594,Z2594⟩,Z3618⟩,⟨⟨(R u15 Z735 15),(R Z5282 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,(R Z6430 u108 108),Z1797,Z1797⟩,⟨(R u113 Z2940 113),(R (R Z7613 u104 104) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R (R Z5336 u48 48) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1837,(R (R Z6515 u94 94) u108 108),Z1837,Z1837⟩,⟨(R u126 (R u106 Z3003 106) 126),(R (R Z7668 u104 104) u108 108),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨(R u65 Z238 65),Z4762,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5613 u48 48),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2049,(R Z6724 u104 104),Z2049,Z2049⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z440 65),Z4981,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5869 u48 48),Z1364,Z1364⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6973,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3465⟩,⟨⟨(R Z616 u108 108),(R Z5188 u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1497 u94 94),Z6156,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2671,(R Z7296 u94 94),Z2671,Z2671⟩,Z3699⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4194 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u18 Z875 18),(R Z5373 u86 86),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1901,(R Z6592 u116 116),Z1901,Z1901⟩,⟨(R u127 Z3063 127),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z282,(R Z4822 u48 48),Z282,Z282⟩,⟨(R u88 Z1218 88),(R Z5721 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2116 106),(R Z6768 u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3264⟩,⟨⟨(R u106 Z489 106),Z5045,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,(R Z6004 u104 104),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7017 u104 104) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3519⟩,⟨⟨Z671,(R Z5222 u84 84),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6264,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z7379 u104 104),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3745⟩⟩,⟨⟨⟨Z148,Z4326,Z148,Z148⟩,⟨Z963,(R (R Z5413 u48 48) u86 86),Z963,Z963⟩,⟨Z1939,(R (R Z6644 u104 104) u116 116),Z1939,Z1939⟩,⟨(R Z3119 u116 116),(R (R Z7827 u104 104) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4899 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1265,Z5774,Z1265,Z1265⟩,⟨Z2189,(R (R Z6832 u94 94) u104 104),Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u79 Z539 79),(R Z5077 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1410,Z6052,Z1410,Z1410⟩,⟨(R u49 Z2518 49),(R Z7100 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3577⟩,⟨⟨Z715,(R (R Z5264 u48 48) u84 84),Z715,Z715⟩,⟨(R u98 Z1751 98),(R Z6324 u104 104),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2859,(R (R Z7471 u104 104) u116 116),Z2859,Z2859⟩,Z3828⟩⟩,⟨⟨⟨Z189,Z4602,Z189,Z189⟩,⟨(R Z995 u24 24),Z5521,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2016,(R (R Z6680 u108 108) u116 116),Z2016,Z2016⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z378 u24 24),(R Z4938 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u18 Z1303 18),(R Z5811 u48 48),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6900,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3395⟩,⟨⟨Z586,Z5140,Z586,Z586⟩,⟨(R Z1442 u84 84),Z6106,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2598 49),(R (R Z7123 u94 94) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644⟩,⟨⟨(R u79 Z744 79),(R (R Z5299 u48 48) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1801,(R Z6450 u94 94),Z1801,Z1801⟩,⟨(R u113 Z2952 113),(R (R Z7624 u108 108) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R (R Z5348 u48 48) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6531 u94 94),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z3018,(R (R Z7679 u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z250,(R Z4775 u84 84),Z250,Z250⟩,⟨(R Z1151 u24 24),(R Z5648 u48 48),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z449 65),Z5002,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5956,Z1371,Z1371⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6979 u116 116),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3491⟩,⟨⟨(R u15 Z622 15),(R (R Z5196 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1505,Z6167,Z1505,Z1505⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7334,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4246 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z5379 u86 86),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1912,Z6607,Z1912,Z1912⟩,⟨Z3085,(R (R (R Z7724 u94 94) u108 108) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z291,Z4859,Z291,Z291⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5743 u48 48),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2135 u97 97),(R Z6776 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z496,(R Z5052 u48 48),Z496,Z496⟩,⟨Z1398,(R Z6012 u108 108),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7027 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3531⟩,⟨⟨Z688,(R Z5226 u84 84),Z688,Z688⟩,⟨Z1606,Z6272,Z1606,Z1606⟩,⟨(R u63 Z2815 63),(R Z7396 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩⟩,⟨⟨⟨Z161,Z4398,Z161,Z161⟩,⟨(R Z967 u84 84),(R Z5427 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u118 Z1958 118),(R Z6656 u108 108),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7837 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4917 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1283,Z5781,Z1283,Z1283⟩,⟨Z2229,(R Z6838 u94 94),Z2229,Z2229⟩,Z3325⟩,⟨⟨(R u79 Z550 79),(R Z5083 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,Z6072,Z1414,Z1414⟩,⟨(R u113 Z2533 113),(R Z7107 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3593⟩,⟨⟨(R Z721 u94 94),(R Z5269 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1765,Z6336,Z1765,Z1765⟩,⟨(R Z2884 u24 24),(R Z7571 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3842⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4678 u48 48),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1046 u17 17),(R Z5547 u48 48),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2027 u104 104),(R Z6692 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u126 Z3215 126)⟩,⟨⟨(R u88 Z391 88),(R Z4943 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u18 Z1308 18),Z5826,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2338,(R Z6925 u104 104),Z2338,Z2338⟩,Z3413⟩,⟨⟨Z591,Z5149,Z591,Z591⟩,⟨Z1452,(R Z6128 u94 94),Z1452,Z1452⟩,⟨(R u113 Z2634 113),Z7144,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3658⟩,⟨⟨(R u79 Z748 79),(R (R Z5307 u48 48) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u97 97),(R Z6474 u108 108),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2958 113),(R (R Z7636 u94 94) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27988 ok27988)
