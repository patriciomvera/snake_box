import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s36111 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473693) (lf 1062970465587003440) (lf 90119)) (node (lf 2214797329) (lf 16912769148) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 8855419057754612645974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 801715503818473480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3244369) (lf 1099005860212703312) (lf 11476787339)) (node (lf 15839084684) (lf 8855364976076177129488) (lf 15839084684) (lf 15839084684)) (node (lf 1071978770998018190) (lf 882786897200971796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 1062926485121531916) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1135030259721961496) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 1004411580500721714) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 990873288056635412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 11678277678) (lf 12550627467) (lf 12550627467)) (node (lf 8389140541) (lf 9150593966940080570422) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 122609640030288) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 8117414162626811232298) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3457327) (lf 9002902918560800620594) (lf 1335443)) (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 105012487651336) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 7231952413996934955016) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155211) (lf 3178845) (lf 1155211) (lf 1155211)) (node (lf 855780147877691534) (lf 9298167898639304491024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668770955282) (lf 1099000914557960212) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 138555110105330) (lf 6789149498030877360148) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 8265069172313467502620) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 972882535221231672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 882796790993518630) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 1116999922186387510) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 117660629778496) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1062972121699680338) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 882806686598234160) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8560172056890246201400) (lf 9597689991)) (node (lf 3288653833) (lf 1116971880478343184) (lf 3288653833) (lf 3288653833)) (node (lf 14832722117) (lf 1062924286098661384) (lf 14832722117) (lf 14832722117)) (node (lf 16040943791) (lf 8560136001704948105224) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 3959873587) (lf 927841584031383576) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 93464864358442) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 81369229557780) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 105564055535640) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 8855256906177794457646) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 990899676537126980) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 7305757421183091310630) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414155484147122316) (lf 1135009371618508858) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 119860592590926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1099008059235991647) (lf 16040911015) (lf 16040911015)) (node (lf 17248821441) (lf 1044938474622779440) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9731907717) (lf 3227975) (lf 7969903270327254335548) (lf 9731907717)) (node (lf 1342130966965370923) (lf 7084369458605781860368) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 972854491702034444) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 666609713886167052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44532435656717) (lf 3539313) (lf 44532435656717) (lf 44532435656717)) (node (lf 958515) (lf 1080977167783411736) (lf 958515) (lf 958515)) (node (lf 66526426882073) (lf 115455096930352) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554777) (lf 7969822183543728963604) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107194376) (lf 837759151358033948) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393259) (lf 8265105211006091182126) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537232) (lf 1044943972181205062) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513899808129212) (lf 8707908129171172032550) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826977) (lf 1080977171206242382) (lf 1826977) (lf 1826977)) (node (lf 1876165) (lf 9298239990318203011150) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 8707529810309797806088) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 1044946171204288560) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1099008059235991600) (lf 1106053)) (node (lf 6509830161) (lf 1080981569252753494) (lf 6509830161) (lf 6509830161)) (node (lf 15638143175) (lf 9150666042126304673878) (lf 15638143175) (lf 15638143175)) (node (lf 200118633341034) (lf 74772159791112) (lf 200118633341034) (lf 200118633341034))) (node (node (lf 13624500363) (lf 3227987) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 119856431841296) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 81370236452884) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 7453313345080875483148) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 3408255) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 8855220867485170778140) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1004418177570586674) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854496202495295672) (lf 8560262109091584475156) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1286173) (lf 878304194132918326) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 9298023806540972556346) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 122610311200848) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 846774590507466800) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 1098976173398556722) (lf 10000343173)) (node (lf 100617059360903) (lf 1135043456478969976) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 909801897895477256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 7748461248061741924360) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 3342685) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 10469212184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 1004403883113906214) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 8560036929110215540756) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 1008895936393117712) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 123155772080156) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 1062972119954849848) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 972868784883105830) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 927843788759089210) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 136352327729216) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1062968266563772504) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 945857082320945200) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 972878680488017976) (lf 11208351879)) (node (lf 7046750217) (lf 85771570872336) (lf 7046750217) (lf 7046750217)) (node (lf 14832722061) (lf 1004393985764278284) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 9002902895471056437256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3178861) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 12482723864) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 105015708942384) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 1062930883168043028) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14429642887) (lf 117658683621400) (lf 14429642887) (lf 14429642887)) (node (lf 16644513974) (lf 105564793733166) (lf 16644513974) (lf 16644513974)) (node (lf 778331) (lf 1062957271447494724) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 9002857875967457067046) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778273) (lf 13087801408) (lf 778273) (lf 778273)) (node (lf 565315) (lf 138552290541646) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 6789032397843495747592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 972885277557686320) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2885787659) (lf 3162443) (lf 1044938474622943292) (lf 2885787659)) (node (lf 11745452171) (lf 102264245534736) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1098955282677751820) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507124990184) (lf 747674507178983436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 958521) (lf 14630469656) (lf 958521) (lf 958521)) (node (lf 1549304248486510616) (lf 127556167467056) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905775325369) (lf 846758099175309332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 9150593962542034059310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345474265) (lf 1099000917913403462) (lf 141302345474265) (lf 141302345474265)) (node (lf 1056863) (lf 846770192460939306) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 14362632278) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 6789149491433807593480) (lf 7315742763) (lf 7315742763)) (node (lf 3490065) (lf 118753162035248) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 7969822200036403380274) (lf 1597573)) (node (lf 15100813469) (lf 1008926176385433690) (lf 15100813469) (lf 15100813469)) (node (lf 14564237449) (lf 9150666047623862812768) (lf 14564237449) (lf 14564237449)) (node (lf 16175177963) (lf 1062924286098276360) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094371930122) (lf 3359063) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 91276186993368266130636814) (lf 138548129792016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513271052884099088) (lf 1004423673115541524) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2007157) (lf 846753701128798220) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 102265520676922) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 102265050841116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 1044957721042681906) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 8707908119275567382548) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 13087719478) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 136351925076026) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 129757338239056) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 97861903990832) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 8707908135768241799218) (lf 13221666949)) (node (lf 1035923583015338118) (lf 819734300642705424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 945830694914506760) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 8707691939896383438856) (lf 7584210991) (lf 7584210991))) (node (node (lf 1286285) (lf 3440993) (lf 1286285) (lf 1286285)) (node (lf 35737416622097) (lf 1134992876326060056) (lf 35737416622097) (lf 35737416622097)) (node (lf 1089988771729391762) (lf 122606687223846) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 8560054943508725055508) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 1116999919636250640) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846489067548) (lf 1004411581171810364) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366109) (lf 1098969576328527910) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719763613) (lf 963877535123947578) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241712) (lf 9150548936441364922432) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927751) (lf 1044957723861254236) (lf 7449927751) (lf 7449927751)) (node (lf 17249050865) (lf 1062950674377408560) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 1098979471933440056) (lf 13356032135)) (node (lf 466953) (lf 9297861653864642740240) (lf 466953) (lf 466953)) (node (lf 15906414733) (lf 882782499154460684) (lf 15906414733) (lf 15906414733)) (node (lf 62129722695729) (lf 1044909887320621064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892968591) (lf 3309933) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177395601554) (lf 963875879145439256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571270) (lf 122608700391472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 7231925398996240449556) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759285257) (lf 123158389325848) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 113261375242286) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1004413780866187334) (lf 1827035) (lf 1827035)) (node (lf 141304224653533) (lf 972868784883367974) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 1080969474624847936) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 9150548944137946316878) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 6124985639985762959368) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 108857020432432) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885902347) (lf 3293515) (lf 9002983988851651575868) (lf 2885902347)) (node (lf 102816082649227) (lf 7896071233846752313360) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 105013292957716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 801717702841729036) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 958485) (lf 16912449560) (lf 958485) (lf 958485)) (node (lf 16711885015) (lf 134153237332016) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 882786896194338836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107127819) (lf 981891931620196380) (lf 6107127819) (lf 6107127819)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1004421477716131914) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974959) (lf 972870983906361386) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 15033720928) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 136354072559706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 7969741112153366380552) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 134148203872304) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 8560136024794692288562) (lf 1597575)) (node (lf 1008911880453062800) (lf 1080987066810892384) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118760544960648) (lf 1004379691844468744) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177957) (lf 801715505831755784) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720907) (lf 3277145) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 8265123208911926280208) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618214931) (lf 1062930883168428052) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 1062926485121794060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 12013756563) (lf 12013756563)) (node (lf 4362543159) (lf 8265006121918684200988) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675210) (lf 1004410481391730744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 8560054953404329705510) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 1008906383028650038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 113262583201856) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 1004423677276291154) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 1044932977064558640) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 8560136028093227171896) (lf 4764852231)) (node (lf 466983) (lf 9663873040) (lf 466983) (lf 466983)) (node (lf 14698504331) (lf 1004423672310235144) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 846751502105542664) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3539297) (lf 3154239499) (lf 3154239499)) (node (lf 7583834161) (lf 1008901980485435416) (lf 7583834161) (lf 7583834161)) (node (lf 48934106587207) (lf 1098983323579875366) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 846758097833033748) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 107214061027352) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 9298167905236374257692) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 1044957721713770556) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 828753596270444582) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 1080966176089964602) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 9298167925027583557696) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577798375) (lf 1062977062656868447) (lf 16577798375) (lf 16577798375)) (node (lf 17249018081) (lf 909830483788398640) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1140924423) (lf 3293509) (lf 8560280143281303289912) (lf 1140924423)) (node (lf 7046897713) (lf 7895990169053459496976) (lf 7046897713) (lf 7046897713)) (node (lf 129755929673868) (lf 76972189941772) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129454063665) (lf 8707908112678497615880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361898509) (lf 3408241) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825623061) (lf 1135012667535654936) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 5369225264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 8560090972305744085012) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84626873552489231146975240) (lf 138549404860440) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800657) (lf 1004418178912763974) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664395965) (lf 8560235097389424853030) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 13826023502) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 8855446074954330406990) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 6936642379230459625480) (lf 16175145189) (lf 16175145189)) (node (lf 3457287) (lf 1098987168514752560) (lf 3457287) (lf 3457287)))) (node (node (node (lf 9597722763) (lf 3490127) (lf 9002983996548232970314) (lf 9597722763)) (node (lf 15906201741) (lf 9298023783451228373008) (lf 15906201741) (lf 15906201741)) (node (lf 131405532717199) (lf 1004400583371014164) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 76971183046668) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724123619464) (lf 3375485) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 1008926169741606936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 1004403883919212594) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 9002902902068126203924) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 123157516910646) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 1062972121162809418) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 1098971775351783466) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 16107044931) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 138553498501216) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 9002758780282980319240) (lf 16040943787) (lf 16040943787)) (node (lf 3490073) (lf 1044953867785797680) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 1098999263142838320) (lf 155655)) (node (lf 4362346521) (lf 16913031292) (lf 4362346521) (lf 4362346521)) (node (lf 14564253893) (lf 9150566962934502342742) (lf 14564253893) (lf 14564253893)) (node (lf 1941613) (lf 828737101985349640) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3293521) (lf 8707908156658962727000) (lf 13624270987)) (node (lf 129754989936780) (lf 9150512881256066826256) (lf 129754989936780) (lf 129754989936780)) (node (lf 8781650092016033906830) (lf 1004410478975811604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 1098955282677366796) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 1117024657037197336) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 1004413779524010034) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812229816) (lf 1044916484390387732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111115) (lf 13087653934) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 9298167919530025418806) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 118753631862864) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 9002983978956046925866) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3522863) (lf 9002920932959310135346) (lf 1597587)) (node (lf 3691372583) (lf 1117024662070427760) (lf 3691372583) (lf 3691372583)) (node (lf 58829979639883) (lf 1004400582565707784) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 7305739390291907379208) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940485) (lf 3244381) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260774) (lf 9150666003643397701648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 122606686961702) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136355885498596) (lf 6936723450620822208532) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1677893651) (lf 13087408144) (lf 1677893651) (lf 1677893651)) (node (lf 35737953558553) (lf 8855364982673246896156) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1004421476508172344) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 891803990382477350) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 1135007172595253302) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 119859653066816) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1099000918718709842) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 891813885987192880) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 9002893914660080746552) (lf 10134560903)) (node (lf 7046832167) (lf 1134986279256260624) (lf 7046832167) (lf 7046832167)) (node (lf 15906463941) (lf 1098953083654496264) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 8707709954294892953608) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3424615) (lf 9731956871) (lf 9731956871)) (node (lf 7718002739) (lf 12214255640) (lf 7718002739) (lf 7718002739)) (node (lf 65426780905495) (lf 1004423674591936554) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 972858889278455828) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 113262784528408) (lf 12282159251) (lf 12282159251)) (node (lf 12886417590) (lf 102266258800686) (lf 12886417590) (lf 12886417590)) (node (lf 1135030266232520860) (lf 1004423676336767044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 846767994779959334) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615890572) (lf 1135014320964337722) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 123159127523406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959)) (node (lf 9482761497348356702400) (lf 1062952873400696880) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 79174032212100) (lf 3260743) (lf 8560199080687033729084) (lf 79174032212100)) (node (lf 1342130966160039946) (lf 100065222246416) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 44535523139655) (lf 1004421473555382284) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347177) (lf 666609716033650700) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44533509398541) (lf 3539315) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852154901) (lf 1117005965339246616) (lf 7852154901) (lf 7852154901)) (node (lf 66526963769369) (lf 118753631862832) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554745) (lf 8117396136133673811988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 878304192388087836) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8855401021365870575662) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 1044957722384859206) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9335178535360133824700) (lf 9003056034351061729318) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269911) (lf 1080977173353726030) (lf 1269911) (lf 1269911)) (node (lf 1613957) (lf 119861129461846) (lf 1613957) (lf 1613957)) (node (lf 7449976939) (lf 9002677715489687502856) (lf 7449976939) (lf 7449976939)) (node (lf 3326221) (lf 1062960569982206000) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 6936804531906789441586) (lf 1138821)) (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 14564253833) (lf 8855446081551400173658) (lf 14564253833) (lf 14564253833)) (node (lf 200119438647402) (lf 972852292208689160) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 123154966773776) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 122605479264276) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 828739302619283468) (lf 16846315699) (lf 16846315699))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 100066027552796) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1004421476105519154) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 8707836061681529323540) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 864791194952532022) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 8855364999165921312826) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 127550328922192) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 882803388063301680) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 8560262125584258891826) (lf 13221568645)) (node (lf 127005875364007) (lf 1135043458626453624) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1004413776705437704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 7969822176946659196936) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187981) (lf 3318163) (lf 1187981) (lf 1187981)) (node (lf 4362477615) (lf 981870486713761816) (lf 4362477615) (lf 4362477615)) (node (lf 133605361344659) (lf 1004406082137194534) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147495) (lf 9002758786880050085908) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1008913528579162128) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 131951865233436) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 1099000916973879352) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 990883183661023270) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 927848738104918074) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 138551351017536) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1062972122102333528) (lf 7449944167) (lf 7449944167)) (node (lf 8657969217) (lf 972878680487821360) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 990893079265935416) (lf 13355835527)) (node (lf 466993) (lf 8043483056850111528976) (lf 466993) (lf 466993)) (node (lf 15906463885) (lf 76972189679628) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 9002920909869565952008) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3195245) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 1008908577555300376) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 122607894986800) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621122649) (lf 1098959680723877908) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14429905047) (lf 117660831105048) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261814) (lf 8265006131814288850990) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 1098986069003329604) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 882796791798988838) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 963875884313002048) (lf 221207) (lf 221207)) (node (lf 581699) (lf 8043744299713359953998) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 6936606350433440595976) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 1044942872669356080) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 3195211) (lf 1062952873400860732) (lf 5033271307)) (node (lf 15772016811) (lf 8855274904083629555728) (lf 15772016811) (lf 15772016811)) (node (lf 43435743043599) (lf 1099000914021089292) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541484) (lf 747674509326467084) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 499733) (lf 15033171992) (lf 499733) (lf 499733)) (node (lf 1549304248956297240) (lf 127550328922160) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141303956283625) (lf 7969840197942238478356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107144219) (lf 10940022812) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 9150666020136072118318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942040) (lf 111057050402890) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1007735) (lf 909820588183650346) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 14362894422) (lf 1237135) (lf 1237135)) (node (lf 56630687883271) (lf 138552827412566) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960491) (lf 6936723444023752441864) (lf 7449960491) (lf 7449960491)) (node (lf 3522833) (lf 120952453726256) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 9002839868166017318962) (lf 1138823)) (node (lf 12953329809) (lf 1080983768276009050) (lf 12953329809) (lf 12953329809)) (node (lf 15637979273) (lf 9298240000213807661152) (lf 15637979273) (lf 15637979273)) (node (lf 16980484331) (lf 1098953083654111240) (lf 16980484331) (lf 16980484331))) (node (node (lf 147335631970314) (lf 3424599) (lf 147335631970314) (lf 147335631970314)) (node (lf 91277957943850287122169870) (lf 8265105194513416765456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756624) (lf 1044940126843371540) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389566579) (lf 9002857861673805905932) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161191059) (lf 107212047581200) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8855274910680699322396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 1098983324385181746) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255266907) (lf 9003056024455457079316) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569869) (lf 963870386754863158) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559197) (lf 138550948364346) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 134148203995216) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 945853783786012720) (lf 1958079) (lf 1958079)))) (node (node (node (lf 882786900221427845) (lf 3522871) (lf 9003056040948131495986) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 837748699420622864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 1004418174752014344) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 9002839845076273135624) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 3473761) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 864786790262095896) (lf 62126769446959) (lf 62126769446959)) (node (lf 1089990970752647314) (lf 1004421475300212774) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 9002776801278559600660) (lf 16712130803) (lf 16712130803))) (node (node (lf 10470203524) (lf 1134996725959720976) (lf 10470203524) (lf 10470203524)) (node (lf 466969) (lf 8265123215508996046876) (lf 466969) (lf 466969)) (node (lf 15101305051) (lf 103360469008444) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 7969795171841569341478) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 981886984287633466) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 8265123235300205346880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1062972122370768988) (lf 6912794663) (lf 6912794663)) (node (lf 17249050849) (lf 1098979471933243440) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 8560262128882793775160) (lf 7305658333200028598407)) (node (lf 860217) (lf 6715398548333900709904) (lf 860217) (lf 860217)) (node (lf 15906611341) (lf 891789698409218060) (lf 15906611341) (lf 15906611341)) (node (lf 70926084186193) (lf 1062924286098538504) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 1008911876090232856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191327264458147414166) (lf 108858027065392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 7305712375291212873748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945329673) (lf 131952334995480) (lf 48929945329673) (lf 48929945329673)) (node (lf 94902964506261946789871642) (lf 8265069182209072152622) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827031) (lf 108858027147334) (lf 1827031) (lf 1827031)) (node (lf 141304224653501) (lf 990883183661285414) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778263) (lf 1080969471201927232) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 8265123242996786741326) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 666607514862911496) (lf 16175145191) (lf 16175145191)) (node (lf 3293443) (lf 972886377069330480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033385995) (lf 3342667) (lf 8707908141265799938108) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 8265006115321614434320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644899552838074382) (lf 81370236190740) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679251) (lf 828739301008605196) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 3539321) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966112276) (lf 981902372551442456) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16711950553) (lf 134148203995184) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 7969876226739257507860) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 1008895937198424092) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 8265006136212335362102) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564909216) (lf 1004423676739420234) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 974943) (lf 990885382684278826) (lf 974943) (lf 974943))) (node (node (lf 1826959) (lf 15033172035) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 138553095848026) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 8117315064743311228936) (lf 15906726091) (lf 15906726091)) (node (lf 3375385) (lf 1062964968028782640) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 9002857882564526833714) (lf 1204363)) (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 127556637982856) (lf 666607518017028104) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980517101) (lf 8560090965708674318344) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3391835) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971431) (lf 9298140877041540218896) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668972421186) (lf 1062972117538930708) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028069) (lf 1098955282677628940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 14161240211) (lf 14161240211)) (node (lf 466999) (lf 8855301932278463594524) (lf 466999) (lf 466999)) (node (lf 8191345281055680184474) (lf 1004411580903374904) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 801731996492890150) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 1008913531129298998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 8265069192104676802624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906709733) (lf 1044950569250971730) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 1062947375842476080) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 9002857885863061717048) (lf 4764917767)) (node (lf 319497) (lf 963849490866044944) (lf 319497) (lf 319497)) (node (lf 15772246155) (lf 1044940126038065160) (lf 15772246155) (lf 15772246155)) (node (lf 16175194319) (lf 7748479262460251439112) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 7583703057) (lf 1080959575597105176) (lf 7583703057) (lf 7583703057)) (node (lf 65426915254355) (lf 1099000915765919782) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880279) (lf 882786895388868628) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 100066497314840) (lf 3691192343) (lf 3691192343)) (node (lf 8120705081) (lf 9298239962830412316700) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 1099000917242314812) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 7969822193439333613606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 1080971125435793466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197728441) (lf 9150666030031676768320) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 1062977070374420584) (lf 15638257863) (lf 15638257863)) (node (lf 17249018049) (lf 103359462211632) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1677860873) (lf 3342661) (lf 8707908139066776682552) (lf 1677860873)) (node (lf 7046897673) (lf 8264925050528321617936) (lf 7046897673) (lf 7046897673)) (node (lf 129757137682572) (lf 122604942393356) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991999184944) (lf 9003056017858387312648) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26939175854089) (lf 3457393) (lf 26939175854089) (lf 26939175854089)) (node (lf 499763) (lf 13825064984) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 12818448432) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 9002812830075578630164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 138551552344088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 131953073193006) (lf 103916399648939) (lf 103916399648939)) (node (lf 70925010313305) (lf 1004421477447696454) (lf 70925010313305) (lf 70925010313305)) (node (lf 139104127525053) (lf 8560262118987189125158) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319063) (lf 981897981551394894) (lf 1319063) (lf 1319063)) (node (lf 21743837250) (lf 9150593980134220103758) (lf 21743837250) (lf 21743837250)) (node (lf 16712016101) (lf 666607517010395144) (lf 16712016101) (lf 16712016101)) (node (lf 3293449) (lf 111056043720752) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10403029131) (lf 3539279) (lf 1044953867785797712) (lf 10403029131)) (node (lf 15906349197) (lf 113259361976336) (lf 15906349197) (lf 15906349197)) (node (lf 1071978770998051014) (lf 860288693830090772) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111830139851395719213236274) (lf 972854491231944716) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 87970662170764) (lf 3391869) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 1135026961187029016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978131) (lf 1004406082942500914) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956054201) (lf 7969903248337021779988) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698127515) (lf 1116999920441557020) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 131953610063926) (lf 8389107771) (lf 8389107771)) (node (lf 1594336947366314050) (lf 1098989367538212938) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 2105595) (lf 828755795293700138) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 16107724912) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 136355548954736) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 765686706665242632) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 1062968266563715120) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155659) (lf 3522845) (lf 1062977062656868400) (lf 155659)) (node (lf 6509830169) (lf 981902379597906006) (lf 6509830169) (lf 6509830169)) (node (lf 15637995717) (lf 8855446079352376918102) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930667) (lf 846751500763267080) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 3342673) (lf 9003056061838852423768) (lf 11476885643)) (node (lf 129754989936780) (lf 9298086833846011674640) (lf 129754989936780) (lf 129754989936780)) (node (lf 62128917192783) (lf 1004411578487455764) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 6936777489418304241676) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 3359103) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 1135039055815114776) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 97862910869554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9187586568371679461560) (lf 1062930883168305172) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698373275) (lf 1008913530592428078) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 105565599039546) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 122610042732624) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 8560280135584721895466) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 990889780731052082) (lf 7158066364012550996100)) (node (lf 3154436103) (lf 1135039058432458864) (lf 3154436103) (lf 3154436103)) (node (lf 50033081278475) (lf 1004403881100640264) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941733) (lf 7453313342881852227592) (lf 1941733) (lf 1941733))) (node (node (lf 9731940485) (lf 3277149) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260750) (lf 9298239956233342550032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 860285396503117862) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754148) (lf 747678907372978196) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946361877) (lf 963877532305375248) (lf 1946361877) (lf 1946361877)) (node (lf 66524816023607) (lf 117658213859356) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 1004423675531460664) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 909818389160394790) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 1135014320695902262) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 123158187999296) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 1004423677678944344) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 909828284765110320) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 7969903268128231079992) (lf 11208302727)) (node (lf 3825524745) (lf 7084252365015470014480) (lf 3825524745) (lf 3825524745)) (node (lf 13624713357) (lf 1099000913752653832) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 9002857859474782650376) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3506535) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 1008906378532012056) (lf 102816619585683) (lf 102816619585683)) (node (lf 103366625961301253300994070) (lf 1044957720505810986) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2039929) (lf 990873288056373268) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1335320) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 8855274920576303972398) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1044942872669577284) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 8117414160427787976742) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 927847087293972544) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 131955220676686) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 630578717843881992) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 1098981670956531760) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138699) (lf 3293511) (lf 972880879511273532) (lf 1138699)) (node (lf 1342130966965346314) (lf 9150404794865009737744) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 61028331806795) (lf 1004423672578670604) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011731837160) (lf 7969660049559096819724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44533509398537) (lf 3277173) (lf 44533509398537) (lf 44533509398537)) (node (lf 499769) (lf 1135020364117164056) (lf 499769) (lf 499769)) (node (lf 1549304248956297302) (lf 120952655151152) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775456473) (lf 8560117993903508357140) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1946378259) (lf 864780749122306076) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109995) (lf 9150548926545760272430) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 1062958370959122502) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872510601273245884) (lf 801734195516145706) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269903) (lf 1135020366734786638) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 747672308155727880) (lf 8255283307) (lf 8255283307)) (node (lf 3375377) (lf 1098989367538040880) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 7231952437086679138354) (lf 1204357)) (node (lf 10805813393) (lf 1135024764781297750) (lf 10805813393) (lf 10805813393)) (node (lf 15637995657) (lf 9150593986731289870426) (lf 15637995657) (lf 15637995657)) (node (lf 200119438671981) (lf 990866690986606600) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 1155085) (lf 3293523) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 131951059927056) (lf 61026184060971) (lf 61026184060971)) (node (lf 1513271053890756686) (lf 1004418175557320724) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16309182643) (lf 7969822179145682452492) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 1004423675128807474) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 9002983966861419020308) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537050976269) (lf 927848737836482614) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 123157785346106) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 127558314950736) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 891810587452260400) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 9002983983354093436978) (lf 10000375941)) (node (lf 819750800901554310) (lf 702640708586242064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 74773166686216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 8117396129536604045320) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246853) (lf 3375457) (lf 10537246853) (lf 10537246853)) (node (lf 3288719377) (lf 1008892084880637976) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970954113218) (lf 1004410480183771174) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 6567806583544469602324) (lf 8121147479) (lf 8121147479))) (node (node (lf 10470203538) (lf 1080953530431176720) (lf 10470203538) (lf 10470203538)) (node (lf 532537) (lf 136349911810076) (lf 532537) (lf 532537)) (node (lf 1567320846489067610) (lf 882808887433527356) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732084845) (lf 1044926379994775590) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506840682645) (lf 12483584058) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 8043744292016778559552) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1099000919121363032) (lf 7047274567) (lf 7047274567)) (node (lf 8657838145) (lf 990893079265738800) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 1044936275599687736) (lf 11208417415)) (node (lf 401417) (lf 8264843985735028801552) (lf 401417) (lf 401417)) (node (lf 15906611397) (lf 1004400582834143244) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946281) (lf 972852292208951304) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3244397) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 927847081589604376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441649815) (lf 122608163455024) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077785) (lf 6789203541226405904404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945346069) (lf 119857706909720) (lf 48929945346069) (lf 48929945346069)) (node (lf 16644571321) (lf 9150449847353957941294) (lf 16644571321) (lf 16644571321)) (node (lf 778319) (lf 1099000917779185732) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 8560172046994641551398) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 1008911880586788928) (lf 221199) (lf 221199)) (node (lf 614467) (lf 8265105228598277226574) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 7969624018563054534664) (lf 8121098345) (lf 8121098345)) (node (lf 3252619) (lf 1062957271447273520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2885804043) (lf 3244363) (lf 1098981670956695612) (lf 2885804043)) (node (lf 12550758539) (lf 7600923328666862616592) (lf 12550758539) (lf 12550758539)) (node (lf 100948774286038799349235726) (lf 860278798225293332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663541480) (lf 8560036924712169029644) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 958525) (lf 16107044888) (lf 958525) (lf 958525)) (node (lf 15101272279) (lf 127558314950704) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283609) (lf 8560136008302017871892) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959644179) (lf 13087506460) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 9298239972726016966702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714764448) (lf 122609103142986) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1007727) (lf 93463857463338) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 14631067738) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 123159932829786) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 7231871349203642138632) (lf 7181262891) (lf 7181262891)) (node (lf 3490067) (lf 127550328799280) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 846774591849726002) (lf 1204359)) (node (lf 15100813457) (lf 1135026963804553306) (lf 15100813457) (lf 15100813457)) (node (lf 15638143113) (lf 122609103093823) (lf 15638143113) (lf 15638143113)) (node (lf 16980484331) (lf 6789203534629336137736) (lf 16980484331) (lf 16980484331))) (node (node (lf 147336437276682) (lf 3178841) (lf 147336437276682) (lf 147336437276682)) (node (lf 91277957943850287122137102) (lf 8855401004873196158992) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 1044916484390510612) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 972854491232206860) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1099000916571226162) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 765703199339659302) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 963877534855512118) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 9150566947541339553850) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 134155384815696) (lf 1990851) (lf 1990851)) (node (lf 1827007) (lf 972875381952888880) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1105927) (lf 3359035) (lf 846777890384609336) (lf 1105927)) (node (lf 8486322024707295297670) (lf 864770297587499024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 1004421473286946824) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 7231970428395444469768) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688721) (lf 11677319192) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 1004423674323501094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 801722100888240148) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 89620666875928) (lf 1237015) (lf 1237015)) (node (lf 991289) (lf 8855419025868775440412) (lf 991289) (lf 991289)) (node (lf 139103322218715) (lf 1004418178241675324) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 8560090982201348735014) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 1008908582051905594) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288176160) (lf 8855446067257749012544) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 108203214782563847118569510) (lf 1098999263142862940) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 17249050817) (lf 882808885621522480) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1122313) (lf 3227973) (lf 8707836081472738623544) (lf 1122313)) (node (lf 860169) (lf 7600842263873569800208) (lf 860169) (lf 860169)) (node (lf 129757137682628) (lf 1004411577950584844) (lf 129757137682628) (lf 129757137682628)) (node (lf 70926084186161) (lf 1098953083654373384) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1080969471201902616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 122608834625584) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943288) (lf 801722102901522452) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48932092846101) (lf 131954482479128) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665770) (lf 117659421818926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827023) (lf 122608834707526) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 1044926379995037734) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778255) (lf 1135012670153392192) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 8855419053356566134862) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 6567707497755597504520) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 1044943972181000240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033517067) (lf 3359055) (lf 9002983993249698086980) (lf 5033517067)) (node (lf 12684976269) (lf 8855301925681393827856) (lf 12684976269) (lf 12684976269)) (node (lf 131405532717255) (lf 122605479002132) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 846753699786522636) (lf 7986896979) (lf 7986896979))) (node (node (lf 720655664502898824) (lf 3187075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 1008923970718318616) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 134155384815664) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641107641) (lf 8560172037099036901396) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361555) (lf 1008892084880957468) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 9150449851752004452406) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 1044946171204460618) (lf 876647) (lf 876647)) (node (lf 909407) (lf 1044928579018031146) (lf 909407) (lf 909407))) (node (node (lf 8191210140627507527822) (lf 15033983072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 131956428636256) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 8560036922513145774088) (lf 15906726059) (lf 15906726059)) (node (lf 3408153) (lf 1098993765584617520) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 7969876243231931924530) (lf 1335435)) (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 127557845958792) (lf 1004384089891045384) (lf 127557845958792) (lf 127557845958792)) (node (lf 16980517101) (lf 9002812823478508863496) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3490139) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971407) (lf 8855446040869469945872) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470404365078690807826) (lf 1098983322371915796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1135043461982863588) (lf 8560280119092047478796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 9298023790048298139676) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675162) (lf 122607895183416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 828753594659766310) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 1080963977066709046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 8855365002464456196160) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1044957723190165586) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 1098976173398310960) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 882806687403638840) (lf 4765048839)) (node (lf 860199) (lf 1008885487810838544) (lf 860199) (lf 860199)) (node (lf 129207314800843) (lf 1044909887320743944) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 7969840191345168711688) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3195235) (lf 5301723143) (lf 5301723143)) (node (lf 62126769446929) (lf 1116988373152940056) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426915254343) (lf 846770194809847850) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 891794094777827348) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 107214597963800) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 7084369475098456277038) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 909834883244310596) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 8560118003799113007142) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939732) (lf 1116994973108994106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197695649) (lf 9298239982621621616704) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257831) (lf 1099005860212703327) (lf 15638257831) (lf 15638257831)) (node (lf 17248952545) (lf 972880879511109680) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1188963496839159814) (lf 3162439) (lf 7969876248729490063420) (lf 1188963496839159814)) (node (lf 10920940896786848202760) (lf 9150368766067990708240) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1062970471896088716) (lf 945832893937762316) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 111225898279995991998988336) (lf 9003074032256896827400) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852236851) (lf 963883575726948376) (lf 7852236851) (lf 7852236851)) (node (lf 66526963769431) (lf 6375997488) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 6936804515414115024916) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252196339615170568) (lf 819744752848519196) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648923) (lf 136351119769646) (lf 103916399648923) (lf 103916399648923)) (node (lf 70925010313297) (lf 990900776048754758) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131228) (lf 9002983976757023670310) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 1008919577168183374) (lf 1319055) (lf 1319055)) (node (lf 21743837250) (lf 9298167932724164952142) (lf 21743837250) (lf 21743837250)) (node (lf 16712081641) (lf 7969660047360073564168) (lf 16712081641) (lf 16712081641)) (node (lf 3326217) (lf 972888576092618800) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476770955) (lf 3178833) (lf 1062968266563715152) (lf 11476770955)) (node (lf 12617859212) (lf 7896134284241535614992) (lf 12617859212) (lf 12617859212)) (node (lf 999912930287337614) (lf 1004403881905946644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 990868890009862156) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 3416479) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407757334) (lf 1080987063388209176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278171) (lf 882803389875388466) (lf 51133398278171) (lf 51133398278171)) (node (lf 136904835801273) (lf 9002920916466635718676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627475) (lf 1134996726765027356) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 8265105215404137693238) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1099000918181838922) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 7969822195638356869162) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 16644333688) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 138554572243056) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 6789167505832317108232) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 1098997064119550000) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1161964988953346054) (lf 3359007) (lf 1099005860212703280) (lf 1161964988953346054)) (node (lf 4362346513) (lf 1008923977362178134) (lf 4362346513) (lf 4362346513)) (node (lf 13356277897) (lf 9298167937122211463254) (lf 13356277897) (lf 13356277897)) (node (lf 1639378441600868458) (lf 882780298319101960) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13624369291) (lf 3162451) (lf 13624369291) (lf 13624369291)) (node (lf 15839232140) (lf 117657408552976) (lf 15839232140) (lf 15839232140)) (node (lf 53331750412305) (lf 1004413777510744084) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 7305739392490930634764) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 122607492530226) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302006923448) (lf 1098959680724140052) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 8855301948771138011194) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 120952655151184) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 828760191729549360) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 1044932977064804402) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1135039060579942512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328519692063694914) (lf 1004406080123928584) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2072813) (lf 828737103596027912) (lf 2072813) (lf 2072813))) (node (node (lf 10537279629) (lf 3293533) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664227982) (lf 864776894657298456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 860288695038050342) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555110105316) (lf 7969741118750436147220) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1243008891927830546) (lf 981891930814890000) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 3825655833) (lf 119857237147676) (lf 3825655833) (lf 3825655833)) (node (lf 53332555816989) (lf 1044957721445335096) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 91264834207782) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 864793393975787578) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 131954281152576) (lf 1564859) (lf 1564859)) (node (lf 1099008067021611204) (lf 1044957723592818776) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034753) (lf 101160438923312) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 8560199078488010473528) (lf 13355786375)) (node (lf 7046897703) (lf 7600761199080276983824) (lf 7046897703) (lf 7046897703)) (node (lf 15906611403) (lf 666609717040283660) (lf 15906611403) (lf 15906611403)) (node (lf 16040714415) (lf 882780299124572168) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3211625) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 1116992771199516696) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 122607492284464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 1044916484390125588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 1597464) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 7600923345159537033262) (lf 136352328261814) (lf 136352328261814)) (node (lf 794719) (lf 1044957722250641476) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 8560136018197622521894) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 12886237248) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 136353267253326) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 6567671468958578475016) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 107757508788272) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1812045835) (lf 3342663) (lf 990895278289190972) (lf 1812045835)) (node (lf 12550791339) (lf 7084387473004291375120) (lf 12550791339) (lf 12550791339)) (node (lf 61028331806791) (lf 1044957718492545036) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731837160) (lf 8559955859918876213260) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 466965) (lf 14362001432) (lf 466965) (lf 466965)) (node (lf 1549291054346977304) (lf 122610311200816) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 136905775456441) (lf 9002839851673342902292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378251) (lf 864776894858919964) (lf 1946378251) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 8855446057362144362542) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471083827036192) (lf 1098987168514957382) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056887) (lf 828755793683021866) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 1135020368882270286) (lf 1564827) (lf 1564827)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 6567788562548890320904) (lf 7315742795) (lf 7315742795)) (node (lf 3457297) (lf 115454224498736) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 828760193340211250) (lf 1335429)) (node (lf 12953329821) (lf 1135024766928781398) (lf 12953329821) (lf 12953329821)) (node (lf 15638143173) (lf 9298239996915272777818) (lf 15638143173) (lf 15638143173)) (node (lf 139104396091627) (lf 1044909887320358920) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559947) (lf 3342675) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841409253391) (lf 136349106503696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256791076880) (lf 1004421474092253204) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9224480056519836713138) (lf 8560117989505461846028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 7084387479601361141788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 1044940128856637490) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 8560280123490093989908) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 12215148598) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 131953878499386) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 129749620613200) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 909824986230177840) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 8560280139982768406578) (lf 13221601413)) (node (lf 1035927981531652258) (lf 783705503086870544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 122604673957896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 8560117987306438590472) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155205) (lf 3408225) (lf 1155205) (lf 1155205)) (node (lf 7583703087) (lf 1080949679992307736) (lf 7583703087) (lf 7583703087)) (node (lf 981902380672499858) (lf 1004413778718703654) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 765693305882492948) (lf 8121147447) (lf 8121147447))) (node (node (lf 10000416900) (lf 1080971122617221136) (lf 10000416900) (lf 10000416900)) (node (lf 4362543129) (lf 138548935098396) (lf 4362543129) (lf 4362543129)) (node (lf 1567305453124927516) (lf 1004410481660166204) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889492573) (lf 1062940778772693030) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 13087752250) (lf 121506840682637) (lf 121506840682637)) (node (lf 96716463925156082222497824) (lf 8265105220901695832128) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274535) (lf 1044956066809110620) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 1044936275599491120) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 1062950674377605176) (lf 13355901063)) (node (lf 860209) (lf 8855139796094808195088) (lf 860209) (lf 860209)) (node (lf 14832672909) (lf 1004406080392364044) (lf 14832672909) (lf 14832672909)) (node (lf 62129722695761) (lf 990866690986868744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3260781) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 12885426200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 107758515421232) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 6936777493816350752788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48930482233365) (lf 123156241842200) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 9298023799943902789678) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 909835982755938374) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 8560199068592405823526) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778267) (lf 1008911876090257472) (lf 778267) (lf 778267)) (node (lf 680003) (lf 8855401038958056620110) (lf 680003) (lf 680003)) (node (lf 1621361844068098150) (lf 9002641686692668473352) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3260675) (lf 1098986069003108400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033287691) (lf 3260747) (lf 8707836083671761879100) (lf 5033287691)) (node (lf 15772115115) (lf 105562780467216) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465358) (lf 1004393986301149204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663525096) (lf 765688905688498188) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7852236821) (lf 16643981336) (lf 7852236821) (lf 7852236821)) (node (lf 136904298930391) (lf 129749620613168) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283577) (lf 9002857866071852417044) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644171) (lf 963877533110681628) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 7600923349557583544374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005191840) (lf 1004418179181199434) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007711) (lf 945849385739485226) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 14631329882) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 131956025983066) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 747672310303211528) (lf 16040960235) (lf 16040960235)) (node (lf 3227925) (lf 129749620490288) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 7969840214434912895026) (lf 1335431)) (node (lf 15101075617) (lf 1135026965952036954) (lf 15101075617) (lf 15101075617)) (node (lf 127557845958852) (lf 127558314950719) (lf 127557845958852) (lf 127557845958852)) (node (lf 1941739) (lf 6936777487219280986120) (lf 1941739) (lf 1941739))) (node (node (lf 147336437301261) (lf 3211609) (lf 147336437301261) (lf 147336437301261)) (node (lf 91277957943849737030778894) (lf 9150548910053085855760) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 63228026216531) (lf 1044957719029415956) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407239156768882) (lf 990868890010124300) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 105563585773596) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 1004406083345154104) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 765703201487142950) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 981884785264377910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 9298239979323086733370) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 1004421478253002834) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 990889780730806320) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 7969840217733447778360) (lf 4764803079)) (node (lf 401447) (lf 927820693310210064) (lf 401447) (lf 401447)) (node (lf 15772377291) (lf 990866691188293640) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 7453331357280361742344) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 4362477585) (lf 963865983540641816) (lf 4362477585) (lf 4362477585)) (node (lf 1761367) (lf 1044957720237375526) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 828743699055116308) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910035) (lf 107212852920344) (lf 1677910035) (lf 1677910035)) (node (lf 8120639513) (lf 8855446047466539712540) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 1004421476776607804) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 6936804525309719674918) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 1008913531397734458) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268019740704) (lf 9150593972437638709312) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040927463) (lf 1099000919389798492) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 891816085010481200) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 9002983986652628320312) (lf 13745036271623)) (node (lf 3825606665) (lf 95667175669776) (lf 3825606665) (lf 3825606665)) (node (lf 120959836651660) (lf 1004413776973873164) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129722499121) (lf 8560280116893024223240) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175854093) (lf 3375473) (lf 26939175854093) (lf 26939175854093)) (node (lf 466995) (lf 1116998268757737496) (lf 466995) (lf 466995)) (node (lf 9076798002144061472918) (lf 111057050353712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 7969795161945964691476) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48932092846089) (lf 136352529055768) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665754) (lf 119858445107246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 945864779774967878) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 1098969576328790054) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614215221262) (lf 13825761358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 9298140911126400680014) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 6789068426640514777096) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 1062958370958917680) (lf 3326211) (lf 3326211)))) (node (node (node (lf 80396297311661228071944203) (lf 3457359) (lf 8560280149878373056580) (lf 80396297311661228071944203)) (node (lf 15906349227) (lf 9150449830861283524624) (lf 15906349227) (lf 15906349227)) (node (lf 113813078204559) (lf 860285395295158292) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 882782497342357516) (lf 8255332435) (lf 8255332435))) (node (node (lf 720655664502898824) (lf 3219847) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 1080981565829988376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 860288695843356722) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 9002893894868871446548) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 1008913529384468508) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 9150512902146787754038) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1044957722653294666) (lf 942183) (lf 942183)) (node (lf 909375) (lf 1062942977795948586) (lf 909375) (lf 909375))) (node (node (lf 1318945) (lf 16107462768) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 136354475212896) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 8707610875103090622472) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 990910671452045360) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3440943) (lf 9002893911361545863218) (lf 1597579)) (node (lf 1466531) (lf 1135030262339436640) (lf 1466531) (lf 1466531)) (node (lf 127557845942408) (lf 1004393985495842824) (lf 127557845942408) (lf 127557845942408)) (node (lf 1974509) (lf 6936804508817045258248) (lf 1974509) (lf 1974509))) (node (node (lf 10537246859) (lf 3539291) (lf 10537246859) (lf 10537246859)) (node (lf 131403384938639) (lf 9150593946049359642640) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512451469747699730) (lf 1098959680724262932) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1135043461982863588) (lf 747678905225494548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 113260167282716) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 1004418177973239864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 846767993437683750) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 1080971125167358006) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 9150512907644345892928) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1062964968028889170) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 846777889042399280) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 79187223900077411688054791) (lf 3522875) (lf 7969876246530466807864) (lf 79187223900077411688054791)) (node (lf 3825606695) (lf 1080943082922508304) (lf 3825606695) (lf 3825606695)) (node (lf 8634058124478159274122) (lf 1044957718224109576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 8117414143935113560072) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3309923) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 864791188308672536) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 882798991828877354) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 909808493555744788) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659591) (lf 107214866432024) (lf 5838659591) (lf 5838659591)) (node (lf 8120639513) (lf 100067235512366) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 107758515519556) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 9002839861568947552294) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 1116999922454822970) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 117661569302606) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 1099005867393450088) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 990895278289027120) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9731907719) (lf 3211591) (lf 909830484191166524) (lf 9731907719)) (node (lf 1400875) (lf 9297942718657935556624) (lf 1400875) (lf 1400875)) (node (lf 129757137633420) (lf 1004418175020449804) (lf 129757137633420) (lf 129757137633420)) (node (lf 111225898279995991730552880) (lf 6124985642184786214924) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361882121) (lf 3506545) (lf 44531361882121) (lf 44531361882121)) (node (lf 417813) (lf 1008919572671741976) (lf 417813) (lf 417813)) (node (lf 53332287348761) (lf 14965932080) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554793) (lf 828743700665794580) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210760) (lf 878301993364799516) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 138550143057966) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555735073) (lf 1004423676470984774) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131196) (lf 8560280133385698639910) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564833) (lf 1008919579315667022) (lf 1564833) (lf 1564833)) (node (lf 21743837250) (lf 9150666037728258162766) (lf 21743837250) (lf 21743837250)) (node (lf 1117024664621465828) (lf 8559955857719852957704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440907) (lf 990902974870536240) (lf 3440907) (lf 3440907)))) (node (node (node (lf 13624254603) (lf 3211601) (lf 1098999263142838352) (lf 13624254603)) (node (lf 15839232170) (lf 8043708236831480463376) (lf 15839232170) (lf 15839232170)) (node (lf 1071978770998050958) (lf 1004406080929234964) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 1044912086343614476) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662154376) (lf 3441021) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107957927) (lf 1117015860944044056) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 1004410480989077554) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360920) (lf 972858889278717972) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 8265123229802647207990) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 115455096930384) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 8560118005998136262698) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 16644595832) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 765686708812726280) (lf 15772246187) (lf 15772246187)) (node (lf 3440925) (lf 1044956066809086000) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415286fc3a921bd431610d90c4a39f167434f51cd8c7a19b28e5c0a9228d03f607e8049046147260ad91c791621fde47787f6854b08b411985c10549471615080cd018a018a8e1c59d0bbe47062c4869e902b23bc40a482d91de20b28dfc63d0ccd46f60bc81b8a377083c1e251b9809246cc11851b78f2e0a7c0fa51b580a2171c20051b3819a032401251b18b16006411851af8a8e1eb42b151ad9d8a3efc0c68e7ca12b060484a51aba34e1992258c3d70961432e1d580c5219546a60ff88b9032e201642788048acf151c2b351a78c7218dc2cc51a5916223b647788eca34716f42ef51a1808a467e0148062a33b1df43c2875c89631a34258409f82ee027c0dc519b8f6218743af51998aa61afc1fd84d6a32f154c84e91850d7e135a258c11d09614656577805b151d24c64ab805b1261464e1ea85ff0b310dae1d3836aa3230114031481b9082206a8c7c11309654636008801900c5462e8c09184a313005403151878aa6153c27a5185808a08ca8c1c5510aa612b28c0c5c50b821e5a8bfc26706d12e465968b9106ea2ea28bec3d7022612c28bdc71d06d543e63d890f8a2f30f5c25847db91561f6a8bbcfd91fca118c7f850b7843616f4117481da16e20728bac0b505290db61d3836ca2e70e9c38e836ca2e305e40df516f8f361a5439d516d841a029c07d42a787560a9a8b5c3a5041e0efa8b4c2a322cf1914320859889d312e4274516580d209922b9c7bd0ae50f1e3e083c6a27717a4034913b04ca42cc3f05163a2c6380c06f8e72a2c7038c0728dc8a2c33adc70181531f55457e3c2877b0e0d45763ce873aa2b70e9c33f868306dd1f561e685ed0faa456603a826487bf17a41e4806907bd21664558858a2af16843ab869ea2ab1d6435047f190821fc28a9c5870b121ca28a8c57f0b021ca284ec5c72139453e3e08570a29b1ed43b0514b8f82085c1e251498c620e8c15a80b50525236647d88fd11b1451e06280faa28b0e5c8a1c7b5078945063d083b2a27f151c3d4848b0ac944f610983c4a27701a44665139a2321ebc3cb513787a615542a98400a2671f0489951358dce1be43cb40ff80ea098a07cc0ff03ba03e2899c54f042e15ca898c23b1e4112d608e84b485f70e8417d50ff873a43fa897c3d300960344200512d85fe4272895c4df15e144a601290a305920c42893c4a7178144962a990a5004a05d40fa5123920e2072890c153223f08ec74f511d915e446e47e87fca2331c6438b8598a22f084c06280fca22b3c9c11d8e08a22717dc3244231843608c284ec21b213944461d287bb06820f1a887c3a5078d44362ce86f30bbd442e10980fea21318c4157865ea20f18c4111829488ff1554068847ea20b212c45ac8b71169440e1d0832121fd44063dd87170d320e543af50ff84160eda87ec3a1044618c414a81d105f943ee38a817306ad43e631b8796a1ef15441d387270f2d4156346811d05a1070e33e85990d6a1a8a0e0c1c103b2070a81bc5b3007a0fca746c63d0cd51f1e40b90530b3e40fc2ce859b20aa1f1c746905705e20bb41708ee1206e404487ac1110e1300b40d981288e0b1c243be8704a1e71ec43ae50f19122241c3f950ef8e62182a466c0df01251f363e688cd0c1143b642e8850a1d7193c874c5e70c11439e2f4860887bb0f7430590e590aa438e47488cc902f093c7d547c78c06415c2c2858107920f642d390e305e2404477082ed02220b4c81b834f06b63df403485e907bf099440b87c710a20f7a871c59d21c30b8482b50df8d86052c188486990d223d442850dd8d161c9c16950db8d86052c26a50d983fe075c2b18807120e22b2404c50503ae226c47e8808a1af21a447a87e0a1ab1b7c3758796a1a7063c04b50d1827a1ab40af86db219f1fe445b88f0a19b18ec33550cb8c7a0a9a099c71b0a3904b6099800d025943262a78572a18f1b9437b8796a18b16f4182804d046519be85f81288cd319a43bf866ea187179c30550c18b32192433f8796a17f043c08681f488ff191c23f50bd87560a923b2c5550c8e120a3b1c7630ef61d9284cc21f213142ee2aa847e90cb22ac43250b98ef2197c48290b7920e235a85ac8f510d121763e3885ca16723d440b50b190be21aa857c5e9215d222e2f482628fa31f4444548c78b5a0fc23e5c7cb118d217e3e5885ea15f232430547d588561f5440c50ad8c1621c643488f511910a861d582a08fab1f54438481391ea204a303c79f0f52181a855c113026142a634b84e70db503be07790a791661f9e46e87e6a14b05140a48024a147051c0a18024878b0e941e250a1816a0ac4076509f8cd6166c336509d80a208ca84dc551086211fa5bac389041e0f12353c835120e23e21dac39d07691a8635385810d412afe84d8b75066e0c7c55f4b75a1362dd418e8ad6a1370cc418c832f158d416e32c865720b54266088868305a1425e0ed81e3037d42360ee81e5037d404e80990972119422e84582e505ae4052742ce8505c23a4a84bc2e905ae406a84ac7830ef609b41b6501385ca404a847c2e5211d424e3c1877b02f20daa848c2e11f114236846901385da0b6c809508f85da3eca846d00b05c240ea839d0730cae193c7e050739f8619648395031a11a3e6c32c9030a11b195c3278f98a117403c16d9034a11300b409843db87920f6a843c20b0765) (ReplayFast.packedGroup 6 0x1c6c29a8760a4df02d43189168a4db19f4351526b82d20dd40cc526987061e841da52678a561e7c2b2526584ce1dec3bf836d03ca48c2931c8b3118a1f9c4569123057602d43189261a212238c12480eca4bf099c92ed2310f0e0db21acc71106b1496e3de8570a4b31ef48db52578f4249561da873d24a7230c422453f8f6614fa928c53d0422236a927c567238e057a926c42108dd492e3d9853b23dd486e29d87b32435492689187e4a48f0ecc8f5815ea48b428c18952438e4e1482920c6190b31028e051809b004948fe358923d8282131a91dc61f0cd148e624582bd23ed47ce31791f2a46f0ed490180eaa46b1c840be82cb06dd48be31882b3245d48ce062923184ce42f2917d20911c21972481c43f08b120164028902a45b05cc38a8358a45709cc1405229818a45b2913c0450461475e8eb8564a44b16f41185223827a057a29fc2110a7e15c2910c53b0ae1487e301845ea43b05ac294870f0a0947f60ff91fca437085c2b85219815208349025217886211fa8dbc211236d48562189213830a1c9c28f521187ea11f2907c3f509021e2c26b520d815603ea905c1ff0ac948260fe92078f560ed2902c0c701f5480e3f4884aa403031485e51ff8f5a0ed28fed13f23f744740cc51f9818a47928fbc7ad076a47d68828564a3e702dc23751f1918a197a470c84d11c147be10a85708feb446c3fa51ed86720adc1d751eb8ff2212a8f4c8b511bd479e062826723cb18f485e51e38c8e42f28f0c6350529477e2de9184a3bb03b48a7865ea3b71f4442b51d98e1e140a8ebc73d23ab230c45751cba14e03b21e3c3a5078d46e605481baa36f14f42b85197902222b28c5c041008607d28bfc59b0bbd03be24580ef227d45d60eb88bca2d303ac32e914f8fd623828a0c63b090144c60098062a253166c8d151078c761992881c3f509ad43f605b80eca1f31e7c2958562a1b3187c74650d18c7a0a8a850c11d0d1a0b4a843c009002a04c2487c3ab236d24361d491289217151c86c43dd87920f72152c21b054924261d59168920f086c8c54905855e43f247ec4e121a123ee10d91b891ef086c8cb48f5849a44c2477c2af220d23a610791ca91cb1c6487c47d580ea1f52471c3a322e923761d5917e91b7153c8a748d5873a450207fc5ed01fd231e3df866a916f0f2c46348ab8f5a440a1dbc39d076d0a4e1d18292885f0f34217489d840e42822b2c5470ac90fb61e583ec87e70f2c1f942fd87420bf214ac3a305290a461d1829088570f3421542f987420be217bc3a105ed0d561cf8354852f0e8c14b484f873a421a1d9c39d07650ec61ce83b0875f0e741d7449f879e127a1f7c3cb07dd0fc61e583f089370f3c24d44a3879e128a24ec3cf093914162a4850488df153423747df909e1f7a426c84f109920fe427883e9067213c4194823909e208a3f5c84f0fd5075e45b81d6821722dc0854803916e200a43cc8b710f1210645b889c8fd322dc3f447f9916e1fe2003c841000d1f8e42087e28fbb21043ee47d391561f4a453c8ab114d220e4558882911b22ac446403f91ba00fa462c8dd11b521de46e88769043237441045b591de16d2413c8ef104d224e4778892918723f447d489b91fa226a41bc8fd106d204648388108faf241c3eb4891920e224243ac90710e920d648388349053241c41448c191aa2392452c8d51149226646a8898914723a4451488191d22202436c8e910d9225e47b889690ff23dc43f480d91ea20323e2c8f50f89221e47a88868ef3243c3bc48bf92121de245ec90d0ef122ee4858778902324143bc467b91c619ea2dac8c30b69203e46285b48af722f42bd480d917615ea405c8c10af5201e45f857a83af203c0eb47ed901a075a3efc81103ad1f6640581d68faf201c0eb410b8fda042a03bc7df00ed00fe3ec803e800f1f5c00347d38fa6001a3e7c7cf000d1f263e480068f8b1f1400347fd83fe151c2b288af11fa1ff40b4819711f61c4439d88ad120e20d4171835686a70e7c1a94357873e0d5a1acc39f06b1141e2a485068a07152428144c58a961312263c54b098d11b62a6846c88e7153423944718a9a11c2214c3cd085110b61e6842c884f0f3421344a1879e12822b1c5470ac515862a38560a35f082c8d741338aa204ca2b9c54f0ae50f1e10b83c6a30b086c8c25193843a464a8bdc3a722f5463e1eb918ea25b171c896513f841244fa87fc7ad21fd45662f69158a3a7084c8a344b58d1a12d286ec21f21b943ee1cf90faa06f0f2c81b42a387560a8a154c3ab0551120e2aa84828a33154428c443f87aa10fa23ec55508f911ee2aa847a89031554240430f87520c3a189c3a906250c561d48314895b0f5c256436f874e0dba1b4c3a706d10d9e1d383668467086c119422f843608ba11ac21b04690b3610f82cc85a3087c16844af87ae12ba116c21b045913662a984d889af154c26b44d58aa61352186c3a906190c461d4831096eb0e9c5ba42d5843e0b52167c21f059d0b4e10f82d284e70874139440187a61002259c3d7096513462a984d089a7154c26943c1874a0f021e1c3a507850efe1d283be8adf153c2b751d18c76426a290c5510a4114762a8851c8a37154428d451f8aa2147a2b6c54f0ad915ae2a7856a8ae3153c2b851b587a646d28c1c3d7230545161079144a1b7154c86d5055843e)) (q (ReplayFast.packedGroup 6 0x4eee03593baa77b16b401b83f0a777179c21553b985fe08ca9dbc71d0ebd4c8e17f82d0a53f1b0c99150ad8802011c20f4d1380d6179c856842a98ef14248c74c7198e231da687d26919ef1f5c4214c9d8dea455263dc1fd253d31de63d8c9d18ee0bc46894c9d98f60b8416f8c9c98f733dc63d8c76992704249db4c7b98760ea41d282d7047a31ec1a286f3192533de16f8c3b07520e94173823d19ee0d143798d0ea76f19e425053b5a70a22f29d9c7552763168435253af8bd2182a9b5c5a126d54eb637a86a0a1df1e9c36b83b7211321344794cf18c0609fa674c113211131c66748c7105e230ec877823719e14dce1ed90e50c1131c66388237187543be1d383a926e533a61d383a925cd31b62f490ee987730ec636824f04aa4d9c6104c3b98da4d9c9d68ce91875216642c83da950319b407d865901c62a02858d0b108554eb663683a9075642da9d5c3a707564e9a9d4c6810b314e9e143827d0bea09ca9d2c865100d33a61268ce8a74704f498f93a1a19e056a9cfc2b516914e7628484aca737162411753998012005409753978eae1a929cac2cf059a162400a8234a72701f4139539180d2024a9c7c5ff011209ca9c6c5e910194e2e2f6842aa713138c5ff53878fa2218a54fc4df18192a4e27084e315252a5e54b8a4109be2a7a9c2c54d017e075a518ca31064a28d29c1c3a907564e062e3805104694dfe2ee86fea6fb16b41f6537b8c9e18229bcc0750bda10b29bbc06b01294dd6340869ca6e71a0c167537180d202529b7c1b521114db63aa86a0a6d71a043aa86a4a6d313248be4cb98cf2042424f4ca7822604ba652c681231d31b66368ca507520e9416b8343194d31b61d383a9059e4b9c3418c6d05e232e29b3c3a907564d96022822ca6c70e0446a5361873e1c4440852ed83ba079497652378f56081c15e9236a6bf087410d82a2a6bb12a426c46878d161a1a9adc7110e794d6676f82f120a14b3601291b325994d5e3de91eea6ab1df426b53538efe43229a8c2150ae511be05f846ea69f1df49a6c78b0ccd020e041807908b14d2e054820d037d4d26356813d0f4a08140ad87f30ff2224447884c70db60f942e5841aa68f0614393851ca68b1ee438140c38182030c01252218f664882901d203076d4d0e0b493418e220d5a8b9c38f22e54cf629d933ca67f085c46d533d8f66189c1c78760a6771b0418a53398f3e14942b25337842a432299ac39307894cce358814105f94cc62958198a65f20b441c532d906e22fa995d005049a3962994d32904aa09347d753299c06093c71753278a522fe28fdc1ff02d6149c8fd8562a63b0cac98e532589c22f92991c14b09b1493e102924e9563149455851d78e1e475a990c20502bd4c7e35686d6a63b04ec98d411b8236045c0fa531b8f4a0814271924ea6331efc746531784060e043d0832f07654c561d3817903e94a96067863b25494c4e0bd84370a3d2a0e5418c111546121c5ef4a839506122c2448bda95072a7c2428a82a623191c0688480a5bf050496f530f835642fa986d2e720254a2e1c8928aa3ff082c8ff4a658732189c058828686330c64532530b8d061a8a984c20722921eac8918843076d4c1e05b81fb090e499c853d0a701d54c16133836ca2d31ea410491688fff033411482a68fdb1fb407540db8412151c07687e50fce1f5c459814d0acd035e0b4839f03f6036c0ca80d701ba1f663ec87f702b1036e3ff87fb0fee1f5c06d8158a5e74bcc0bf82cca607168434f52e18c8e4b82980c2a103d60c52979d05525e60b3a97fc1970396056297ec12503f2065a97dc70f0e7920c63fc8830a5a74b4c0cb52f985c2384a97bc2d321ba1a3428e52f58f0a1af4361917d0a394bce345851c90ef21dc45952f181620e348b852ef8d7a0b4a976c0b103714bae16090faa5d30b041ab4e939f8a3a4c06e8e44a4e70ad493952e782220b32972c14b09ad475e3cf91d6a5c70f5c1ea851aa5c3034415352df8d620bea96ec4390306147a96cc43125b14b6e0a086b122e94b663bd877f0a3e079485d4b958e221c3c5ca52d7870e452a96ac80503314b4e401883ca5a31fdc3ec52cf84620c4a12dc25b0cbd1ff629587fca59b09a485e52cb83ca147a964c08d05014b1e40a825ca58b088c18d8f1ca4bb0e1c92e52c384ce478e06891e2a583024c95fc7e310b54af63018280a577070484681bf257603da92dc21124b54aee014805f02e94ae6137836ca56f00a48c58024a56b00a4959d18b00c547568ea8562a5631fdc957c847076d4ab62ce86a2a557187433551f7841647da954c57f0b1e1a8a949c26d25254a9e1fb843ea54b0fe424052a387ea105a950c89b115d4a7e1da929d83324a6e401884aa2d318bc05b9168a5331ef486c52978f62187474652658b96015420d525da4ca099c1e281d903ba497294ac22925270b1401243598f7e44f20bbc16906b105d60ba817700490d661be8358a52304ec0af528f8426450a946c17b037d1fb63f387eca51705e48b952898ace471c0b052878c164a163f188d2a50702c43139171037e1d840bb871904e60a12940c7b30e3a1d8293fc6bb0f2d11be31a846e8d0f1a1c3cb527d8f7e0f1293dc635052549e63bf82a6a4bf05e492f527781620a0a93ac5fd04e549ce31888ad1166448c46291490cba097c3018282a4e3) (q (ReplayFast.packedGroup 6 0xf3c081814d093e02ec33a87df11721de423293388ab70c5c57284df0aa615445f18555177e0814443800327c636741e78c170a8a1f3c24f80bb0cf234443998c97029a0494592881306e21d641cb8db1174213f42ad8cf70765204e0f081e90a8206f2399c0032132044439947cf80064f8c6ce81010206042464b8d1121321cce09782ff00521aae65b823b187d14c62718bd087bf15442aa8bd709f211146bb40038006351c1ef844f1b6236fc3c887890f02153c2aa8d8d08a236ec3ae86650e622fe45e4848517f90f7e0018d4715ca1e042a7878d07be10446d386ff0a62138426f8bf68a6336fc0018d4707be10446d3878d0f021bfc2988d770f12153c2a98441088636c46c68dbb0eba15643988c068a63101c6b18ae50aa615546c68463178e13845df43df98ce000c6a38dbf0f1207cc3c081e1187e0f7c6bb8d8d01ee110422180df1b6236ec3ae8731152114063e887ce87bf0f7c61f8c670006351c0f981e11b1a03dc06f84631ac614c42808db10f221e042a78a8b090a11343328a8c8a03148c27c85011b3914c62018a9e8a0336c463381e103d24f9464b81bb031e29221efcc3f18ce07cc0f085551b1a03dc06f8a7a800736fc1788002851f14040b98d77283e111c2248cc51b760f7c6334227a83e3312082d1a50db502b6a0f8449198a4dc4633406f80de00e400340038e66325c6df91c90ce602b41ed8857114a2144443881310ba0f6457283370d2a4e246d884f909fa35dca0f8cc500065094298400395ca08143d284e32692154c57284e30f4a081460b85450aaa127c001810502b61fcc3fc87d711e21b6c35586af07e6358c8da8cb7051e089a9c4cdbf025a06dc1768d388e67325c6df91c90ce602b41ed88571182216c3f18697271236c4a078dbb0e6634e4a14c1b70259503e64b8db1281e50960c4812ca81f114c2238ced98ce36346bb806b19da02429c4c5510aaa13e429487311aee36ec22585f3087e319c0328094a39336fc2a98551239102b66df85530aa202b48e4d1c91b392a7e57287810a9e154c3c685511b4e1bfc9c48a9f18054e262a785530aa213849c451c987ae12d468893e5285102b66df83db10ae2304428888715ca19cc24d84a1020602b4a1291c90d2e1b14270940ea84b2b943c0878d062e1c04a1284df281d50962a7855117d94726572854f0aa22fb4083c13d040a137c3cf91c90ac502b66df83db10a2221c33984a10206325c0838101000a2b9424d813d10ae230442d87e3182e1e042a785450f1a15442aa8bed1782509410284df230e1b143808697062e14ac0ad812d025e1fcc056942a91fb0cfc47e542b8fae319c05b8090a69323f402a9348a8530b8c64b4a7f81be118c53f5427811a07840f485510242063c0dd84f9164d50962a7855117da1e043c68da70dfe13745f853ff8aa615546d390ad27fd508e2a78551165e2fcc2938bf8a83f15442aa941d811217fc21f54178222504e34182d299db038c67653ed90ae0f6a57dc7590a852b965728da703e60784a0f8c6715f635dc9f68d630816363407b8c3f01be28e257dcafb0f221e04223941ca7db4fb49fbc4631b194fb62aa8ada95cb505c9fb8ae527da508438794170d22153c2a88afb0e56150c2918c170f2207cc2a981e103d215142aa84b90976358c8da8aeb15b61e7ca09941f03720dc439d88f9102218d41538ab4a83f2bec3c8878108a65072a09c78d09b61e04a0987072842505c2a7855115f62b943958543036e507c69c54218aa22ba2a0fc3170d221e242a781e915d64fac1bd8acf15920d0484c836aa82f136ca0b4ae595ca1e443c0941d9b1a1994a0c541b880e03daa0cc54f0aaa02f65758adb090a2bb205dc0bb017a1f12a0ac8c10d2d504e9f6854f0aa613d4a0a8da695cb2beca098ae50a8204b2a09d413192d505e9f687810a9e1e346d386ff282b2bbc26e8aeaa8272bec2298c6715ca15043ad8d39031a2aa2572cafb1b1a114c0f9854f03c215545728b01090e03ec5214afb95f636c42a894130a4a2ba2a09c54f15d54fd615e93f4a823494c39c540d851633b257dcaf115f60e64a06540fa30e369aa06cdb12807153c2a89402a817154c2a893dea813189c3ae5405806204ba57dc1e103d234e457d9405037e00b416d8d11280f04440975405825a2bee69c82eb192d2aae555940515f214ac57d54058a4e14a4580540395d22bac2938aa8a8031a0c35253ff8972358a9fec2e7192d49ee05f927aa7db4fb46c6854f0aa6155456e8af5090a2bda9fdd1e90ac9225e44b8852a7f31e443c08666a7ef4f8c6ce53f58f5618bc103848927e747c41db53f18f52122c89f91e9a3d2197a9f7c7ab07614fb63c887810cd947c68f88848a7d7082c3d6870f0a4a0e049b193e9a4a61cea9f3c2ff06854f962a9855127c14f8e3409182a7c3044c25753df87ae12d29eec75b036e150a62ac54f0aa61b1427a4c4998aa46d4624473f8f3e1cfa9edcb2f27b3149459353d78e4e06141b652558f421c3c92a53d58bce4dca558c37305c643ea555caab15622ab29e9c7b70e0d2a5e3dc91ee95272a4c54b53d18b7a4ee241bc83706ad375617082f11ba94f3e2318a7aa79b0d6c17f82cca69b1edc9a686fea797162411953c988c212429e3c0df012d4f16395860ca78701ac04953c182f614829dfc35b05a5) (ReplayFast.packedGroup 6 0x15143c685510aaa1bfc6b684030822354461580f701be29ec51c8a8b15122a1c234813d0e2613f425f80388847153c2a9842309ea35c2211d3e509b6108a260d3e508464f946b78d7d0ce6000c1e7855f100e21943ed8d6d182a02340f9854f0aa607842a285510822100c61580f71aa2037c5438037277a130425f846900ba2a2c54484fd09f600e22afc5530aaa16bc2d68caf236a35422aec3e5083514061e6828f021214022adc55117e113fe27c8bed09ba2f8a24cc5530aaa32ec8da8d68815b13e45f8406f80064f946cc8d73011a07cc0f085550932350c6c4806f1b4a104420180f70159126604683d908ad02ee05d83ea892f019c04a43eb811a115a05dd3e300060fac21180bb1b4a3664037cd890aa6155424b806f1abd125e2a98555236a101c65a8249187102ee9f1808d03e6153c0f08555092e365c6c085591786118c6ac840701ee02ec6194497811a11ce27c81f30a9e07842a8855517822fb4239855908c6121c6ad941b151111ce2a7855117da154c5f18d8509be5082211c08d03e6153c2a981e11ade35c46b98d6d0ab22f9425c8d51080e03dc05d8c2a87d702349f181f30a9e154c0f085450aaa104420180f707d630546b78d731ada30ac6a883e701be13f427d8a8b14f62a1c2ae855f08ce11a425f84c122e90fae04681f303c2104407b84030aaa0fac6c480ad987202b46af43eb811a07cc0f0841101ee100c9f1855507ce13e41f4cd81186602b46ac43e7882202340f981e101ee153c2a8855517822fb45448487185e037466f43df849e31d2147c4f91925089e3e585ce80e70444169407185fe4262036c683277d019e95f83da807308143ef8066800736340398da700e200e46a3800327c636742a781e103d215441138db100da156464b8bed09f235dc0968445037d089e0398da7000600e46a393e31b3a154c2aa84411aee053c6b191b5080e1aaa0a7c4b908c6053a0b8c4e32649053e2a98555177d01ce01c8d4703e607842aa8411080630fc6c68d6300e636c4227844118ce03dc6bb80ad81be4f3a039c0391a8e000c2018d631b1a01c469c93e31b3a1e243c0852300e611442228dbb0ec235dc39b846307bd01ce29180391a8e36342088c3f00e234e40f981e103d2319c0df80f701be064c52440718006153c2a980711b6202b461f80731b4e13d437a82511a4d01ce0388db1015a30fc0368c9715ca04b40d98c6703e6153c0f0807309be363407b80bb81be2a2a039c54f0aa601ca056c0391a8e000c9f18d9d0a9e154c2088407015a369a036c0030072351c9f18d9d15ca153c2a9806d1b4e054c61f8407015b358c25c80739b1a15645f240718072351c00193e31b3a2b942a785530aa215543ac8543036e110464b8d8d1aee01b46d38153187e101c6b1806f8972118c5df406d8072351c0018ae50a9e154c20884f5187e1bd40a88d2680771e040f083c5068500e600193e31b3a153c2a980ad09ea1bd469380390202040c64b812f0052094461f4039815a0f6c42883e70846358c001854f0aa613d437a84db110e4f8c6ce83cf0aa2155401c8bc117c6128405d83e90cee1f1401d806d00e201cc113406d80064f8c6ce85510aa62f8c25f8ae5027a15545e08205182e15143ef8d8d00cf119c2ae877880772b942a8855317c604f41028c170f0207842a28db100761f7c45c91af221e2e8a01dc06700e6319c2248d76807302b41ed88510846358c00193e31b3a00e414783e70006153c2a984f50dea349c9fb8ae5040a221c42e800327c636741e78c170a8a35dca0f80bb00da127c2bb86710cf20fcc688806f0cee00ec404406f8aa614942938beb164a4a2c169811127f901b61e78497029d00e605683db10a20f9c2118d6315ca0814001855309b62154871885d10b64f8c6ce83cf182e1e443c085450aa215545df813d097e363401c87c507e201940b885750b6201bc6bb941f087e33142f9806900da36ec3328c6703ae2f1422486531b6213ec45e406f82e22b94102800327c636741e78c170a8a13fc27c806b00de36c463387df08a61de43038dba8073000c9f18d9d0aaa154c5df84bf092e2b9409e8205079e305c2a2803907d6203414787df03ae22e444f847309f2179c6d885631b761e7c3aa8bc888e71c4c60b85451aee1414a0f855d198a17ac45e428f89fa0a3c6d84227844e35da232c03d0b660fc2211c0030a9e154c27a86f51a4e15548da840b196e091461f43e78006153c2a98ae509ea1bd469393e31b3a0f3c0f7878d0aa215545f68be51786126424b814f1ac646d4189831d16f1053e2a8855507d20f9c3e2880d00ca10942f0843f1aed02b61ed885b0fc621441ec800327c636741e78ae5182e153c2a985450aa215546d3846517da2f945e1813d0932125c25c80bb015a325c0a793ff0b0e16a440684230c6635dc239843f10f6019403f87df18ce05ac04a40ad88ca153c2a98da700064f8c6ce8be50972216c3f1854f000604b42aa85531ac646d465b855117da4f8c6ce879103e602b46d884f91aee507c66282a9281a2d62056c189036a02b467644659b4e216c3f18851110e000c9f18d9d15ca305c3c0854f0aa615143c685510aaa137c2718bbf17c62fa4383855b17d614946d88543051e06240568d7708ca325c39987cf1a2219e424f44658e1e1e7c26f8205110e)))) (q (q (ReplayFast.packedGroup 6 0x3b4c178902099a3334481982f11db1334617082df1e25308661d823b046e30820f3c1e903ce333634382d2998b155406381f49977080c0ad4cb784360f4c2e391189297149c2b149499292252c2cc4cb183fa081c1018a2c896b137425a4caf91462222656cb17024a2b3a64bc2c105e5324678082f120fd31e61ca928e98eb18fc2cc4c678a6610c496c857103b2077428f87872175317e15a80b50916429c89f4c5b816e1224317847098af085c3e0856e987f1dfc3c3875c97af1ebc37f4bd5842a03ea5e7c0c70426483254ac62f27e129f653e848515292bee0ff8196950307fc0cc48bd83fa49aa329c32506462bfa25ac7a5263d053e45e81e103d2172c5eb8c3f27c6194c0a78c631b2e00e409084b50376172c01c8da5031e1e443c0854f0aaa509c5948b1f1ae2110c6c28665090a2caa25ac7910f0215542e58441089a35c46d58665096a36120a7cc3f27c622f43c887810aaa172c540814f1b3211042268d6f1b4219946c084b588c6193c5e2414f950222f43298c3f0b9612d4090803918ca110462b814f18b512d62e588bd187e12e42a785530aaa12d42268bbf17ca4fe45f384851b22194466f44b58b960f7c61f8a8107b212d42a98c3902a62b9a540c8bd0ca6172c54084b90a46153c2a981e103d22bec59281bb024200e45f2855918b52bee25c854f0aa6319c2938be49503148c32993e30a9e07840f485cb18be00e40c7812103762a046c04653987e4f8c45e844f17aa11143c887810aa615542e584510cca194c6c48d991ae636cc327846309722f3a329c7910f02172c332854f0aaa31d43298c791ade2bec6c04c798aa612e427c8be70c9e35b263acc670f221e042e586650a9e15446d08d810c9e15646054c678aa6154425c8be297ab30fc227844527c62f5c45e85510aaa172c6b88da51b2e13e422893f91b563614327846317a9315625c8cb8989300a40974c3f97ae22f41f285cb082d30ae16f8d0a982f0aec0764c158d064c8a607c6830d3d2fc69ed8b2897b3002c0314bd78f92094c1278cca97a32f145fa848715192cb60da812c95f71564327846317b12a062ac8b28896b1e540f982f105d60b9c16f84b5197634ec6958d15008a0bfc9dc8589150112d616f82e7096a10446568d1919fe0bfc37a8348896b0b7c17382eb165a12d46568d2f1a3233fc3418afa896b22f416f82e705d61e043c685cb0b4a12d468b8cf90e0e502c341869f22ae347c3ac84b91a4a34a43c887810a9e154c2e58d1d0cca15643278c04896b169416f88bd0f221e042a785530aaa172c9f18bd1089e110422684b50cca12e45f38bbf17ca12146838cb10d062f5c3524bd18b4a4f8c45e82df05d61e443c0854f0b962f4434186a517e212e469a8d991b021d5c2ac86651b42193c5fa4bf18a9e154c5f28bd7196a15646584bd783d2011417f82cf045a099c8b94afb8f2207cc0228afa97a304842a7855303c207a46868d0909722f446818445037631340c78b310ab2341a5e8c5530aa2155427c8bcb08c6341a596c2df05ce0bac3c881f31a4632cc69b8d0b008a1a0c57dc2ff045a0b3c572c35b217912d662f8d6f1b0212d46d04a9f85be345253fcdb705c2343245eca7f11792a06167835b054929fe2aa8553236a093c65148bd849e335244fc01505a1204e2a985551a3646d465448098aa615546244807816204a23efc02d025d1f6e2d093968f9f093c67347c98dea461a399c73305ae0b9467d47339a2e0b6c67c47138aa2155403f843e87bf0f7c00146aba15a105a077c20901dd1a5e058812c8ceb056c8f583b28ca735e427c8da08abf157c59d46338a52181e2958bec8bd71cc434b45b1803604c22d7c01b001604ba056c2ff045900e601c941f015a4b222afcc0f0a4e304a056c55f10b60f6c056455f8aa200e42aa85f3087e006c032800b0abe1f8c04a8189025231d2056c0390886157c66840398006093c01c80ad000616bca148ccc8b5f07843c08371078a094c11e82db1996328c9f38cc68aef153c2a893dc8abf093c001455b822204a227fc41108b113f623184648983038c9604227844e214a25ad0eb08c6232485a93ba88e700a48c4812e88d306dc2a7855115f5108e34193b287d7082c3d683b7220a46ba056cc87015a322c2318c8b011a000c3c881f30f0207842aa8a8118e902b664280030aaa154c8da80ad18dd0fa624580bb89122f0a056c24318e901be3ac86a480730234001855303c207a42aa80bb0072324464381bb00de02b41f48c85236a102c637824918390fa66508c9107d201ac64183db10a242d4214846319150fa62a9855109f232341eb84b507cf0b8463c40ad9942324400187810a9e1e34056406f9942000c3c0854f0f1a01bc056cc8f0dfe1b342ad8bf70a4e2cb2037c06f191a13e4645808d03e607842a88555080610446428c1d01ee29fa037c06b079a154c2a89183095e16240808015082244dc60e8c851916118c01b87c910be4ef201cc0bb011a07cc0f0855500de0fac9f28039084602b4201841101ee0fa405d806f07d600e427c842307ce02b69f287810f1a154437f8469015a153c5fb85591b0111a62a880ad1b2d108e03780bb07d600e49f28c550a9e154c2a884231b5a13fc6d14423811a000c36684731b2d00e6260842327ca35bc60a808d03e61e042a7855303c2) (ReplayFast.packedGroup 6 0x9ca94dcad303f22c625d8c21d05012d965b282b317612ebe5d78b60876702ac07c419d86fe0ecc94d819ca9630444a5854b58afe1922a58d4b1018543ae1c090eaa96707f41bf83b32536065294ec1fd06fe4a741d954b18b2a0b42608c37f06e62c4a11ac7930f0e1e443bf8234980b30445db82b316d12ebe60282b3175d01e603d807903e952be08c835d059952b616092de846b460411a54ab89ba2b9aa54c14b28ea0c52a53c4e317495296a3f898aa91b076ca46522f8c3648ba8ebc54723ae252a402c70f0a5205ac402476b8d2a1e943b554a38a4e05ac48554a189c64fe25a3c485168d527e0928b0aa93b0bfc66f5301843a086c10f93009ea308dc7a8483190624ccaa4dc223266520c641893209bdf09346f743b383fa0dfc1d95499894a1a3aa4bc209090e159a6f8c24d1be152562298668a92716242c78648a92314cc28e4805832e20148b7548f83b613520a3c311061e051c11853f98f3e049429593f8a5a304f4968548d83d603eaa40c7870f160b1ca408314a9170de406b548983b20f12a43c61b0cd152163cd81ff26c1520e2799336a38f471c2b1548183c60dbaa3fc21b043e0c3a9b0c38526c14fe60fc8563116222bc3fb911b27f2056a9b0c52b0d2a1dae3b58562917f4d84388837d11f21cea44dc89b117d51f62db85dea5a736441be816925a531d63218c74a8f3052ca3c929e8ceb0cbc33a547b89b644ca33ac2030ce951e634683148ceb04941bf8674a8ef0f5c1e984d0a8eb087c1eb868d0b3151ce12693fca8e3093c829546f846e3aa2a36c21d043645a2a35d0a509ad3d6e1278f5aa0f7093c83d4f5b846e3d6a3b3c6810d451b7627991328db31b743b386d8a8d30cb49b1543f81a607d2789c6950f4a15843b5c8b1115e23b446186d70ed645ba755c4d7287e1342121ceab04863c4aa33c52103c61362a32d0f12641518e34a8b5ca8c31c441aa455d80aa15728ead1d526b5517e12782371be9517610680c326293d5612782371ea903f691380fca7434e8436b545b803600540695459842e515e2768572a8ab052c18a5081849e4202a29c1251655510e3bf878b288546a68d48564a8a30d04380544f99be1964668544d808e11f270dc2e11c35512e299856aa893076428e5447a1e2057aa22c52b070646baa21c4f30dfd51062768d50a87f05142594e51849e3942a1ec1e3062950ee28f851902fe45e2728c24d1ca147d63d691f5109d131e35684c6a8731ea42b3543789be2f9aa1ac6af06561b6aa19c3f50c914b46968815aa48f1e849235431a1460c44a17c11903e94c76242931c8e5b1cb4408542d830a05f4259542b89c61e94a13c15f219e1b5aa10c14b0625506e0ed84d6a577046495d540f83fa0e0c46a540d91362112a05c20d01f54ffe0928158a7fb37546f182df1c3905860b08dde8337066c0e2819c82c30b7c70d415d82c2071c0ae53f98396065a9fbc695024a3bba3fec79f0ff944be8da912f05414f9e29085429813137c604520da28e48329eec08908b14f6e3d39246a79f0cdc55953bda0b6413c328904ca7470cfc56a5397809a08ca906d20d01f5491e1019246a713428418a5385840a37329aec5370eb94d260c2836ea6870144118533d8dea0d32182c04d06094cd652e8a2f09c6296a998cb9d090e2ed2993c3b321121b6a992cba7235e2fd2989cbfb26132bb42718bf4a5cb1a5498f52cd8d2a2ff295dc35d05a53c4610284e30d5e04ec3d2856711621fdc41688ed1a5e056c17186d69e0b3c44782522f8f0e1dfc917507da0f6194483e4f118cb2195c7884f059e0a194478152958f361a5436b5289a2aa117a937c6af027645d2935c04500860c52934c7a5040a138c2b3526787c2169a182c3050465497e2ed834ca473138491143f390a221741f9522f8a761d72906c0c70c9146be8d79105109d47b6109910ea3af1c548cb4105820a159a8e4c0672785469687683daa30746942b3517380ca024a8b4c0c5054143ae34a83312075429e14d86488a0301ac2805033841a06e244fc2ff113e4ee2810c4e127453be69af92cc9da708149444e95843e4a52726c2b524dd24362ca890c9ac71aec6b14dcd8a4a475a6dfc48922d136ee0ff93309b6f1eac91747fd86f61ff2483d367120d340e2db8d0283cf04640f3494b83fe252a62fc20918bd36c61d193849b57149c9934da7857a4c226d2c38d24bd368610492389b3b08048f648ef874623ba6ccc7bf221d365e35d935c9b230df49a14d8d8e3a4cf26bcc539262535de0fe9268920b07fc93348db8426236a194c3290d5e2412427c7ad109d35c606391409adf07640f280fa92c335bc4b089c106ea25f24b0c377070625826b7c9a713aa0df44b24d6d84964ca2445c0691115358e2cb8595214a00941fe84d69ab7083495d4d59886a032c23e4d518d864b926a3c5b70b721e5a69cc20f266934be35782fa9a53099c9eb487780fa01e485e44718aca21dc2384d2782f6147268dc2110ad934663c587870d1e469a686c71f1a1934460f181db037534360bd84a50a721472683c5f7087d340e2f7859b0b3133fe29c84b28097012c0fa446d816e121c2364cf799ee33fc06f80e51cf533fe6e680e31c1533de7f48e4d01ba3a52676c2eb05b63b5a66fccdf05be0bc48144cdf9e0e0b8476a4cd599aa0b8416f8ef899ab)) (q (ReplayFast.packedGroup 6 0xadc99091eb21fd131e09e84e1098d564e3dd91ecab1f1754ac747178e361c5c3c284f117ae1a6c75583fb223156461118e9eaacb1e1c3da861d2ac9562e3d4958aab1f176c88c558d8f5e1d72477c3f5262120762e687a3016a442440e88eeab1708242458566ab130cf487f55878d322f5aac2c22305f9560e35b84d6ab0312ac290557f8f7213cc2b55467a73e519a9f4d3e92ab3094caac557d8be610faabdc5c30f2d55e69af8025236601141534f3d846e092c79e557784360aa2abac37b07022e12ab9c2070769555e34084aca9f714f468d53e9aaae3eba415c6270ec5071e1c087a127d24c5a0e2c1c7038a20aa17dc847108620b441a94fb05f555c63c3877b0ccd55be2e985d922314e260a58d5121b64d0c9c4556d81620702ab5c08d050555a61118f1eaacf41cc7dd55658bae199aab1c7870ef619aa2ebc5d70ba244620a7c14f000555863dc90c8aabf166c2c385f1226a177a9fdc7a903fe4feaaaec18f03263ae25fbc3d317ed2cee1bb8b3aaab70a6ca9f4bbd8f521e7c5de4b47855e2d1aa6ed4dd05722c645dc8529176553766058c130a522cda853c5f9214d33a60da8ce8a9830804a6e54798d8651e2a41c7b9290550863619420a687171c9a14d97828a365a6bcc7231af14a0e2a09282a8735304a1c555984723cb2aabc23d1e392fde2df85988da71e942b146d18d9e1b44369900697d32fa45fb5555847a3cbaaa9c44f050d55467648f9b05c64022aa7c25d102a211aa54d4a921b554e67aa9538aa9b12145e384e315b52d8e55d84df16c5552e1fa8d5097b713845ed5437a86e2fd2aa4cff9047a3ca2aa3cba5162e149c5d155459ffa550e1788ec2aa8347ac1d7553f808a54aa451c8a310a9451e8a3952aaa7b39fc11e8e68aa6f54dc7e0553b85560ae45ad55399fda08f47935537847a3c7a465c87f11961832a9ac33b15fd395e72b825504763d7aa8dc5c1045d517ea8d951ca86f50dc5764b7d827604f45be4ac195820aac15c8b669c1f517c7075533a53e13d2853c5c1214d396612a8e109bef37dc7b0823b1cb137de12a823d1bed546e4709516a40f481c470951aa71701d49c54e579be608f472b553193ee275c24289f0aa5f087413f545f849a517a504c9531412137c50c552d84a23792a92c44f0eb937d6a96952504a608e46fa5525aa4a38baa96c25104aa08ec79e552b8b8208c2a94c55915d5549611e8de89c1f54a4a928e0eaa53095411d8f2caa4f094c7074ec582a63b12a92c255047a3792a91d5231c8208f46f55523847609547a3552190d210aaa7ace0b04763ca25dac5cd29e92b065da82af16950c961928ac0a99f1a34a6752878bd201a49438092aa1f17e4324529baa1e4a6aa60c7a923d147c63d591f124112dbe1958b6ea94f2ea4a538acea537530494d54f58f4e53d41db47938f261e4408d84ae9703082c101894e8ca7194c5c0833d1589547e0b5852715f554763d583b6aa371eac32e46cf9f563fe43678ffcaa33082c3d68567220a47faa8bc7ab0cb52fa65f484df15dd5456218847ca9571eac32d88e1240d05c60b894ab15d5544e1e983d108315446134809b0501543ea60820303fa2ab2a86c0ab08b1542e1338179071a0db2a84c267071e09faa83c08d04f9140e387816b0a52140aa82c2cf2025540e0558bd49703194c5c055018b42303aa19c5bf286553fe34a91838f4a13748c184b496cb0e6c143482b905634ba41fc7930f2217e41398b65010207d23bcc39f0d5e0c7c1608779106620fca7ecd2f29f7072c1ab54f985020d6c14354f78a76117aa7ad0890db153ce74580dd1c4d53c630f8bb0a9df087413e54ed870a29e2a75d0a1253d52861cc87870efe1504a694837866e5282415c837105553a68cc8598963b0de41bd8b1c900b0e1440254e783b60f12a72d48906d90676092819ca9c7138498f54e1a8a62bb29b1c6950f36081c198936321124c7aa6fc2eb1e0d537610181f91489536e0fc94d9824a40a2805cedd05be402aa6bc20b0acd53161ca94c4a9ab188c2cc54d38c4e1d82a62c627229904163d286ad09ba04129cfd4c5273e2e9aa62c2bd298953460508024a99f0474259541ba83629dc19b8a34a8370cbc1988a409463506c8644319863228c419e832b14c10c6618c8a7688e31e7c23854cd8d2a2a42a65c395229953261c0837f14a1531e10890c8a98b0ac45ad546794ae29bc1598a8ca5a709fc1e2807d03b2420a5b0c4e309c22d82029c3f900a5481688781db06254756a468314a05f1e1c3c5946685df414476f82ef206940a616092d2a02b3b9432c8ede9e1f14ac8ea4c098f261e4408a942e980b3c3c16f902e975f08549024b65810a52fa581c2db20512bf680a82e120d92bde096811e956f2adc5818baf15fa137457b4b03956e30146048b02956f2d945d78afd09ba2b441598ab6975f138c2708bae96cb301458184df16c9530e2df8400a0d741ac328906898231a0c1684b87818e11f258dcc11170e0de458d53278f4e4c9a841c78704ea0daca5f4235809a08d283ed07d0cb2195c84154c1841607fc1028aa6a97f17e413954bb80360b4a581d4bb160552d62be94b4a97b2ef458d837d170d52ee56b82b315792b66553838515b152e634a8af095fb2bf456982b3157151aea3b946a962b0dcc1bf8381162952de1408287071a) (q (ReplayFast.packedGroup 6 0x30c481784a518e9310e61e8c418a96151c5f24c3d89da1dd42768c67186f15342a58bbe986311ec85d84c907fe07943918520985340bc23d47238e3e1c8c2cc4bcb8c7642ea465c8cb0862152c5e5854d177d2f2e46584310a9a151c2768bc29197232c3ba4b7f818e1202465c5490a8e13b45f648858656437c5bf487d90d61e5a2d8c00b0b6121ae2dc86bb0b31203e3d8866a8eeb15242a58be28d271ee42b546658be616622dac07709cb21a41ed442f8a9a152403a85ed085d10a604c940a8793109c5e58d6684c321fc43541d58f6e1adc37f410b8cb233ba02cc3e100b207542cd810b1a8907560ea80590a9a151c6a48261079221f4621848c879342d421384491a79098602c866518a209841788c8084c316046bd854d0a8e123c44287e327220bb465f82e11a5a33f408893be83ab016433281d51a8a166c6a48d410e62333c2a685470cae232c24641d580b2042e1278cce80b319942c08059021609840ea83db10a20f244438dbc87932144429885d10fe4df41e48d9f1aca36a426484ad0a9a152c22a8431177d0f262a68547274109862c0854d0a9207541ed885110ba42d49be826100ee10a403a8bdf05e2311c176827b04f232f2130c2612baa1964669426183aa0f2427282612baa2f7c32c8ce089cb575432c8ce28793575432c8cd684c313242c0857d095a45e400a8431080107562a585470d9a0f6c44b84e4821701642e585a70216575432c84531895042e1ed95db10a2038c85a8077088e335a03bc54d0a9253a202cc6650b0231cc61e859b07b6214461b90b500b231042138bdf185230c4284918f05e2306a02cc85310fe15342a38c77091e123406f80e500b20bc442888571132230442d85b500b60ba411d82e1103e07543ba82951072152c42e854d07de0bb485a842717be42cc1e4876f039e074c1ab86930216001c03b85e904c11a4e3ba877311e2203c34945b580b623b42a5885d0a9a0fbc3ba877305d208ec2da8692988f31746238c5326d23182349c3c90d26203430287730ed2152c2a390a88d2715e434983dc986f215c4528c951882359c61b4c9590ae229463b8d672bb603946724c77abb603946774c3d987a576c0728cea98e7199464a85810a9a152c64c8035008e0f6c428885710ba42d444388a507de109c6de8d671aae353c6ae8c7718e532666e0919f18e73254aea865705e231ca64acdc107b6214442e8c950b3635848cf82f1193135862a6854b006a011c1f78d64992b0f6c428885d0a9a152c1788c951aea00d402383ef1ac135d65ef8d9b00520f6c42b88a510a242d42a485471aea36bc2978189215535d62c285830b0215342a480290226463c012850900ca10a46ba4dc181aa576a6dec5490a9619cc24d4db5ab4e0f6a6bdc0e3199d32be2a4854b0ce6359c657849a9acf15242a3852c9a9701fc0124c6980fa0092621c657199d2f7e2a4854b0ce62f7c1ed452d8e6214b25efd1db093522062a5854702a6139c92d888711291996aeb8d4b0cca327c2a685491ace310c440887d110a42d43f18bdf18d2037c6da94e91af536d622090d31b692f7e2288dc1084e11146bd44278a9a15242f38426910322045ef8dbc9103359c621854d0a8e512443088812ba6123aa24cd671886575c6a5854d0a9651226b3d5d71a965774af0887d10ba575c6a5937d080e359a9bec54d0a964df2af0d5d71a962f7caeec4131b7953a60358428a4b715242a5810309392f2e85a88a08ccb496c6e095d71a9619946bd8bcb10fa15342a3848f08a2579c634525babae352c92d8dbd0cca35ec2a685490a96179c213886b10be104caf15449880a57829d0c64f0919496eaeb8d4b0cca35ec5e5887d17bf15342a3848d0cb233ca5e5c54d0a9242d421384290bce01ac6e0845118d11996aeb8d4b088219925cec11300491996aee854d0a8e2f2c218866517852b861e883e129d119966e095d71a9600c4a24840f1b7a193ca2484db267e04843b9854d0392074c3b4866524b646dc5ce8ae10f722f7c19e93a08ccb42ac095810f0a3a1dec3c38665178951262b58d1b0ada1dec85594489797575c6a580310a92152caf58bcb0ad6346c2b6877d2156076c26a8be2979757ac2a685490a9657942768bcaabcb57746e095d71a96103c6de864f2bd615242a584ed2bca3002af5c5490a8e2fb2af4c7bd0ad5579e0718cf2abcb1ef488355e3880a310caf0cd672bbf00dc1f755ddabae110c6a555db8a9a151caecc3db2b4e123aaebccf30a9a151c1ed95d510a621fc15d848eabab15342a395aeaba7039467955d18f6a0f02ae7c52b07063682ae6c7a90ac947d610591f4ab971a6434d8c74ab930ea435c8796a483184492048fd8402016c47e55c78efe1202768c2f105c23b42ae2cf5b2a91570e35f84d6ab831a1c16755bf94061a544ff55bd80b64ff2addc6890d0a1e5aadcc6f3255956de3df91ccab6b18f4ad9c7bf2b63187c33555af87b6569c24655ad8b7a08ca353c79b0e2205dc353873aab571c440bb86a722dd56a624995a791022152ad2c67f0cfa1e5a8f0c6f322a9348e05f91e09a43348c69081f4ab471ad43598598ab2b0ce4aca54d58c2a5352ad0c62f09121972acfc6ad09c21b6aacec6b72b370fd4881959983d6120286bd3c321ae4eeaacbc20700b60adc90180ecaa3b0af4a8e559580b6) (ReplayFast.packedGroup 6 0x2072614c2390476380a606d52d1e39300e1a086b90e0d300615a86310f52562c24591e8976b142c2564bada99e4a7a57cc15d04064ac2579c78509b1024695f809094ff115cabe845e93a73b4480f82df1ded273e95f809692eb019c04b496786764e8a479cbeb09c22bc2451c5870afe177a0e2c4630389223e2c585830bbd22162c685850bbd217e06180fa90670874abb482fa1b64272412cd512686508240dc3ab0f7a18f43cb480b8752050ca1787ef8d720c423e7c2b917691f360c680948ef31edc33547758406081c51e467b89c604f4aca45aba9aa1d7a2bdd55d1cc2064473a43ed8e26115218fd28526e1073e03487c4837b06f40e78d43080a357c1f681cf1a8611146b98d8908c615ec2aa8bc51b1216ac18f8db28b57073c6a1845107d915ee0e78d4307da11443c887810cd5073e2bd81cf187115ee0de840d1abe36242bd80d519ce16ac6b9846307b6214c125823710fe349465a8491008a16f432593b9221a29fa2d5c3ed283e112c6618db307b6195c2d588548af736241f6857b1ae6507c2258cc31b660f6c42a90e3063e439a2bdcd89081a357c1f6802708c60f6c428885d08ca464465a43ed98ca36242bd8d4307b6216c3f183ed01264e440358cc3283e35ca2d5d0e321cd15ee0e78c39082606f21f6c0e319cd0c7e32b8ce685f74b041ed41cf849a339a0e2d52107b506f63e7800282db05fc08f403f863e0b0435787110f361a5417d8775038a209447588f911aa325c94a86d50e761ce40908523110a20e46c890fb06ae0d540e681cb039e058c0b6816f0bd234bc3bc882f106619342d58255047a00fc09387cd0fdd00fe26d84e309c206f401f886310be1f441f6857a837b19ec4ba89cf041e0e4c0de467b98ae228a01fc03f111e202c1f6c49d0cf500fe40d800704c600fc31a83ec9147259c4e982110ae5221634a87110f360b0418f87750d5e23ac36a882d047a0be20e2c31f058207123bac829106a53f23b9d58b220a547236bc1db221d14d635b84d0899f0eac32287968217371c1708dce80b30164267810b0a9a152c2768bbe80b3133c02c86d70eea14cc29a85a50ada15ac0ec87b926ea1dca3bac10b18a51b5e085854d0a922f0426780590eea160c2c285a10b3a228c0ec81db11e615ac3b9877d0ef6147c44284a709ae117c20f83fd0dad23ce29984ce9147133c299856c910b042c61b4775821615342a58775177e016433e86810cfe133c26a81e329211dd626787750a6b1ecc29a856a8eeb0164267869d0f72512a3b9c51d0ef615aa3b4c183197d1b5e0138d4a899f042c64c443d872649f21ffc8a30a5d072696a873a8217042c1ff8ce303923102085c10b07fe016437692d90e9a1a820e4cc6702170ffc0e487c10216300c21e84ed15e510f61ff81c90f82042c6018ce315e5074e10983be83930ffc601810b0a92151c2a58bff062e1dfc3be83f5087a2be4a6788848217300c36284cf07fe1dfc02c86910ee615240e481d30ed2152c2a3810b17fe0fd4671848109b62be406386d7284e2a6465e88f301ca1a7442683b70f6a2eca085cc030a960ffc3de85490eea30043e08bad181a016461485a10b3a042a614c3ff0f66300c36284cf0d3a0162606c0590d221dcc0e487690c9e195c62e4c0387fe30342a4854b0a8e2ffc3dc8c02981b1dd41ff877f00b215242a38c0d0dda56723bac3ff09da338a3b7c2150ad9133e267877507fe0164340877f0efa0fd421e44cf80b21a041ff877f0ef610c423d8c81217510f6625848087ff016467783ff0d0210f41fa8c50887b33ac2a4854708622fb21ffccef19d6151c69e843d07fe27c42678c75086230c2267c54719d601646968d3d0b4216748838bf5086201642d085a50a461a443b781cf0392151c29c853708b22ca45fc808d070a33921ffccef00b20ffc2d2859d25450ffe6778d3d087a33ac2a2854713e20ffa21ec3d707aa0f4c61443ff98ea0ffc64a87230b3210f485d81f1099e1e5a69ecceb2bd534b62a4854719d62fb46778cfd88620fd46234cef988233ae67584ed2192076c0ee920e99d7319c3ba4af38a92152c5d6833d15e5042e0858db899cb4b548ae4cd7873610c46214cd3830a1c9c1b5419d865e0672667c6b709e2440a65ec6910b4a167420b841b09b6015457c8337284d31761db90890da9133e3c284cf1901232e2c285970d3919961ea85a10cc901664658c5d199e512c66b8ccf18ba232c02c854d0efa1deca3b8cd319ca15b40ec81db0a3e14748cc84a513ae32f2672cc5d0a66333a671c77f0efa566a1ffc5890b1a0ffc64a4ce18bba19b266bc54d0a962efc669cccf18ce3172667cc990a96151c6678cd71932232c2a5854719a5335e64c8c5d119601642a5854707ae335c64c854b0a8e333a66bcbe5094a27c464a4cd398ee2f92667c3f517c932fe0bf8024997b10dc2cc4c998a9a151c5e14c9598ea11ec240843d03d6570c2cc4c8183ca11dc2904c7789a613440f5878b090131ceab086b7291d31763ba88cb2bd615342a48c5d07ea2f02630c7b30a7615aa62ec54d0a9231740ed81dd09ae1e2c2408bc098bb43243be877f09ae5664629c54d0a922f02628c47b08fa1e2c625c1eb09b1311e23d847d0f0e4b2a621c185248530f629b8518919730f44658059188615342a48547178627c45f689f507ea))))) (q (q (q (ReplayFast.packedGroup 6 0x177c8294d2d8f6e17748e648d98c361ec48df465b91b2196a692c6c328a933ce7ce82df1d9533be28494ce99d709ac4844ce786f60b04975932f25bd20be41791b499cb08cc85b80492179330e2d286a4997f1a0428484b2997b0b8417682f11d9d32d665a82df05d6406a65aceef05b63b6a64cc0b70a9a211c42587f70fd2075c0c5c1590316039a64ac375241106660b4837d03313196a7590de98bf15fc2c786a498bb002c013922a98630ae415d8a78961f2c5458e8b0e973b02c40df4aef8d021a9254ac50919492a062c784b2917f212c43c84890c5e02dc92680b70912212c42487e9118a03acad0808d0c06116a43ec14f2b4920ee2a9927e90430e5493e43558a5605dc0b4883d01f6200c0468a8085ef0b0445888ad105a20d41ab83550396097c17b822105451ff615e8489240d1b560629502887b083c21e46a9869a437a333d0bf025d18e60148b9c8a0b2fd45e1848915150d4e3d0816b0a5231ea17cc34d062503f62b292a10a09029e17c8aed05062bbc2ee828315de0be4576835315d603f451c87bb0c3e433456d84870daa11c41a08ac3014e2aa44a289470c7246fc3338af1156a546c1c282ad2ad118e63dd95650c3a44048cd869b23550be617c835315d50be60538aa901fa28e40fd848b0f521b5431c86a92b9a02349398ab524ba2b240538aa901fa28e424587fd15e20de436a828315de1eec1e082f906820b0456146d5814e2aa41ca838715e21ff456446a981fa28e424580a7155207ec31c95cd18be22bc55a911b24ba2b240b48379150118e61418aef0f76029c554852b0daa2bc21a9c2830dba2bba194c4f321910a0e07e8a390c720d4c57887b50d522bb430e914b15d60a0c24390cd15b50a0e0538aa90c720d4c57887b50d522bb48a58aeb0daa1e94238831724fa07840ee861d01fa28e40fd83a5128a251c2b288ad1166448c3f38283156a46fc2e5810510422b9a141c0a7155203f451c81fb055a02d4075808d0506097c86683289043187431e91bf217a09acab785d910f91aa61a98af10f6a18e40538aa901fa28e40fd85cd0576452c575848b0d520f0418b810515ce1b5454a88ef15b51b56291852715d21c6ca6946a981fa28e4575848b0b9a1e8c55a8c012212136c0b88c3111be1b0c0a58d5110f2440c1f28c5b15b511c63df83c086a71e6c39586390d8a029c55480fd147207ec19a94b9070a1a8481d83490d522bac295936106a6136c0b88ac90d86052c8818d5124ba2b6c1f28ab5016e121c31a84708d53452c31cc395070e2bc45648695066a1c441a98aeb078e0dc41dc83350f3618e48b788ff11da51ec36c931f0b9a2b9ca2b8aec8c73148c99f435398962b0c3cd80a7155203f451c81fb0aae4d843fe84db02e2121c361814b22062b6a17cc0a71552452c57580fd1472189c17c85230a4e453438d8ae885f305a489f91fd115a023441a828304be0d4a14bc3952ba103f614b82f915de31e4578879b18ba084c0538aa910422bb43df835923da0dc41c383170d2a0d24564871122de23fc47c88ed106a364415f86a90b9619b4334878b0c7209ec07e91d48d531b5436c86a90d5a136c9c48ae690430a5c55a82f915de1734157883b15d620841e3483b852e2ad43188c7915e231740538aa927f612145e78ada90430c5c14b8ab5055e0be457785cd0c6231e4578879b18ba029c55494b9070a1a841a48fc519e60e1c5648711117e45bc35486ad11fe2b9c476938909b61b6214bc2f915de31e4578879b18ba0a5c12f8213014e2aa41d28945128e03148f191f922d242f492e869515b62bb4314877f0f222b241c2854d221e1c4401f88bf062e45bc56186ad11fe08a457385cd11da1b6426d90db0236028c8e942f985f21eec109913d070e44445648ac30582029c554838502d21c441ab883511f2317414b825f01562084576879d257a4d6a410c0ab0c3e0a02353c7bf23d90a5e353837118f22bc462e82970426029c554838722222b24ad58aee8d4f1a9c55a8c7915e20a5c10980a715520d64576911115de1a8434a8385055e3f12353cc7915e2317414b8213014e2aa4888838515de1a54353925d15910ca693d8ada852f0a5c17ccc7915e10a5e0538aa9070a2b0c10980a715520be43dd913d221e0e1c18b8ac902ee0b0441c883b105a208414b80ab23a62ad217cc2f915da2b0c5778329007e2b22194caef18ba084c0538aa9070e0efc8a5831715d607fc3b5838722962bac57780a715520ca44568c6512090ca692e8ab51586448c414832898cb2f3caa64c5d814e2aa42958c5d0f822baa62ec5230a5647bc57542f98f7e47b418b83591586029c5548387159205dc1608839107620b4410829718ba2ad214bc22305ee0be40e88771052d317631e80c5054e1efc33691df222d029e0538aef11d31eec69c481d8afa162435240a78726452c107839324fa2bb440e8a3911d22ad41df913d228a0e941578781014e1b145788945128e1a8434a83491f8a0dec5648179212642540dc82c5256e0eca40ec20f072649f457686c5228a2bc440e925d15920aec350869506f63f12625c37b007d2076107839324fa2bb455a82b50c622bac69c877d0916173440e93f118022b0c29184db02e24bc49c44c39856e0cec87f4c378576088c05a863111c649240764c3189c628e45618ab50916) (ReplayFast.packedGroup 6 0x10a47689313085246842058a8d014e2cac09284c495b3143428b8456898b3bfc0718e648853011c2e391372706086c2508407081610341e980d500c24d0c84e80c5013202ac8e98d6f291a03ec10a84c5004a3be4134878b0efe1e1c31e8647011620bc6b086ff0852189c56c93130496355e5958ba717ea51145fe4ad9905e3c6410d85c71ac2427456c831706224b74a674ad9905e3c6456c8eaf1aae412c83f912d05c640926abc6591f0a3a746ab90769d5f0ae421c954695b32b647318ef11aae3aba56cc6591cce3ac46ab8ef4898b4d0c055948d23a6011c10d93830b8e44dc84e84a10816407c262882f08fe2b6433286bd0d06569418886ef06992b6620584c5105e118484e84a12686407c900827700c2031405580fb042a52346b791d307a6011c10d93830b8e44dc04c80d5080e103456c90731d9e42241a690a91a960ba483850a98572529a844c705225a2bda767d0db286e3b3a839d1cd24821df43bd8f5f85921a3a56cc40b213a13142509343203e01840629231015603ec10a948d1ade474c1e9804704364e0c2e39137013210340968b970436047c17f82c90e0a49042cc8b1b0c460ae465694a715b20ccc77044c589424d0c062801b015603ec10a81f723a60f4c023821b0b8e10341f284950c7204747af83f508fe358430f8055289e13127afc21b09424d0c84e8b97081646d43618f5ea03f4d0c10d84a1172e102c3c58647236a3d7e31284a8813305d410681f501f602648514f198a12150a5cbc5ef0bea4802289cd2d0699128602383d31ebe3c6428980610942407a59dc47f105d128659d8513094203fc2e3912d060a2e5c08f80ab1add2e5e07f84a10b8e46141838047226e3c6428980c507563d7c206840b07a6046c10980f3041a0d34818920124620a1c1358b97073540c614d8280972f3d3c5eb4429804a10a40954b3b9e32144c914812c8a27011c03190730a261034250802901fe3c1489682df20612c4ea5e8b3b16260e0c5cb4b3b86ea2cea289cf190942101c02380ff0b8e0c148c29137060e4224031800b001a009c1d5925d050e0a041c983b907760a64aad879703ea061c289845ea113103484450958bfe142421f50898cd23b42839c4a1081a03fc89691a1049e3c0e81382df1e0541ae38e94caa0cb1ac409e9447247940be692901b823a436a250c40b09420fd407f882f213a437c08e93431ebe406c850501faa22009280dc04707a6099c140802729a13c669a180fe8943128407f4d2f88fe4d0a250c5c7094210342058f19049619a41278d2e9e3346d423084a1081a101c334824b277a4c4c2ab93bd049e4104ad7904c97131d6422f480b8f72531a262cbe7174e2bb45fa832f09891286206840b094219a4405802900c22e246e3824b2779371e51f82b715a92e263348ed120fa3c649de480b81fe42749a1840d08161c14110814f1eb2011c03180c524022e24106880b1b8d2e2607f9343008e018c0628b891ebf086c07f4b89881610347ac8f5f01fe171c5c44f61828a36ba5c4c047226e10342058f5922be12849a1909d2b921ebc9188f6109421034334839b17123b427b0c40d08163d648af95c90f5e011c1e98061004a202c1cd80f3050d3d7e20383d30016006c07f85c7268623ec43b93dd21793d663c5877f0e0d3d3e34c869b0b313cf61c9916a894303fc205840d213a128479ac7bb18051286250840b226610343348f3d1e6a4c4c7a6c24b28e13cd6014840d1e6a4ef279ec04700c512861d283d300c2084c8f6877d0efe1e0407f821b2686427406291d3240221dca1884a09e6b0b9c7824f1982aa3c1277bcef705760ae453b4ef795460adc5dd4ed1951a0adc5d34ecfa0ca4174754cdb50921131609e84df02be43c42624b89857236e458e8b0f070a2e226e3c4a101f536e6839906a98d31adc361834890bf150c22f46098f6a4eda2e1c5c30d6e1002250c21d008e0f4c0138c6881ff08dc07f43518802161c21f40ff849e10346b284071b1203fc6e08f5507b6195c42a90e321ce3c6410e83511e8e18242f38d7b011217842bc885310fe21444438c3b0816011c1e98dc71d5200a431c802510be018c7ac8101021e04342508db909ee4a9a6e3c08905e20b7c7b18f350d060d6c16990a102023d6413a84a11cda13dc07193c9087d370612782371ec136e66dc8349069a34941098cc5080136e66d78401198a084c1a18db38d720c526d7c6b709a936a6a9d8b49055e2e9a6cdcd9b055a0aac5374d9b96920adc52b485f822200a410f804707a6156c03181ab0366217a211cc430a8503fe20684071b123d5420595c5049e08dc6b280ff1e3208742068d9b06a3000c02383d305d60bb416d8ea91ec63cd4014941721320444031855b0602517207fc3db10a621fc42d87e310a242cc11b824f1b3e39b42258d7b01fe456415782ad092615647af835104f63d1a1a8c35105da3cd42118f629b3f038c9c84d9b84ee3d1a6c4c24f046e3d326bdc24f046e3d3a675c58f19d535d60f582a689530f4c1fd814509aa12a42cc4d738f6219b26b2c24f1e79358634086649abf0a1c03e827e9abb029c5674d5780d20bea6a7d343213a478c86f91b49a97412432c90529a93428486f4d4589c204f4a2384c69a87137419f813d28ca131a6a0d48300c534f606282a69797031c5e54d2f8f8e)) (q (ReplayFast.packedGroup 6 0x83c8ae925d078a1eec928843d12a208244f187d70742267a3ebc64b0412278c89f88af11860e844d2898913421c441bd916e87430c5c2ca85830b22162c1e983d7253e25244ad94ff12ad0b560da9145126d06d60da914512d906d62ca802324ba0b4c8ae852312460b5481283d307ae4a7c10081b512c6270c4d889bf24a21a5409e86ad00b60ccca1589b6836b16542c1802324ba0b4c8ae852312460b54812869f231a06d44bd8a2b12620e4c1bd8e4505c2385a0dac5950b06008c92e82d322ba148c49182d5204a1a7c008918d07a60f5c94f81b5025e0e820dac3370a460dec388879b0d2a45bc47f88ed036a538c4b741b587263a4c0da8cb485ab257c4d28989041e494469c8393087a0dec1df899b0f76278c18b89a109c63c4a01fc9c90332248c291915d0b2a008c00883d307ae06240fd8df724ba00fc16a82d302520e8472b898d1312153405b837b024a0e7c0b48711032e1fec40187d7120204d409e916f132a268435b84d89caf165401182d30b0640948c6869f00b600440c480230252165416993fc874316542c189a5204a463434f95bc85ab00fc92e892322ba008c2ca82f505aa06241d089e723de270a1d0c9af03f6148ca6c403f9246457401f80b7128500fe92e89230a4600fc49e918d127e05a44ad837d0e2207ec0c485950046160c00882d3025240944ab869f0f361a549fe81c901ba33ca01fd15d0742497401f8169127d0e862a68942807f49741d081fb12b624fc1be803f03ae20f491e403f8b2a160c2c8858b07a60f5c09a81411292136435b803f12ad37de4e495b5139249740cc853b1246148c8ae853713ea276405b80a713de27ec4d790f121d605ac3d4839f121506660cc8922900313cc62b4199939220040cc4dbf9b7e28743d48a229b7f1e8c3d28a1a944f312c49e4a179bee395c39b952292e3289c4e189e7142e28ac4ad89a50c5e1e8c1cf81730a9a02dc38a820124dd2006058839320fd06664e4915d2152023492e8dbf267e48ac40081991406165400c85830b161ed431394c5052e0e541e287870ec60774153823306821a8a0ccc9712b6a0662400d1f904ea47f20ccc1fb100206644db89ab13760aec983480183f6200488d87e7115e24144ef8a1b016e0aec075523d85823642915c3d107aa115430f89e3143612244ef49e3890e122c4f14dbfa2ba25a485483d107aa115404686030c3e4cfc4bc8977057636fa8fec3d507ae4b8c28c81e50f0e42f28fcc3d507ae4b8c28c81d90ef60f12738ce8305c239c28f7c54d058225fc011801112b604a409d8125063a522c75a51e98f6a0e2ca44917a92e325c4294852b142125c64bb852512e1476e4b6852b13e947563138454a39b13c48d5c6b728ed46a60468458a33f13cc630516b86fa4d6a61ec3d507ae1c6c61e515d8c8e0f4c1ea80d1090544de2ee841aa22f18ec23d5077a0ee25b26e6c20b06ee3732844c3d307aa02d405b9088a1d7138c26f90eb13fe1adc4f550f187a60f5c09d813d211543ae26d84df28ee27aa3b2c0d10ec9424e84991baa1530f441ea8456a117264494f89eaa11327643b28982a0ef008c00880b120ed41fe011801120ef04bc0e05073a826428408c8132a0970d041e0502586821ae418881db222117462be85890ba246aa0eac5dd09e2075280fd09d25c13bde82882e520d91d463cb85151ded1d1e3a887470f2d405622390ba9f0b084c8884eff840a082c56a4ef7ab7612ca76bc1ff0a4e46a274ec37726b539b6043843e86c317f41b082729a9708dc1278e6c996f0854ab04c0387a60fec9d48dae8be31a9437f44298bde17c43cb40ff885203fa5ecc4e302760cac9904acf80f250fa46cc0270c4702ac0314615870a20da262c3fb09431b0ca5444298942102c206804707a6086c9c185c708524d0c84e9137159e236426286230c2a535465b86bd2b0e0d3477b8bd9236a191c8f1879704ee1ecc3a581711da23e146a54bd99d3a436a262c40d26862b3c46c80470852018c01391a10942171c89b909d2706102c89991450f6a300c5ec8ed7289e131276bc7b50eae1d04ae883070f2e0a6c13e4bd98f6a0bfc1ca83c0959f2b3c30f84a0959f2b3c21491a10942102c2068bd9105e39942e3821b07a63b44a27868d1de93abe15d82b9146939962d08aee980b3c341708ed697b32b3c8da840b105e011c2148063004e468484e93432266497485090df06821a847578bd91cca4c4c1c98ced259a41c25ecc42923421034a274acf89424d0c8f1827701a2191c918847f008e10a40318027001a46842e393830442086c20683d3242e111c77a81c1159e504c350887d2afe1eec3778ed11862422c32c8c0529ba1494295848b14952b3e023842900c600349a1921717b2468401384a108fe111c0e0818707ea102c068909d081a3bfc5678705068255fc10c4acf808e10a4031840b2342009c0e0840d159e44cc75784c502e23e146a5912d289d3e1617482e520e12b3e1a68ef71da230c48758cad159e0cdc80a4eff808e171c89b909d270607d4182830920253bd631286170b312f66023842917b13bc615c8a6e9d9f0e6c13e4eb1a2ce16642fa90bc9d5f011c0318027081a4d0cadb840b226612848d08eaf098a0aec5474eafa68656dc5fd8393041e0efc0e0912d26da513a74ed4750d513996250861f098b) (q (ReplayFast.packedGroup 6 0x16435789af1406310c3cd89ef0e1e1f3c4fa88f313b2121c1aa89230a8625ba479d15d05060e8c4c1435587aa0f44243848512460d544fd47cf9406016417bc2f712da0f5c1ea801f135e310c4f7816b0a521c3c4ff879b0d5e223c1e883d3128e43c40fc87cf13b223cc4c1803f07060cf4993926527b523ce1d1898c8f9f07e487883d307aa457423e898301660e8c48545618f4a158236ac71d071e466a235c33b0f9d007e00f82f70daa25b200fc01f13fe23cc62589908507223c8ae846b0506260c49189fb2b1618c48cb48f387a60f5c94f888f09ea0bd200fc01f14051b5600f8a0303120f541eb86d50a46476c29489ef25c614640ec877b0ae11b564a386af06fa27fc3cd871102d20e7c0fc90f10daa260c47989d9121611ac05a89229217223c1e983d507ae242c4fa8c6718a211ec502862922e923ce2a6898c8dab43c40fc89ff111e457401f89d9067a46bc4f3854d13ea212c0eb86d5144522f64ec846b124522be2e69326803f30f400f46af93fe0f4c1eb86ae803f007c0dac3d107aa14ec8ea401f911e270c00f82f5036a187450889ff07a60f5c45789c91042231c0ed84f50f161362457c7a5111e249c14189db292e22e44268c38836b18740da401f938627d430d834f13fe223c00f859107a20f543d288f312da37c429388af2236116404691fb117a0dc401f827304fd23ce30d83d107aa23ca4e1c9fb13de27d46df89e3124611ac4e1862f13b1270e6df89e3124627fc1e983d71cae12144e186af8d5a1abc84549c38e2a15241cf888f1022475c456896d29ae270a72bc46b13b1278e38a8549073e27fc447958b115a395c35689e29caf223cac588ad0a9227fc1e983d713d64a7c4c886af13c72044317863113c627626fbc1252a3d37c63d2894a99773ab41708eb294570e244bc4a2787020cc44274a21827a32ea502c54b0a9228124f3c33d281d26fe3de866a931b18d49da488f937e136c1e983d7131a134c0ed888f28ee1df42b78a2712a1270e8a289c88ffb18bc3fe498d93d6223c26d898d0d26270a4c6c98d128d223e4e18a2113fe223c4f389ea911f136c8d583d328ee1e2c3be8a2b07a2114c20b866b111d35062758897912e0f6a64fc0b32111305e1438281070e09ca5cac2bd056a00fc49c4a2b938628ac4f389ff1443136c51049bb87a20f4c9a889ba945727ac1e984db07ae134c1e88419291a4632513d0eb13e9288e05b89229443520c4b14a1d8f7646ea507c05b186d279e270894693c745744c149c393ea26fe87589469377463420c49b782d64bf24d8c23b046e38024d5c24d046e379a4d2c1fd02d6065a4d0c70f0f421cea4c6c4e113fd262612582391e5125fe35c830e92f700fc4c1486988c60f6c43493ba92f305e41b344a38a961524251497185da0bac78649698f7644f24abc1d90a410bd617a8969073216542c186a506e2544c02a8a03128e255c1c990f1062e491c4e4496985ea0dc42ca80230b06004409889690d4a25b44ab8317128e16542c186a51406544c00c8011024a4fe478689f51a8256fa4b4c3d105ea0f544b487570eb211524b4c011004604c42ca896d128e0e3c09282d31809255e2ca802307a20f544b482e905ae40b483c907505a60f6c1a7835b10a2255c7c149698b2a008c1e883d512e240fc16983db069e0d6c42890b312d125c6870901092d341148ac8f7c85eb0f4417a905d07b62154871896907aa41842ca85830d4a1cac861862720dd25a6011801120e20bc40978eea85eb0bd44b882ed05b60bac4b483db10aa438c4bc82eb05da16540118583002204c43528f0c92f3008c00883d50e5604c47868efb0eaa430c7854977a266150a4b8c3d107aa258c4b7c0ab08ad25a61e88011203a156c7794963a31a544a4afc48b24c50bd617a82ed05d61654011858300221504352812f1e190bd61e883d505e9256e3dd83c092af42cc8ac41078a4a041a49fc2e11ff924de11b8df092631e143bd870291e7150422a48379aca4fa2235c3d307aa2e1a1acc25f05090d56054861f08b10bde1e883d50a7a0bd6058845685070f4c1ea9116833302ac13e403f807e066417a89c922ba008c00883d307ae084c92e812908d60d648a583c5077e1eec18b828312d225ec49b897f12f225dc24282f70d2a081494f918312dd0a0e10983c50efe480412f85950b061eec34f914b24ba0d541418a21143a4fdc4a84355870a0de44e14283a4ba0a0c4e189bf106e24fa141c213018a0d541418a2a88d7084c00c858b08d64444119916904ea474a235c9ff0022008c094896d050756fc2ca85830d3e49744d7859500464974169828308d6289c4ad446b824a3b6c1608990850705a41cf859500464974169915d07a60f541eb929f19aa0a0c19b81f9024a3bf464f893113ce283c479846b25a124c609281f9066e1e6c81089ea85ef258c4bf8c4b12bd0bd6313803f036b0f441ea950c833348a401fc9c9033200fc0da95b512da0bd4491852322ba0f541eb853d24ba3cf48a28d39062e1dec3bf87bb278225c48ae8931144628744df8b95227e0dec17b4931989624fc4dd89ab136e122478848ff8712424a3fdccbd19690e86100805b182d0b563d182d4836b00fc4e481b503310b5605b84890c5e0aec2e691dc836b248c29181b505aa24dc79e839307411f5e18382328743) (ReplayFast.packedGroup 6 0x241499c85230742023472680eb0c061fa450b88df12310e8605980b5055e18c410e82850c06197446f87e90742253449a8943841e4a3249ec6032ad524e6299933e9253287c494821f043a0dec1c289b5145625ca494c929002e086c0078283127a24e40318dea927b016c4a749398166005c0078223047208ec4cc8063125f16142c689251c3e0d042ef492b84763812141c21d0505249e2e6865e924b086c70749238efe077488749198b96197a48ac0b1176105060978cde8167260410d821d21a226040a0946d0166246448a892d090e278248cc21f13024d7c3c3821d04360a840f2836f0f164c04a36800f238a445448c82bb1236245c16089aa9233087c49689b9133a24644a940b3930251b4059821b043a003c50c8929057624548e29114923f27344a084df13952466160805b1c31245605989810282246448a8928923302cc4c08141091612244ee4915890a247a470d51711c24fba419c9f112d6149c4f647ed8a6610fa38ac017001e018a358c2070ff919561bb957289870ce4acb414181a2191c41940b393024d7c3bf91b713024d7c10d821d054207743bf8571130251b49af821b25c2087486882a10166077410f81e50f0e0dbc3bf86290a464324910853309da275c4908915011a27a44c0935f04360874150821f03ca1e1c1b789ad0a9a26049af821b043a434415080b30f164c04314839f123225f451289a3142a07ec0b4848909861ac40a087150fda19548ba4919873e15344c0935f0f164c0410e821b054202cc31490d10e2227b44fb896b131e05cc3ce81fb25b524564f4896b135a2ec430189f7098728040b4839f03f61534388879d22d6240447c887903ae20442618c5a92270494485c05b02b922b62ee91068ddb048417186ec915702c4a77488f8b2e161435248318a522682414c21f043a0e344bc481f872a1f3e10e862704fd1b5e187830d0efa1b5a0ccc21d03311cf6100805b02b11bb610f8cb48d6b3d2411d8e4485eb061417a46af858a0dba2cac4df1441164637086ed0f2d162e3c5877f0dfd160e7f882f11d8115ee0ee81e5088211140dd43d78d6a17221ead0911f890f4e2bd91ac87a33a44833818f1dd10bf60ff81fd03f629ca17ac21f043a1c9c1b7425b8f6e33820dac52b0e79057e1c0837f165d02fe76882bb1de100fe0a881551c15008e65883ae803f1eac9f940199d5e371a008c88f05ea007c27989f500460f4400883d3025e006405f841b00aa00fc4a340bf911e0bd405f801f0de21bf49ac401980320f4c1ea84850916248c5c389d8807f00643d480bf111e43c492740198d5e22b43e7803f13f6007c00c858b046602fc44783d307aa06d42ee815f1ae2096c6bd95391322251c4f589d9040a118c832415f803e177400c858b04664634707403f8f9e22b435780bf111e0bf40da815f007e272412d83d71232249448a89130282088c41843d7803e17743db80190b1608cc2ca802307a200441e983d51ae247b420b82d10dea54e409789911306276466a822308c63c9212dc3d704b624aa1ebc01f09e626ea12dc01f290627d20afc1b50032162c119801f07a6096c6b890cb29060f5c4cd89850446057a1ebc0bf111e082c87f88470fee20b41eb8995244624f21ebc0bf0b2a160c2c8858b07ae2524a4d893887af02fc447929084b7007c2ee83d107a6096a0afc0bf003e223c1e983d713be348c40f87f7105a4ccc50386b709b2254409a820302bd0bf63e7892f0d5e267c45680bf003e223c0da94831416255450d86b102824c843f987f71052211c45582fc8f9f03548c687ce9157088c4c388ab007d1f3e3e7890b003e223ca8984f3036a22b405f8a0b1436255435881412b2a4c8401f87f3130e20a4ac2490b803e1abc1e883d3226e267a479cdf905c2379a456c0550f9e27ea357c6af003e22b402a95130dfa0f441e9841a917b1edc9bf48ad803e1abc456918d29060d044e480bf111e251c4fd90f113ea080c69687ad2642260c3fb82ab255d22b600f86af2a261bd437e8e0f05fe008c008812f27f91abe4fd801f1a5a17748d888368507187c13f40bf803e0a0c05f84f312c502fe141801f07a20f4c05f85dd04b7463420d40bf817e223c4a8891312aa562c2458209172a1ea44599263118a24e48ae89430d5e18bc12d4283865a0c5c14189c88f9f007c1e883d3226d06d68e6801e817f007c05f83170b2a008c19789c90f76443c0ed82d30fde06d2357c0b7090e472ca4b45619852303205fc32f017d0e46279934486ab0e740b58d0e863b1ae418942f78f3e158a141d593003d06d618e8990817f0c5c00f89c90f760e1c1e0401f817e25b400f80bf05060e442a09076803f007c4d740bf803e26bc1eb83d5188602fc4ff8947067a0e740c481b50f4a223c4f790f105ee528c4588c9f0fee248c9908055076502fe1eb83d5188627fc0da87a5128e223c01f87cf13de43c44c194a3016a02fc45e41b5836a27d217bc1b513fe223c4f7896d1be227d20dac1b50507007c4ff83d507ae1abc4d78a0318861e6c4f785490e1e1f3c1aa89d905060bdc4fa435594060f5c1ea801f135e310c4f7854905ee1f3c50183d707aa007c4d78c4313de1c3c2a489ff0f361abc1aa888f13ea14942b088ad1172213440886351306289c01f47cf873a0e8c4bd4355803e27fc1e883d507ae)))) (q (q (ReplayFast.packedGroup 6 0x446754639802218e22d5c0110b551c8e008872290d70044435476980221da24d7c0112af105d60088174935b0044ac7471780221c5a2ebc0110bad26ae00895a29353004492249a78022572a4d1c0112add26860089240933f0044949499b802231d24cbc0111a3126560088d5a93270044681499180223be2061c0110185263e0089166931b004474a498b80224ada051c011014523ee00888fa930f00448d34909802224224c2c0112271260e0089124838700440e14981802244624bec011218125ee00890a292f300448524025802200922ccc0110b3125be32b93d492db35bc04549658e6218324b0c955043e258411e89639f320b84803496192aa257610d821f1e360b847984955843620dc2cb85850d46003c00b821b1c1e018c059821f00421bd4a4195c5025e2554111898f13e2251469284df13d1256616f8f9892ab087c10d89539e360b7c74f48db8a66236a456c7b711592546190894c92770c6c199893a929b24ec4c984df133125261fa8a7e85eb0bd422c49478a3a29fa4a0c5dd0d6e13c49e9493d8f0e19b249ac21f043636ca3b6c1ff0ed919563d0865490630e0c4184933818e405243ecc3b10f924be11b8c288ee7082c3b9492989e2567203ec07d210519762cb865c8d5f05f435749258f76412a344c68917691dd610587749237081ca8e481b8a9e206a277c4ef18e505fe0bf95808d671accac349198f5a2ef202cc0591911244602c8cdc921b016469f490580b230b2480c0591b1523e602c8d869197016468248af80b23302455c05918b120f602c8d8e905301646b5481980b235fa3fec0591b251f4e02c8d528f9f01646c1479d80220a2405991b28edb1e7c787473f87324a0a368c3170da10676101819c8e1b087ca5846ed870a4fe232ec6bd1219196e1b98b1c8743186ca7b4053819e014a1a9d1e3225d0bd622f8539087d0b062ee92ac852b35bc9a5428b818e42ea142c2231bc90a0e02d80e684cb02cc15582af13a108963d9927081d71f3c07541b58a524bf20b2c0591a6503ae075828302ca08944ea89a706f603ac21080b3043606d415782ad13a224745e589c5046e09346f580ff1e82118c7a1422582ca0a0c05982ab01d653bc0da80b112c106d610e827f29de086c78f8f692a6e08ec2f680751c0a11442068fbb1f6a07147db419997022734102894082cb0a0c0758165033203ac0da8353043a53bc13f844b1f7106d64558960833322ac4b24165850603ac059818912c20b0414581b5039a05a40b38165134e24444da83a1055614ac4258843108a200c89188c303321db438682950526089413287d3103106663d080b3043e08740cc873b0c060a14046819b024232f20dac0eb050606244b082c1051606d441e884b12020e844d389cd0e2236443cf852b05c21cea0dac0eb050606244b082c10516200c17a8835108623e40da83a186a635da0dac21d134e2734388879f1b7624f40da42f5900603ac141818912c20b04145821d05ea2734a838dba85eb200c10f821d06a635dc42288c305ea26d42958dbb15f6023409082850c0632f439f42f586a635dc42288c305ea36421a9c2ab01650bd638887a105c20bd439c428b858203ac141818912c202cc1a983a12a5e180c14585290cb626cc4d389b918ce07f41558631295626a43fe85cd12362a5c4de428b8166086c10e8f451f020a2c7df465b938e1c4430180b30f420aac6bb8843108a20d44618d9105c21ce21d0c21d2a5e114c13e43678f3a0e821a9c0eb031225844d680eb138e02cc15581fd02d2086c6bb884b1086200c41a8d9106a6148c9ab871529de02340ca95230bba232c37643539aee211446187a102d2087474e893d18f50b060758283031225844e082c1016603ac4ea82ab043a09fc7df84471f710b060b480eb13aa07f405982ab043e086c29182c113463494506835306ce287c29391ff142a212c32d89e51b6204f44ac465b8862417c2ac823b047a418471b841520c50d9e07589d503fa196c4f280eb13aa087c00b821b001e0d9c0ed81dd042a0c54031877d0f16548c2b584090901196e10f821b1a4a28340fe80b305560e8c1b381db042a0c344998959062e367402d813d19310d9e10f821b1a4a283405982890b1a15c42b6877d0f721ef426d81471452289418b86ad115d0d4e10d80eb13aa02cc1558f1e858303ac4ea80b30556086cab4428385820a0c4d1821f043a0d9c0bc897d0166088c07589d50556086c1bf8f1e8583087c10e836702f203ac1608353070225921a9c38505810bd610e8cf0858303ac05982c104460d4a160c21f043a0d9c0bc83690e160a0c17a80b31316265c4ae82ab03fa14a4160435384360a0c075831b06863cda160c353127a495a0ccc2ab03fa495a075c19901d50a0e10f821b043a0da41b38785287903ae059821f0436452c494828301d624cc512820909161ea4931958b12b2016c26f8c37141a34944d140eb8e2a0a0c8a5892901d624b432d8a1305ea26e410f895300b60ccc1bd8e17125e0b044ce465b841202cc05a8547043e161410d858d124a177c4a9805b0666196c6f4897f0446267232dc9530b1a16142ef80b30746087c010800f221a0d049fe899d024204a409d87d9105205cc4dc43a18cb64bea075d14b12521c5449080b3055e18c43cf821b016a08242459263227e) (q (ReplayFast.packedGroup 6 0x31bc11d8c1c8a0f30d460f8c33097f12e481b44bd996608ec61a43ed85c20bb467d42fb81be0bea1e1c5510aa60f9c9ef894f1919082e5288a4b0a4a29320a8c4bf02a2204a0b9c54f0aa6013a0a8c96b097e16742a2815104160544110850702e6148c3c881f30f02153c0f0855108aa507c154910f2a8e36a41968cca841712fc25e81730f02153c0f085510eae0f0caa3832d046e332a0a8c4bf097a153c2a8817310661e543c4878103c2054444d83ed04161c4c3ab8613078626e4aa389d9065a32a2389c5070a461e440f9878103c2117c22a941f0e26161c88790bd1b52489c651420b897a0fb43c8820a92d712f43c0861b0f2219aa1f6c4bf0b3a141c25e8523255a16242c783ed0bbd054625f859d02a2151461283331389054625f817303e607bc0f081e911360544378812d138a26741998d2082a3226c25f859d02e61e543c481ef0f021e340a8930b062225ac4ec9087046525ae1288ca882a312fc0f981ef0a9e154c0f081e908ce27140278c8f02a2348244dc4bf0b3a151637986a3097e141c25e85230b12163c88683ed8c360fb2283c96b03de141c0f085451136271425f85a503e607a44ce8c35191e054469086f3261630aa4cec54f0aa6013c379899d18fa055c60e499d82a60554612496b8a8a0f7c28389c5097a05cc3c88d7312d626746c2496b913627140a9896b185d27160b99402933b153c2aa812528a62ca42428b1e92d705cc2a78559283224760928b28913712fc2098813800608f40a748098c9e50da319c91d178515160b9812c8a0f461c25f8411081e053c11086f51be90fb61f6845e897f1e043c48523281212f60b9942302e6153c2a884bd27b22ca225ec54f0aa218ca24cc4871731119e3789186873f1bf427a420b8c361de20b9c99d0a46153c2a981e103d215440b98bed17c602c41c9839903762e8c5f9812104160cb4a3488470fee16545744173933a0dc4291854f03c207a40b9839f08ce02c41c981bb175612641978af089332eac2a98beb0242213c42387f70b2a2bc2233c39913390e7e1cc8bf882e726741b885230a9e154c0f081e90a8a155439585250e1e2f0c5f280b125e20e4c0dd8b8d174a04849f2839f02e61e844e28ce716f2275c11091b513e212fc4b582ff13ca119c404803905c2272c24c44678972118c25e84671136141a25fc39f03de15143c68d1f0622204c15f8467097e4cb487d49f19a3a154c2aa91b527ca25ac6aa85530a9e2f9425c8d8093cb342425c8d0093af07bc2a7878d062a0afc87d883510864c5c575496b8242088417f896b029e00e463582e1189925ae4e3896b13971bcc35049c78dfa0d324e2c54f065e2baa4cec52303c207a45ce42b38566481a4b5c96b1b59266663e83df0dfa323a4b5c2e11a1525762d086a2929f0bc46d143e7929e0f9c650494f85e22a7a4a2c7b1255524b626f8485177d24860059130923b121c2448bf4922f009c95948d7840a049429592fe911f2ad42718b5c90f74d0c6a8453190f617742988ae309ba2b72298c4df0a6121ee5e68adf0bba2f6a12dc9c5028a134a00ec59d0de6303a007c01d002e003c031887b04b608ec4ae487b802e003c031888f049a21ea447c91d016521ee00e80eb043e008400793fd072604a2438d3bb10e243a2411c2f11d99207e38d935c901f1f849b841b582d606d238acf9105830b847f842b18f7246da12dc21f080105067d982e11f0d0076059801d04b60ab405982af12590076158801d12aa18ec2ee814085631c5444780eb0eb20b04059821f043616344aa85cb110a443436f957f12fe0ac44cc899d122e52941048631065a007a38ac81f111d19b6218845a8cbf1ea432f45858a52272a160c5970b0a0b0435185970b0a467c35243298f7242ec0ee83288583087c10d825b12aa221437986df061e0ac44ce891709162662158c0b304364b1212dc01d0c76096c0a0c0eb0b2e16148ab880f0d3d00762cb8823124227dc4f2801d0582255200ec1411242275c24380170562208c4fb801d129e087c007806300b6100697c8e00803b007499f89c6803b4964010800f0252165c10f80170b0a00742c9858d0a7614cc352843f0cda21ec38a89d708c6335420084ed2266271a43dca010d2a27f238ac21f1dfa0b7c81142b1904627dc38a892112d602cc158861f0042003c0988945024a165c10f8eb50cd20b5c1708eb72b7233ca411c141124212244eb47eb841202d415a87a90c6221ec43a88230fd6235c93049efa6f242d485749ed89c21ab419b929493d73b2c1708eb493d30494760491580aa445238ac61f1229050638a814093cf3e4416f8ec08e2b02cc0758715072a24764f282ab12391c5638a821b2229279615680b28cdb1ef42ee94430cd90506447821f0042003c0a049e38e3e12ac69349db8a7205ec4ed41718b3a1a92027c17117d1012e027804a93c3176c2ea859893bf1ea490549dd82ea06ea4edc20d2371276611091810b7a053a4eac0cf004927460549032939b1d64340942d22f5272e0b591d9281a503a07ec16b03fe03f24e4c59d0d021bcc35149c589a2354435d82d081ef4e941f8409d813a03da4e1c031194d27062de821b0b3a1bac86a95a5137b17f42cc45bf8b7e55ea4ddc683023d00460088eb08133004404c49b980223d3a4dac0111de9174600885d09367) (ReplayFast.packedGroup 6 0x8dc79c4a11932e19aa506c2f11dd1282e4b889e506ba281e77582f120e128162bb82d0940717ec21f4a01aa9e0eda4ffc7230a3d27f676189fb85be3e524fad0a124264f7a4f8c2eb05da3b2a4f2cc0505e20b7c81649d993b20b9c16b8ed493b33b7c16f900e93af0bac75b49c581f635bc08f80c2938315b42b581db26a926f60a1811e933b0eb458a839b1f3d060e00d818321ba14824ccd269220a56224c5d1930bea11624c2c7f1049a093c72d497d86b642824a7c04d009207d248bc4851479243e08e868d2645241e26b958324d9239626a8145025d226e068914090cf138c3d29435219e2f62409c08503e90e2635c9450837307f419793fe82f3083c0bc838903711fc680382551c251f7614d94be8f931adc27887068f2f0e9481286130aee26f2025c6c302964e248178025018606040fa40038006012a3cac00325651e4600189168f1b000c4e045bf800616fa2c8c0030b211e2600195c08f03000c5674429800610a23a8c0030ea11d1e00187468133000c04c46678006199a399c003218d133e00184ce8d0f000c6664079800601e2342c0032b7519de00195a48cdf000caaf4613800657222d9c0031a8d15de00186868aeb000c987455580064c5208dc0030235154e001898a8aa3000c95a454f8006462a2a2c003121d141e00188e4897b000c8c0442b8006241a212c00322690fce001898487db000c86a43e7800625f21efc0030cdd0f0e00190be873f000c3cb41f5800607d2123c31704a235b4a9341f385560ab453841ef93561c0a0f4c003033e19ba002c00501250786001821b0e821d2c30991810b3106f62c48685244e0c520b9c5750855054687684fc829f193c8734131808a4892093c38323e904062d9880c81fb1bc435040f782d63b5a02ec4190b76177a01ec5810bbd00ee2c7843e807316243514035871e150a003c3930699000e01d8151037a50a4001800705e2078426d8999230d000e00381e90a9e154c1cf814f0006093c67a400787da001c01c803d029e153c2a9878d0aaa017401a91b501fa013c45e941902a6151201ac14f0f123212003c14f007605440de800728520f0a003c039000e00d202ec14f188a0bc460e4035829e05ca003c03b02a206f4a148007007207bc01e80f70972053c0f483e7020203f4093846307de00d401b805c824f05440de812705e211046434127829e05440de84411af904060a78d4d05e2320a07ec551191503de1f283d9083101769e88506800f00ec0a881bd2852218c44c87d110ce1f743f8803909720f2c01e814f02a2153c2a9855507ce03dc6508c450206054c0938037000e127c24e8af515ba017427484250cee121c3d280fc81ef218c3e884b9007607a43c881f305e219cc60e83df093e040411d8c6f05fe0b3457290b6807300f401d81e9048e05440de8d0b0aee323c0db811126de04c4631800900724f4425e403d8f021ccc0a781e907da0f9c1e18ca107be0f3c339840d09ba3214637803d0b6603dc64183f307b503de1ef840d190a05440de844d0882326c6458c870bce118c07b43ed87da00ea3c0c03b02a206f4a148733191e053c1e183df09721034642473383de053c4a785770e6610343c084b90f130bc46b447818a9e154c2aa8bbf17ca15442428be70bba013a2a8c14f0aa11cce0a7857702e71e043c686ff02e515de0a782f11b5915461788d94829f204c01d8151037a47840f4403b8076204c01d859d03d2053c20a86f3048e153c2a9930b009e342a0a7c03b03d2091c0a881bd029e309c61182eb0d063074088936f183256e401c414f8aa2000c01d8249029d154601d824d0b3a07a437982472616331a01dc2470076345469d82eb194204446248c450076093467a403b85da091c67d82f118fe0444624803a89bb01149e8403b85da091c67d81e900760bfc2a8403b807607a2234c111280907be24a93e327ca0f0a0f4c1e103d234ac0f782ed1a2d07be23481ef050207841238cf903d234ac1788c7d022205449b781bc88d307840a881bd03d234ac178857718f907be0f081e91a560bc463e824719f20d6c03985890f1a07bc973831302221e44665824d184a00a40228991244d07a640981e1048e33e40f4859d0d0605440de86a50eb226720f4c59d03c2091c67c8683043e05440de87950f1207bc3c081e90f1a11a484c941706260db498586a513b209bc4dc424785b60b7c1234467947a28ec26e8a40848f0afc0f08151037a091c1f68c7d07be47841f343ed82a250a40de424787da078468b854f0aa61f2469b82470de6013a123cc7f02a206f401c8b2d189d07864e281e10006091c0a741e1938a1ccc23381e111351cce4e2859d062e05440de87950f1207bc3c081e90f1a1ccc234947f06220c4c341941713b24ae42cc41e182a206f44e293e3062e07bc2a9878d0aaa07844eb82e50e6611a469a8313097246d469849d7938a4f8c0f0823905ce154c2aa89d7236a323425c8c8483c30cb419983170f02154c0f0910f15a127164e289e513e2044462449f185d2094462249e585ae0ba468a49d785ce31ba4e2c2e705d23282399c31702a206f484c84690e6526764ce8c7d05ca31fa4cec2e705d6345a4b5c4b9097e4e1c65c489b85ce323a094c02902510fb61f68d3b05b63452419c2ff06911c4e2c392268aa332ac11d8c268a8b))) (q (ReplayFast.packedGroup 6 0x1a9e30f86a696332ce41c08b188d4f19a42ee86a69b0f0c44a3f897a8d4f02ac3534ca99952086c1864c8d9f76093c834496d804a030c4b646a78766187c6c3948d0d4e28a418a8d05191a0c426d9c28129f209ca353cd8501561a9a6d8c24b1c1536b61268e269b33102441746a79b321a9c30f8d87291a03e4514866906263414098894523ce48a45b24d998c3e361c17f90cb069a1efc109913d070e36641404da38cc2198c2de8ce0999b102c417433b86760ce45714bb7999a0ce419f8bb69773093c8264817902e414a58cc38516312ce659c837f17712c065d58385162d2bfe1cd80c322d926a6a3f89a895974e3c7674ac58d0a1352329caff15962b14580432b8ca60caa1b6c38f04e50b2e07582cb06d9046608c81f49b0f02ac6c383b29b3b4f0c94290e8847308e461d4d99a91a20fc335432186720c845614cc9999230ea6c3c61f2476477c6c385dd082a1034514948d0f6f135c02789888e031edc3804d9581fe105a6c9d007047a3cc2676cced1dd60b7c80b4d9197f22e341bb8ba491ab1e84a0888d4859709bc165836a8c03261c3004d8f81d6175c379919a810b021413949d193a2383411d8f2a895300842544d8b815653c2612c1f11ade30926c3c3491b0b177491d483b90760e7a2e8c7b70ba128960908a24981330241664d838f621d826c0cf43047638e2495c92b1e3d24be31e951a8ac31584497824d049637a26bfc21b0f0a2a4c2154d01935631f43a0839e999308dc664435f86be0b3a509ca13049634026bec94f0461354e6a98faa9ae328946688d6b847a3a7a6b4c5d90b31356e27a8543094e4a7a4e8c24d046e37ca4cac93729e905d66b7805f041a05d44e889950a72463ca9984169313262450b4d55a11e3e7c1738eb892ab25544dc4d53849a38aa6a6c677255935263c387609a8f533c0de84b29a7f01141eb4d3b8d060c5269bcd3704a609447204d37a072095470f4d359bb208ec7514c838f0a320a025c3a9009534ce9a384b10e4d34c6110822f097b30ec25e4d2b9a4a4d0c94f487b90f6349239cc7a10e72494c98b4d239ed23eec78f8fb700ea3ee2690c2c70685347e20585c7236a20bc2cc8d1d894a150a68cc22d058a00920bac0eb037e070401481748ed30fec1fe87689a2f496427a4d1583c6022c4bd409181220f6a4cac0eb089a2652687c6b927621c021b4c36d02fa28141b44d0b85e2401a4f1c44713c655f2083cba1174a35745d58107174534265aa8d23177d2bc65748aeb0a4a2bc2123c2472651089e11383da95af0ccc196833515ad341631e953e9a073b041738fa69a033c9c11c8fa699f73f3c1708f8a84c33c9479182611e2933e647a8e0699eb3d9c7d38f1d1f4a01d47d14cf3ab520f6a678c3db0b5a089a675c57d2381144621f851108bd0986231849104c24e2a65accb51fed17b6a35804e80eb17b403a8463216213f2670c3a90b322a4c2bb814699bb118c9dd826109213336a9a8ad299973f0412a8e04998f3f141718eb899833f141788eb8838b17b40e24ac598962b1265ec31119521df43c5909e996b3b147064cb385ce0ba47834cab84022932654ca93062127760ee89dc984b15dc6124ca783d643141534ca381fe35448ef49038a66240a650c45908be327e299941c99372a4c18a4c8f841e3662300c6010b312da66a8804e96c3358c2548d968e4b1c9439089e095732ae45b08b68991b231c1a64bbd8b7a253c5de46db8f461b6a645c7a50f36304a59ac41308b1157e2af852b0a4a2cd2644c78b0efe1c0a643d01b21bd32162dd95c2990718044354c7f8e420dba63dc78518f531f64d586fe98f7180454947278e4e4d22402c125100931d621a90ba927b1dec49e4c739a92436a1c4c7bb071131be27a841c98d708340dd4c638f0a0d7c18a4c5995260e7a627c78506be0c42626c04904652ed60098bb4988b018c0158416987b0d0c7ac4c398f5e184a61bc4bd046530d682a825a976b00245da483b90761afc2cc4b739aba2e8426f8ba486572dcc1958bb698672a242928a90985f29ec2428a8a985b1c8ca4c4c2b8a125072614c11b22f1309e78c8458984b1a1408f4a938d821af42cc44679526119a3b4c7230ed2147a611c5fb073d307e37186ef073d02960528024983b038c072810a8ea7514c05347498e921d4c1cf4c198dd21bec1cf432b86562b4a606c08101a50efe1df83c1180b077493c476d949e29ac54e876d15492fa65f48e908ebf03ac3d889a30ebd2fa607180dd1c711f5e2e287d697b713c41a94bd9844230ec2bb830b085216625e5c7af0ebd2ef6119817512f607d25dac015135d06763d6819c835f1e143bd8700834b06bc0d281f4973b1564aec4b95a0760bc476e42cb85961662506ca0d20d92e06127824d1c812dde4d583f2963b1d2c33b4af596ce138c55d4aef8cee1662572c21301f52b7617f938095a3524c4c94acf8f621a8254fc5770b311c3e0888024839305ac38781c8952f0104a264a7f8b4a2bba538ca39024a29223aec7af13021d72528c723140507c60ef81f101f5292e050845b148302241404a2b8e461462514c77d0f1619aa513c18703e90c8e5cf832316ed28961788cf294473cfc11b8fb292f325e42694a218cae259250fc43b0049286e324857694331e3c3c18702942f3eac11b8f3a942b0bb475c4a139f4e) (q (ReplayFast.packedGroup 6 0x1e2c76d4af588ce0aec57a4f37a6260aec15793349e67407c9884f2da686105a792c1f108be11645bf839f0a1e10fa751c26b1d4533c67d88fa11f4e3ebc7d1864f19e1262e2c3857f13153c8e64f82809aaf13d486f8cef253d287e65489bd143d194e7d88fa11f4e3ebc32983db0c9e21546798ea921c6155c230814f1ece17fca0e808908be0bd429b8d569d4f00ac0228ea700c53c867d88fa71f5e193c9894f1f88821dba3e3c7c72346285a78cc45f17aa03044814f159f623e9c3278fae9e2710345bf4f11a86e0ae45b94f0f85c23e42785c6b72b0651aca4689209e0f1e143bd86fe9dfb193caaa4ef39de64e3a778cef128cd3bee0618ae49df31e2c3c3868f13353bd687684649de7334ca0e4c2b88b230ac22f4ef19cae248403189af0f1649aa01ec58900792da626d8b6896e31a3c4da432186422dc41938d5c9ddb0f4c5354aab96e60ce455582531ffd34fe00780631a7e16624a8c91f126a2542383c7b9082e432436f89e103be10a2194c7b9008e10347ac87070ad6170c22383289dd3171c41b4ee7a8ce263c76dc9211cae26bca334eb18a86111c0bf896c9a031ebc680426d84da0092554cbd116e61dd4a2f4aa3965654e452795c494d72ca459284df1551293e594892d15511db67938fd11f2225ac7f346d197a20fa453783eb15151b3e7588fca8d9b1b443678faf0d9a3eca1beca4f0eda0df45354a5f95460abc15d8a5e96d7295420b85cb014e2dac6b1c2af16db0aec52b4b6b97ce23f45464b239ac646644da4867809e219a551caa5055a2db252ecb23149e121c59b4a5b9ea2294c52aca55055e0aec52e4a5596d60ab45514a5395ea0abc15d8a5514b6294c98e8a2e9db30abc15d8a55090a296a57aca8d055a2bd276bc99b09013b564c782a69da317349894ecf8a2a142c22b4ecd8ffe2642762c78b2ab652341894eb38a6615a48a984bc9d6308f47904eaf9a4a13d2756c837102e3a9ea46936511ee03145ea804e854b4d9c0229365018a0a92751c22b0b313a7654989a89d2b54e4749c5cd151e12245e34e919faa3cb47488fec998f331c7c44e919eea01d47f04e57801a4622726d3430b8e0d4a6f9d0071d8e0b8c7cc4df1880e2da26f5cdeb05d60b6c76c4deba0320b7c776495992b23b1a334cfb505b63e2a2a8c669034215424d0c6a7001e26a435e86c113424d3a6f3c2e705e2071437a89d69b8f0f6c42d953d0fc6362e9b8809500d63daa6bfc341240935ae1a488368c4351e427a455f8aae157a0f0c62103c10d560fe83548023300c0084cc98efa35fa568c66115a106f634681bc8fd7122c3f5409d818202724d9c57f13651c5e4d687169213300c4844239847233221afc68b06bd322e3d18c8a9a0b07fc87c4c99891247ca0bfc71f02fd31766c5800e980751b400744bd844212f25dac20119312dd6601958286ab15241aa4b4785722d1a5a5c6a7241913162628d50967b1b0c9c4466f8bde19ba4cfc21f133d2ae675b82f11f65275e7f2917727163de244dc867046e3ccc1708f5c88472dd42114869888e29444a3400b8c3e002a433cfd31ee23fa47ee80751e51130603584c08cd304a408785508ae70bc46b58ec6838b39cc7d08fa31f4e3d9c7d2806903890d2e86f822b28e90be617582ed1dcd0b2e4eb8f9e82fb05f4165400b8cd21a9c007800b128a341431b9297081a10542ee8a2910ce009c0318013008651ac1a5827f072a0be41a68abf18c2013c50b434b8d4e003c33485d9128a261c31b92970bba28a4ab182752726466c341831500fa47a41a58abf03b2285c2b9804e90cf0a04143838f18ba44c4a5f46539ce63e9c7d08fa31f6221a47d246019e5e3f5c25f8ff28a631a9c0078600801719a42ee8bb50692002c46386370f7e43343348415226634e45da889b026210342ee8a290d4e11c4887838703b6317426b8063002a421c16686531312119c2988a13055a121c55c46538d4e340c4c484670a62121c32983330fdb3adc16f8f8680172ed4334889b082610542ee86a70c960d2c55f800b0fda57a42248d9b1f423ec49ea8fa48fdb19a420a840d113604c45da85dd06962afc50b86a7001e002c0138a2900c6004ca3592a50fda119c2988a13056e0ab42438b4a8fdb19a420a85dd03db013c7d5400b8cd22ed444d8413082a0a0400587bd2bd24334335863708b202243f6400b8cd210542068413026217741a58abf142e172c02a86a71b8e002c23382b7055a2cf455c8ab310ce2d32005c6690826103420a8a290d4e135c26881e303b607ac0f687952282002c22c909508bd371e78e8fa11f463eac1ed885110ba40dc25b804e976b19a444d8131081a10542ec85dd14521a9c00783a91aa22ed43df88c72266261c9028dc704fe0a04a4083b9004e1e4403181e503d200549359413009e55146f2c2371d4e0bc47ae4dc78c6e0ea43538dbf24fa0a1c0ec807d058e4e4a6dfc387077231740428794976b19a444d85dd069a19a41d48131082617642e98a290d4e0c3c18981e303b61e443ca828129f231744c5c58f1315226e3348413081a1a9c31e931911362ed40318027050e0a04133826b00160bd41cd4dbb9f9e0bc475d49bf99664d62288c51108b11a9e91d861f0d4e0eca402c1f910091a9e20980ab0d4e4d5c3de90cd137e2f54060950d0a66341a59cc16925f9) (ReplayFast.packedGroup 6 0x2d165918d3f04e12c8e1948b2304e22d0420983e1145e474c91393650b121a8c7a682ff049e4214170902a957f1d249474a2f869a3d3247bcd5111ed09c60058329164603fc138841700c228bc01e8885291a11648bf85b90c4e4c0c55f8efb13120d2499d81111bc92afea46834d142e0c4c55f4a2f882e5234517845884e3002c13891a30b361162591cb2308262d14643cd3f2b892d161948b2308260f845a08b4523a6489c9b285890d463ff47fc8253102e0bfc1708f94968b3fe41a682531f552d066f88ea696470ca406a8b231f9239ec8e48fdc964711640058271081a0ca4a468a2fa2fe570c0274271865209c4ae284171646474c0238061009e084c6b5804b8096124610f8d2484e309c420b409180d604940484271808a086c194909d2686171c03091d308fe42b41a68ccd190e1aa4012896d04e242820a8cfe91f923f4c7ee8f2902a20f6a194c00b065228bc2484b0989423bc2248c4910056018c54b8045065203fc209800f0016571452c8f0b1eaa2aee6a58a3f01c6245a52cc02b00c6011469f44918652002c2488a2fa26602fa248c32901fe105c007800b1efa176c2ea845908ae3e2c3138617136a26ac24886f30dd64dac33f84d112ae3c444c449579a72443c4ab85428923003c7be832901fe105c2ed8459001617547c589b50c4e115c23985231cae02fc3dd8f811a7234747da846108fa4c440ee83c504ee0e1c166889b19be274c52f8db509220ab415d8b4115762c24a6d8b448923123c24882af14b2137c5174fb5801e116430b89ab08ae189c05f87bb0e0634e41d289b50a861c8c212949324ba0b3466f89e514fb029c51fca37057650da51bca7d1515245e51f8917146d29f626f8a7c9f674974a494d1d9a3a14d27c5c459065203fc20b8f7d001e002c8ef8f81017d3e0e23e847b262207740f5883e9aff1eec35c8d7e9f031ae43dd8341204a3d24381868313c13df619480ff082e003c0058055007a11642cd917f132611cc8d185b908f6189c7be8d5109ae0d240f58ed514aa294c4c44f7d807a4c0c2cd91a3009e37926dfcdb306291e0ea7c82d28653003c19484130056018c0228783226636fcab087b903be3da42d28c6118be1a944d586830cee49ac61e4dbfa2662c8e1a688368f070ca40158063008a104c72b95c5164634fc1f084730f0612844a9478380c6011441b800f1cae24842c589af1efa31f43c18dbe9efb0a042398063008a395c2c7826f05a6254e4a989589b7f0a1c1408921001e26ac6df8db324d60d0a69fc4131be235aa591c329080e00ac007800b1242395c2098063008601140208a9716463c2c2d195c5089a11cc41b86270c2e26ac69f86a50dde1624341926b06860e9469c83e7054209dc7764d3f801e248472b8329080e104c01580630086011459185a30c2e26ac41b84730b1631f44d78d3f0f760d0c9358d2104e63dc67488573847a15cc7984b23801e2c8c6a0c04f2b890ca619484588e0f1fdc39e44ef8bfa17e460f44a1a9f2504a194c00f001612848998329082e166c23984ef2ac217543dc81db03ba077c23e8d410e0e1b7c379858f0d060f9c65491df054209dc19082ca9a8355840ef81f710161ee4362859b0b9644cc2ab8603001e551430b89b513564d1418b8dbb07b635044f5885109ba15dc42e86291ee2369c7604f71995a517ca2944ef8b3644cc01e86a31ed50ca62509133008e103403180291ee23dd4ab087b903b615ac9b5875509de0ca437183432762162434190ad1a5e0c527bad36d08ad3dc67b48f6b869a2b5c55c4f69a8861ee43828f071887184c1a144a18942105c2398c431d82189c17882e705be3fc47d3801d1f2132061788ff098871284005841708e6189c6218c810de637cc7aec1c51e8f09dc1654df3865a0ccc6ae4c818942105c007800b1242395c22b84730c2e189c62189e10b3626ac2ea85cb0c0655146dd83db13d62144a3a868b10ba42d42688c810df213746d38deb04ee4eac2128df30c8e52fc2118d209be718a418b94931552099c1a082cc9bd70bc44eb4da79d7a3afc27e8e9e9903551455c8703065a1eec5b94c438b3600f4a3e930308f65514541804f1aa20d2419a8ab88d9b122c53d44a1808e103403180291e8e1b3402380630052103422b8e571242003c00586250c4e185c250846108fe0fdc9a189b519021a0c36783db10a242cc85a8c43069e09cc4a98df31fc1320623f93430e0a162c78389eb18fa42eca3a87bb1b763204690854304e62d4e0c48dc68943003c31286171356189c22b8b5326d620bc7a886ef2762162433f86ab094213541a181e31a724f9a621cc4304ee254c6f54b199632122c24294c914d9310e6218953847a254a621cfe122b23dd25a9c4570e0a3c1caa289eb18fa0c5c89687bb0d9e54f41a183db098a216c85687e30b1250dc2588b7305a6310c2a181892a164dc404b8da7091612245a94f51905e20da366c6270d421b326f9d38b1ee91b360238063005210347a386170c4a551436683f5009d1b36206800b15061b341a48df3098a013a6f9c04700c600a4206912d1be53d3e6858ec69da31b345414df39da237ca7a4c3a90d7210a27a3cec105ce0b7ca9c8fa7225a3e424f5ca2513d53d16aaa90049e83161c5cb92269e7f093c11b8f4698b30ea462c4f3ba0ce3a5c0c68f009e73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36a20a8c151166a05441948011196e44cc1a693370f661df45ea80c5018235bc0f882150a9e53eca46827100562d9441b86af84364d9468c831084e311640a8c01106524cdc3d99133196e53ec0058151007a4c0c0968f6a82a30ca4008876f089a00441948cb722660d3441b832900222f540628f2c802309c419481f100221abc2038413291a05443cc91d31e6a4d94140959315ca030460b84ef0f76084c1e28387107e1e2406a845b28523d546bd8d4b1b82195c66e8cd48f331abc138801108261e64357815106520a04143800b04c236a2357c151065209c400884070056104c00586af23a63cd49b28c790f76084c1e2948d2b060e4c30b812d11a617bcae248d38f76168ca468d6f1df631f453f89bb27611abe313800b065209c4008841302a2168c132948d0d5e36a4136c0c5172e34f476a89ab04d91abe00581511b5209c40088407082600ac00585a30652234c0a8948d2b063c441329229025a178413e955b0d5d234e8c283430b124ec438246af808a264413e8269291a3a8c61282c90cba1bbc4f245e1818a011413b839b217a0a944b687870d5d0546138801108260ca42f091d31e6a4d940f882132b262b9406087bb078a05441408387182e52fc277878908b650a46b845e182a2004420982710bc21e663d782870e1a116c3ac87050b16310a386c7451e0d190610d804507c212f430092270c821662300c613186d17860a8832904e20044209893f2a921e64140828704c22ec401584070826523406a86b9062a1c34a7c90a100e60b4c1cd801b031209cc1f086a50bc254e4a9e80970fc21f8c42e88d30c02369c9bd8d0a927f054422d832900220a04143826104e2104c9b2922707c21624a1486a50e0a226e17f89ea84c348a40acc26707350546194948d04e200442039583082605448e98f3526ca55243dd8213078a09dc5c380d51a721134748812d047a54f4a9c8e9f1e5609840c78a4e82a3189c0a880110b460ca41388407170e00ac209800b02b25524226889b0b16524c352489ba91a560c1eb8617291a35bc0f88933136a26ac44d934b127e19fc60f8836927f002c3828343062a156c1e98aa2926702cc49a8951129a088c1a18f1c9137185c4da89ab0e1a1e661a188368e1b0c5416382c915fd05660a880110b460ca4a468271080e560c5c3802b082635bc02a821b044201147a08cc9244e4d94226858927623c1c38286ff0a3e0c5c17f8799095a17c40ac934b025a3bb20acd48d1ade0dc413b815912da048408f45f1927e3e520accb730762211c42187f7224617c46848af1027a080c0ac45f1a0060b847cb41518022168c20982710652523460180c5172e26ac0a88d3d1daa09b62c58d3b1879054600885a306522e5c0f88271080e104c6018075089a031407d820d291a560c0158d6f008a04b40a8955b0b1630f44c7896d14fe1a0c4de4151825a4804919827707a62c3c5358fbc80eb1acc4c78d0080231164005832900ea05440f882712b2619bc22b87bb04260f141c98395070e474c13b86f31ade153c0988f85291a004407f9583170e01842ea86490f12226c13685ef81660abc504426d9d6227820a8c15104da002c008826500ea0ca407f8b8704e2017c03085d50be20994a4681f10bde26222f8cad1132648a48b484570c4e247a2f7c6e70be20d0a136c00b0022099403a859b065201147a081310b7a03142cc80fb00c20834136955b04fa25b491a828b8c4e0e6a136c32900ea04c406280fb041a166c00585bd00c23d0400882650b32477c0228d1d04e10546194800b0022523413880ff2b063c4203acd9500230044145815108b20a2c136801104e20ca40f8800b0baa17bc10987bb1f0a564c1e286f30cde0e1c13b8b4b0f1234fc386871512660b8479880751ef124ce78d80751ec91c367ec82e11f1917be13682710baa0ca4030805f08ae180ca46828b2b062e1c2e58011001606643868ad1132618a42f79169169607dc106891f0eaa2dcc644831728be50da48fc269004a05fc2a1470d80160ca4a46827104da172c14595830c061c340ccc0b30332254448f8a090c62517a386c26d04e224cc35c86df0e1924ce00883291a7a09b413885d50b360a2c5c3948d03e2002c2f8870d0dd610a41f3470d865201841458011068624cc13b8d552026156c386916c92670c8467a45f18b360c7418a86f90cde2a7a145c40d04db105c22c845704e20ca46b7826d126648643c3858b0eaa4dac9f3426d88ae0ca41388047051600440f8806104da42b4a61857d0b121d1c4ed87bb0be1276e145826d215a07c422b94c30e8e34f44ed83431dd1276e2c68589291a0c544cf896d04fa0b14088839b13b6454c591499f84ee267ca5d93a6964725b413e86af073606246e386ce84db115ca468daf26d61c142c586ff1a7a1eec1a18935205e2cf4136896c85171e2c14585c280230ca45918131018a03ec10691df0b7a09c402280610bb6116422b80110c4e347c68ec12d1a3935ae9e18e8305da3a1269fcf8f05c23f9268fc131018a03ec10680450436556c7584d1da91a48044c88269184a1be432e4b239646105a5a2cebb1cc2472475f4b2384e20ca410d81f1008a018484e9343018a0264a46840d08fe171c35586b909aa116422b8f4126d62f5c3128d1e84e309c42098b23168a5712517c413145d) (ReplayFast.packedGroup 6 0x2ee2008c1c501f602448e98011082a030c0ba933f1eaa4b5c12c4175838a004420a80c31eaa004420884590c4e05d20e2c09101f607148f6877d2b260f1c57280c10022105406180ff23a6018402f948d1aca1abc9b28c6509e9096629d8eb3244d071607d80910426018402f948d1ade0044208841501860e9412c84f309da4cfc2b4914b069250a40e24259812203ec008841108b2115c12c875b251d09660088411082a030c26081758022104422b845901f602448e98061082a030c07f821b26ca05d477d41c58982086c3eb914705fe3bec1cf8689023d05d67c28d5b072605d2048c011082202440e280fb062e0f1c22c845708e632cc3aa86a126d64ec43dd867f12ad07160488011082a030c5dc80911cae004420880fb082a54e48d0822708b2189c0e242278dea0d0466f91850b124c8a0e2c3490d425272048c00b002203ec20a80c301fe024418b83c7038a096419a83331506245c3dd80e3057634e423987531ccd024600880fb082a030c07f8227038a002c1e38411082a136c23982710576196448b90411d1e411c0488ee484e30f1c79e829714ba09c448b8a9d0dda2a92138c0e3049e3a3a113c0110822116400880fb082a030c72b841108e609c436286f5068213048c285890b524c8c668822713a509c61a48f7509820bfc2e740c38186004420882711cf23f1c7ed806b07b6216c3f1832908470b9c2398ec084e303ec061831700221044138959303a6115c8aa942907130b9c1748eca84e303ec06183170022102c0e28411078e002c72b83351506116422b87bb08e60f0488795590eb6083c2a182712762399438f895684e31eec1d2838904e1071623e892308f5030e0088411018639e47e38fdb1f4e0f6c035885b0fc60ca400881bd06921bd42398582837b54e40a8d1a105fe279a061c011082211640a880fb01aa0044208840b037a030c2ab84f3267e452c9b6942904ee36ec1ed885110a642d443f89d7091e108c23182f11d7906f60e982770389030e0a880fb0426474c008840b0822030c3dd8f850dea0f149b28277037a50a422b41bd9b760f6c428885d216a379c6d340c38022054420880fb0692030c22b942902e9030e1a480fb02a20044208845726da2b9403089610186104406a840b09ea4a7c08e8a25168905d68e9948d081613d494f81bd15ca01840758175251e356c061442385e23afa0a8c01108221164008840b082205447d28fa3038a3e841ed846310a221742328f1d23423d1a0a8ce5702a2004420884570dea312407d834109e61eec20586271b760f6c428885d074a09c46d38a2520aa108c166427188561e1c0c1ca0513d5054600880fb001611cc0c1841108ae102c8a5853b26da09c423f847b2a7e0542138cf4f1d262fec5e292cd22ed060e008841108ae11cc20580fb00164db40c1847d08f64c440ee877f2a7e05441e24183950605fe7a785cd17a1054613b8f7081f7004420a80110822116407d8ad700220c5c005815104ca02fc22b86250c4e05fc6d440fb89fa0044208815101fe004426d800b00aa09c45dc818302421784239812d170e083407d8457018a148c2a0866915811786096853d08ad0d2e0889012830709c40058151069602fc0c1845682ff018402f84f3018a05fc91482a1123e3b520c1c62702a23594008800b04ca36a40bfc06100be52346b784f3018a03ec10685430bc205fc8c282a50b12099c9d9950482ff13cc27887ef0962060c290817f0ef6343a1a5c00b02a20d2c05f86d197aa142e0628da88697002c008815104e20d2c030805f291a35bc0f884571aca1b449b29185054a170431387c308562644133878922a6142c08f46d184e2004427a806100be002c0a8826501fe1b0c94f90df18ca189ca67811d0f8643dc762896c869703fc72b94670756189c3e186a11aca0d2c2158787140a173e1278cd08697189430b946709ea0d2c94f42718016054413280ff0022136c02a834d06861bd427983a90b9e04840148473189204b4a46805f170e044404c8271018a2b0422b8523285219a464682ed210105760ae8205238d19a648c8b471dfe158c45888b90fee21340ae8b0528d22b522e7c1510b9e3d54008834d0dea52741a145cf8016054405f80d50b9e19a20c1c3a9004a030c0c180990a8519a66c48d7b2392352a2e7c01102a20d3437a80ff06861b1417f84ff99aa274c66885ad044f196411344c19b1235ec6a584c107b50546008841502a213f627f8010899f12c44f54151802210440a84271841a1ba41a18315228e1d1c3a4829482a337cc26780d502a209c427e80110dea0354624811108ae50a469f866907b6216c3f18d6a89fb133c0a8801101aa09c437a840b068636ec1ed89eb168a214442d82ff216a1f8ca9e8deb012e09dc0c68cc0899f189c6f9801102a2102c27986c5099e3e847d38faf1f4a3e8c0e2827107b616b4231885110a621743e584fd0b9e3c74245955b08f62f0a267c00b0022054427984730dea0d0c22b86e90816003c26d86250b06133c368847d08f607940f58787133654fc0de868f0d9e148416385431f062d4a368c52309b61b42267c47f0a461b42182c4cf060a1512194c0d50125054656b834d02a20354138cfa11ce647247d2421584ee3e7a0a8c01108160d342398ad71eb90046194801102a22f5406291330016)) (q (ReplayFast.packedGroup 6 0x30422385331206280c683858f0b260e7c2568303138909b603a933f229650a41a4800b13d63d3c17f8e951b262fec29d92cc82ff13d408ecae50182474ca4686c309b2047477d821b0921038600880e100ea012c1a484f515ca03048e98061291a102c36184d902fe0476253811d087e1c4c692417f92c23bea070c04b081610441a480110016395c62484f51506052c36184d902fe32fc340895d08bd012e03a91330692012c1368011009601d4899804707ea11dc57280630052013c145404b80ea44cc1a480110096105c0158df108865714022806323a62b9491380c10b0e305a025d1330692011c070806123a6084c9a1804b1a8103860238349062e004400580551cae018c01480e105175714761912d13f50386541800f01c20fec86d93130b9a25647a786831ac21e0a070ca8307ca46d423393132a7a1224070848b179a351456f426d882e4c440158df12b8a0114a9f8b7f00c503160988dbe80eb0d3403a83430d720044005840d0bb6031413280bf291a017c03082c90133018402f948d1ade175437986f90d720ea413680c10876022404c89e1087204c417f92010f0e40c41b7828b04f903161a680750bb610341a186b9018a523402f8061126a12ac164cb7f262235644cd8131004a0b2418a44ab801600441a68343291a24d4030805f0baa1bcc37c86b9075209b400d80c10876022404c89e1087204a444d4439875245a450d831484db17542ed86b9004a0d44528843713c212ac7af40c580ea10341a686f30df2271c2e58343062e0044005800f1242395c0629311086604c44f08c491aa21ae413695610ad6076c2238dbe84db0ea44f585770c5255145b994370eea517c3018db2818b00441a6834300ea271c4908e57001e17542ed86f30df20ea418b835114a210dc21289e10c523124a25800b081a35442e580c513d60b1c1368603103e2d92136d29b17a22aa4a2f8cad1d85031629c84cf1a4d01d6005807504ca03fc1a183a9069a004413686f50dde105c6a8802b0b4a110c21c8d6f291a017ca418f110882571417f8a4b098204b41068099228e031433b873f0d49130601580250982047c2189556898300ac1d4802506a2047c34085150c8110e60058e57161109b603a80ff069a0d0c008800b087200ac2088f070b163da46a88edb16fe110c6b78f112b8a110417f89e5138609b221cc00b00ea09941a183a90982017c0308439025a142c04c443980ea03fc00584390a1f4c446d4443980ea03fc20b834d09e21304030805f00160044287801b018210e404484af069a0d0c35c856905fe0a846d44569a91a0c5414082651b5208ac900878716e1143ea468d6f00220d341a186fb0016099401283510a1e0b2417f82651b52031476a86250b4d143e37d86b9062a047c2848ecf0956117c25e89b4898301d4247c00b017d0d465018d070c2504ce9888d4709b101d61a6801100ea13cc3dc856b08820d3403a84f306863da43dc856b002232dc72b8cbf21b655840ee81db1242003c35c83a9082e011c0e2847507ee307c33b85fb0e86143c332872909420c54918934280eb0d341a186b90752004403a802b02662584239948d00be0d442d286ef025a312404c9219003604440628315244e161c2c484bd087e1c6c352435180220d342398d6f138610442038f070b162dfc221844104db147427e413380ea10441a184071aa20d34008826d1ade523402f893506a2169437784430882130425886830d4a04cc24784fda83a0a02260cd6f0022523449a86b907520c5422184c10d6619043a282868983169401586a514fe162408f92272a220092247c99b16fd0d461a180750822101c6a880110016110c24782ff2b8a0d447a2448faaa227941a8d4370c9e3d3a136c02b0d72004472b8063008a49ac0ba8443094103ee2fb85fb183101d61a680750dea0d0c13680d501f604b46248189022239c404b87e310b60f6c67d426d869a01d437a834308e603ea03ac07500c2523420b8047069a0d0c35c801104da31240888113025a0c5490c8ccc865335bc1d4812d243202640608639128d09b61a1834d291a24d46b780d5082e1ae419486ef04da117c1a8953d0d9e0c541ed885b0fc645cc34186ef082e0ea401282c5205e0714218847507ee10cc60f895522a216621a8c45f291a24d46b783a9225a4d0c062809906a2006c21a8cbf105d0d4649a8025023e1424aab83f5184e280c6838c3884db24d435c83a90be6111c2d08b7518d60d4418a826d0d0619945fb85bf1a02267c5658c6304f90d462e391b50cca11d433b4329868603ee4f582ff02e901d620b80470686004400589211cae018c014807508be03ecae28175197e436c153c2a71dfa50da153c4a112b1071620b83510d56143c2df40fb88be105c1a683430752171c896934301f610c423b8475086627ac3778c1f12aa19dc2a18da50e5103ee41780c398560a0203ac00f082e0d341a183a9018601d40e2847507ee03ec0ba42598cee19920e2c5f3001e105c35c83a902ea168437784c507ce530c2c48d01276105d62b98f4e80eb17cc00786b907524b840ba85a100ea13143558589276105d697084471e0e162c5eb89eb054e0a8c5e881e503ba251c0dd897d163254da061c00f0b8e44b4061847513d603ee33286ef0ced030e2e3800f105e35844f540918496) (q (ReplayFast.packedGroup 6 0x11c23a83f500c600a426784a122be55843dc81df0c26281419087ec89432b5c55c84a10fd9133e26785090a170b9c7614509865a2dca267cfab1f5e20247d84183838a012c0c180110be6003c2cd8461001602ec20693110262130456b89ab13c2175426784fd8d06051c19044cf88c2002c05d840d262204c42608ad71cae24840078a19191212040f281dd0aa60e22260cfa11f463c7477a83da8307004402581c5088e002c05d8417008e0fdc1fa80630052060c00783e70e0a1994255c683091f37cc3f643e795ae07b20e2c48f038a2484007804b0022002c11c84730956176c2ea8a5108761b7c37583ed023a0f9c4c786830fda12b6199832d146a2b542448acc89572b5c01e92ad1571071672b804b0022002c20b804701fe018c01481c509233d4422f8cbf08770e2455c41c5888e05e40c1c56b18c21ee456b86a1157105e60078f51106e171c6b087051da103ee14085ff182d02ee07f931128cd01d62c58182809701d41d2801100961b143dd8341017605e407f81c50dfa1bd420884f101f62b9406083a5291a35bc1098cc5087e474c1e282d1072604b414084471a664bcc27f41c58016004403a83a500961eec36e80bb04262b94060817901fe474c1e282d1291a35bc662834126ca560c0e286f30dce176c2ea811d169610fc2128723004217bc6248de4838b10ac20b4179817601d457280c1074a52346b78213198a004402587bb0dba474c1a09365078a0b440e280fb087e13c420886f50dfa035414084f7088e34cc97989eb1892044c0bc41c58182017c008800b038a10ae221828085a30e1c9c741c5a91a35bc66281c50dce176c2ea811d169610fc21295310e45071620b85c30dfe047421f82d10fb6117c0e285091b5d0b46a49867682f354f436783db10a2216c44387e327223dbc6498f64823b17dc61140bb80ea012c36e83410f761b141d280110016248472b80bb01fe047437e86f5082203ec23981791e664d9469c8c170c4e0b2609984ff059a0e1c153ca5f070a3cfa0bcc04b023a11cc03a86f50dfa1b7405d8e5706821eec005817904db0e9450282cd1f660b420bcccd10cb22f4208ec07500961b7405d80ff12420d043dd801100160474799826d26ca34e42198431182e110c20b86f302f237940c2cd63286d05e623087bb2b0631dc0ed94cf078a33544e98277014e04cc1ed812510a2216c65d885d0fc611946cf8e5e823b01d402586dd017603fc72b8921001e00440058473023a104c01580631e16011455d8f5a823b1b740078341074a105c37986e70bb6175452884250bee341c88989e124ba0b344f2868f094a29f205dce5700ea012c1a0800b017611847999365023a1bd4208840b04da029c4f58dbb059a0f6c0bc885110ba04cc0928ebd08ca3a7a099cb2b1492122c594411d80ea012c1a080bb1e66395c490801108e60474379840d13d60b3482a843318ee305c0bc8447070e3bb4aa2411d80ea012c1a080bb1e662484008811d080e10ea08ec47300ea012c1a080bb1cae003c3dd83a50022105c23a83f7140a10cc21889eb183e19dc4aa87290cca23fc42f40bb9cae248403a804b06821eec1d28011001602ec37e86f5082203ec624843f17a2003c4f58f4f140a0b34168905521ba193ca498645030a160421588692aa902ee005807500960d04239811d0de610344f580a717a2415412d9545146e24b405d411d802201d402587bb0682002c2398e57001e0474203802b08860f840318f0b008a571427e8437054e31f208ec417008e170c84e86ff1822254a025c075074a00441a4804b01fe04cc6b7948d00c2084c5728cc501820474121933f22961f04a1488db140610fc683839f0b1e164c181939d1389090e00880ff00c20e94a468d6f0426331408e8ae50182474c0058243110a105401e88a302623bec21f804f255a379409681110a724bd418a4243802203fc03083a5291a35bc1098cc5023a13d457280ff0022002c20b8df10886110483e8243025a0e4c14a42438af61d4c1278f088267012c07f834900ea002c4908133082a104c45191331aa2090c9888a55182e189c6458b6a848703fc1a4800b00ea10546a88e5708e644cc01e804f255a27945e882d324ba3b62099c04b01fe01d40088243262204cc99f914b070e4e3c16441338096090c03a8349002203fc98884310866395c490800f0922305c3128a9309ea052c099449181fe4c444908011082e10ee0158063008212042fb8443182d090e03a801104864cfc64f82c9888e0a02121c0750692012c00582c90822395c4908c49150603fc00884f502961b0c26c84390a2e142422f86270d42173c17f92f71a9605e40718a71299a090a21cca81087d0b2607f841714b200ac8c88f5a80970d2403a83a50016012c4428415081a104c01e91331aa20b246b7948d00be01848e9821315ca3bec0988cc50182038431c8111062a1df43c283c506df50a44a342c9882a0d246a88075001610542399133007a038602792ad2a89012e03a80e100960a2e0638ae48097012c20580e1262201d4008892105164cfc2198447182d0a2e72b80e10096102c1a48011086213d40a586c3026509b672b83a5005204a4031820f00821544240877f23750386025840b08220d2403a83a50022038499f914b0f82085ca208c9d285209b4a46806115ca) (ReplayFast.packedGroup 6 0x15f42c3848103ba07ac887911119521ed46078ab8806b37cc01a40bb8eae399201ac001009600447d083db10b61f8c01a80d523a6074c16881c4806b012c7d08faf07b6215487180010022002c4908e5718923adc01a8fb10c9e439c7b385ff05ea1d4a01ac3c70016395c49084472afa00d43dd87c901c100060258001018603fc05d931116fe54fc6b2416d8c4e0a04143838f271d02ee6f9800b01860994000948d1ade012c008805f00c2078405d845f05020a1c2ff8089283a30aca1480250a6e05b41308db28177111c0d780ba83c3030c002804b0022002c0f0905b08be3c8c0f64215a8520a1a0f6c45f0a46136c14383712649078600080c300161b44008804b018603fc000948d1ade001422380bb09ea312400d811315e6251a05dc0d5049e4104747905901763b92061c00101860014025840b03bf4c445bf953f106d030e6f980c2835f3124096801b0226278c14a89470fb606ba061c00101aa001426d804b0022002c7d083db10a2216c44387e3038a030c20586528187507427b8089043a0354061802900be009431c81111f52324c7c341c583be39ca061ceb71f4239cc2238fad0177063c4ba4001800a012c20580c308c2002c05d931100021b1400881c51be633c20e2ce57081611840008c49001e17cc0e283890dc207840f6864307ad07b61c485a109fa16620f0d367244e16240f093b0838b1304913858905961f6c55c40019cae2b5c7d08e731f5e3e8c1ed885110b621743f188b708ca000478e91a1244e3adc2508589038a1f347cf41c5a2ae2ae2061c00b017e030a0bccd652342093c8208e8f20b23b941ed80e3031e273a061c0050816395c490804b0022002c06186c509e613c462484ad19e255f422380e19ce63adc3f68fad096243740c78d270265030e0258ad7006b395c41b91a11d6e1fb455c82eb0d061e0c8ab8f9e800b030c01a80ff000a44cc0258011001603841459311001e2484098843308620a5c07d862502f21eec4d5910f0e06076c4838183830a26220bcd133007a29548bf8c8b0b723aac5b540e1818600d407f80052266012c070948d23a6564c8f681310efa1eda070c0c3006a03fc00283a500960044005800f124203843dd85d50bb6443c52881d903b6560c0bc81c5030626220e2c045026240c43004183a26629f20bcc5f310d226ac6b0870281c3002c00291331242030c01a80ff0096004402a8a8311460cd421f87c701c2013c22f8067194614dc511930905765332070c03d001e166c8bf89932346038457a83bf04ee2422070cd51190a35d452940c39b2a00d6025803508c2030c2069311026237cc26040c3806a0014008841708ee2b9449080e101863cd479980fa81c300140088035082e11dc572800f07ee11d41d2804b01861eec12c87048187001401a804b1be6105c1fa913303d900d60029133074a012c00580351ade5234ac981d323da084c572877d0ef6153c06080c3110a103401e84d701c218e41b740c3800a00d402591d3082e4d0c41b4035800a0e9402580110016003c01a84730876019c3dd86df023a12ac4f04067807a4ab201ac0052266002c72b804b0022105c41b817923421242002c18303e252346b78005198a08345d7801100ce030c07f93110862117c1408287006a4e3a061c06703060014063948d241e07c46b78cc5041a2ebc06a804b0022030c0e284330862117c10a840d0baa4c4415281311266262210ac461082e08541fb82a5126a24ea152c9b90a8508567d08fb11f5e193c75440c383060014063948d241e2ebc02583e680cf060c030805f03e252346b78005198a083402580110016019c07f826516fe105c4c9878b0efe190c01e84350e063584012868315ed019e00885f303060014063948d241e018402f81f11ade33141068baf08c20354025800b0186071415284470862019c194812d04290ca6063920f1556094c7fc40679f56019c7d042a58b421d5c34c80eb13c2266c68041c58e0a322478940c395ae3eac7d0844700cf2e747d640059be6004415280670016060c00280ff082e0a940619483291a560c030805f04ca012c4f08f11142e04c40e291de8187060c025800b11461f1c78c80050306523402780ff0186134a152c00501fe105c0058265030652346b7804b002217cc26794832b0617544f0844706523584341867f1e22251c3f78a1701120a92194d48d01fe560ca41841700c2017c005826512623c4482b8a1705e2477c1948ee0899f166ca46917f234651f46428d3d142e2adc223876e838b544432e40678bfe0a02002c183291a0014008804b00be520c03080d51ade07146f98066893b25442cc83210502022432e40679f42019c7398fab012e024c9c8818900ca3d9c10e941d1856117c01285371ec22dcc096811f29f226720e2c18301aa012c0088df30389085628585d50b36172c2f98603033227846b08683143e0c820e2cfab038a3e82002c18301aa012c0088ad71f563e840e283db10a2216c44387e31ce603549c880051ece17fca0e8c2b1e3213dc7d4804f096e12720e2ce7307b6216c42b87e3114a07140efd3911ecd0716a0e844709ee3eb42ac852f032608520c1c04b0016071405d8183081a4c44098846109822b5c2ea85db001e004421989ab0b3211cc27e843a8307060c00581c50176395c0258011082e)))) (q (q (ReplayFast.packedGroup 6 0x18c022804312420c4c4d08f3882ff0d341a187b90d721bfa0bcd437055e05660538b5909be2d520a8c393038103ee5898b0f070a30c2062c0e11b821944a3740c38502056414340c1872a0a1a04cd2132141018618d8ac680970bac008402b874a0ee41c38a2680230b7c7c4400180220184520802b00c20044062804b0822002c000804b013200aca46801108821dbc20384131eaa23dc788907a80570264025802b0826000403180451ea9026603080111482000402580610132004406180c1018b474c07d40c38822012a060c0010096018404c801108821dbc7f484131fda336ca9c825316823e9c1f0834305020a1c17f85ff2ab603041b08c1f0e29030610d822b16ee098204cc4130056018c022953880c3012c2218010809701840258ae50182474c06180c480c3002c008804b00c2030c490809902f203fc23981d30002284c8ef817f02a2092c76f417f886e228c3dd835082f3002c000804b00c2030c4908099002203fc0e98473082a05e41d2819902a205fa0ccc5f70bf61094451417f846e3a920bcc473226603fc8ef85bd09ba0d045b4910d13c902660308001013202420a8c2f501c329c415d875281ab04c450940c380c2092c00880610096000407080d523a6111c061903d177204c40a840c38022111c061804b23a604c406a8061000200440bc815187b6216c11b87e31cd63d4c04b939103263c5c1688f428187012c03080011ade0e94109854f23a60e947aa9365244e54fc3eb8f85018615f42c48abf0d3d038600885f300c2012c000800f1cae05445dc8f3d02523b7c178905113b2066407089e12a0105460a8809882f308dc7a541518016012c2cd81511cae01840008c49046e3a9417882eb1eae3d0c3798395238505468ef834123450266000804b00c203fc20b8e571892395c04c8f55044e0d2204ccf55049e0bfc78140618096000403091d301323e9c509825302623fb204cc09900c2012c57280c123a6031607d80108133018402591d301aa00047e38011088e3fac062841508160f6c42d87e302fe054404c817882ff0d049b2953882f300441458ae5018255f446d817f069105468698e78818b0004008804b00c20a2c57280c12afa236c1d291d31f8e002c7f483db10a221740628131081a3c9c7e884bf206e3f9c25b8ecf009e1eec21285b322250316000804b00c2474c20b93432a710186000806108463e9a04cc0291d81018600080610096105472b81bd069254e48d0822680c30004005806108e6160c379806680c3105ca9c81512139012e030824b00950186030841502f2018402580ff0002004400580991d1640f4827904907b62144509845f216604c465182892622222c7bd8c9f1e2102661a681af291a00441a183a900c21b9c37c811d009605e40058265013203fc9888435018906be00580bf009505e6030859b002217cc005804b04ca00040bc8e8b207a0f6c42d8a130fc601148ef85bd0b32066401491a10cba03548b94199937e1a0c4ec417980c2002c00081790022002c0258265017e0d0c07f850f013105e62cd834d2346284a030c04b00022ee41a6834300c21bd400080c3aa72093c84082ff05c2409a030cd95009705e420a8001033205e40618ad7062e012ca468cdb002232dc7f481af0b3a1b7c375840d09ae047402f80610baa12720ccc1790002030c025948d0022002c30185f3081a10542e58ad7062e32dc7f49583033227840d786830fde0c820d7c2e91fe105e6061800104a63fb2061c0011f8e3e9c1a683430d72336c00880c3138e1be4379811d07b6214442e82c11f22137479385db1fd210347e88d51097e3f9c9ef90a128ea16dc87b40c38002012ca468fa7068635bc66d80c3198a0834a9c82ff1f220b7c0968ec0818700047d38343069a012c00880c302f21ae406a8e791f8e0f6c42d95390fc60bfc04993911f2201947b682c10bfe556c61586ef105e3c92061c0010022030c0bcc6f51fe254e417f8f0e818717cc7f6948d126a08f479382ff1f220b042d0841716ea46d2025c04b0002108a025c0011f4e0d341a186b900023f1c66d801100963fb44e3840d0df21bcc2ed85d51fd23f4408e8ff107b6214442e815105c23c9c7c884bf28ea3f9a025c001047a054479340018002012c0088179018607140258001018607c4a4681ae83a74c4407d4179800200440618179175e110c79184110edd05e60618001002205e48e98ae50886030407d41798186523400081d3082205e400084070826012c00595831e22205a0e9c001082200040bc80c30826012c7568df1145d05e60bc80c3291a07c4000804b002206bc0e2d1d303a60b4421541af88262b5c41b804508220f847ac870522be18043d786a50b121a0c3f7918482f3030c0bc8001080e104c02581de82f3030c6b781f10002104c02580110016110c41b804508223c7c7d588371e423d64382915f05021804a0e87af088229fc28e40c38002012c209802b006b018c002c045106d000600284150002092c01a40018002030c145804b006a03fc9888921002203ec22381788187012c00083c70186474cac9803504864d946b240c38016012c0008035000a136c0088179088e416c13840358096000401a8005081637cc06140e18eae5742061d311051611847d08fa307b6214442e84651e3a468491393652a7e) (ReplayFast.packedGroup 6 0xd66c8803517a1011e2788d50808b2e845d484e11ab9010e278958280831bfc34289e0806b1214366402797f244ac5f5401997d614945f1400b946a121c56640058362069c0fa4001800202ac2398c7100020014055800e800b0004002800b01e603c41e1805e801700140008027035e018a002c001015600d400080050016103420a802700c6010c022809b008e1bac379958300321b741e08275238a060a00cce570002009c031804500860014379831d182201042ce800b28ce3b9c00c82a100ea1a641998275201602c407d409b8002009c03180450086395c0028035008e1bcc18e8c11091d011e01a80050016019a01ac001004e00d40798063013604a40008027006a03cc03180451cae00142068047082a002c0ed9583017e1eec6bf86dd01fe09b498881791bc903fe05f80a701fe279466f9311147d04a60008027000a104c20a8047006a03cc2068063008a0774362800b0b06551405881290aae1a4c224847d1b760f6c428885710ba22646d384eb14e20494a298489163d04a610c8133014e049421d8ecb0772285207fcda902f2279201ac0010156000401a80270f2a07a4002840d008e1054000802700c6010cac180450f2a00d400580ff2ac202fc3dd8d7f078a52bc13a89e50542061207fc005081a011c20a8001004e018c02180450f2a002cac195610b06551405889eb01fe1eec6bf94af078903fe099943702c602345b987ab1be652cc94e81252a5101d6000802704ce4712023c001004e011c079806300ea026e0d4908680eb000402380f31cae0014005803d082a01d404d80bf041e02fc899804f017e27941698387018b038478682ed1dd5026e03a8001004e03cc03180451cae07740ed80050016026c206841500aa3544a35920f0f163b6c4d7913314b6028e76c8bd080eb000401380f31cae0014005803d0136103420a80a32a8a01d402740a383ba076c4bc920f0966160caa280a30a662702051cbd12a9a1412023c0010136009c01a8047078607a42a94047800200140058415004e011c051913321921dfc0558eda814700040558001004e1e5402380050016026c206841501460014005804f1cae00f420a89e514160b4a051cd5128d61df41a4910f017d026e04d8920808f011c002841500eb44cc7b54047800a1054aa28001006a1034013804f008e026c07f805e808f0014000840d082a009c490804712f1017e02f80a2808f55140278d5120aa27aa01ac1e501e21e42002c001015606640028001004e395c0318047008201d420884f3001600d43dd8d390252031441b87bb1a7235fc36286f52a720e9427f826d140a11f498887870892531416440c58f7634e472b8129018904663278ec8818b05d437a8836806b00040138e57100e00d403a800503321bd400580bf02e901d6000802700c6001408c87bb1a72421c000802700c6046400287bb1a72002c89981991afe011c02195831cae077c22880751822071406295c4838b57140e2895880eb000401380630f7634e48998d7f074a011c02195831cae162c502807513ca03160629436835f06bc8434119833200040138063008600140e9831d1eb2011cac1800b1db6077c22784510d260464aa441df8002009c0318047082d074e1a18001004e018c0238417000a010cac180411cae24840cc83a90d720c54058844508a2113c4fa8693043207d40e9827f06c6504c0c38f070a31074e1ae92bb0d660e6a0e2c1c5286d06660008027008a188a08dcb3b268504661908f15286d03fe08d8978800b00140558000800b001420881d3226600040138063008a321a042c78b18f5001600080ab010a0004013806306920012042c0010156046400080271242018c022819903ce02144d4877d07810216000811901fe003c72b802700c606640f380b1082e084c005914b008a0ea413f8085077a077c18181f124ba0b1c1b2839f044e453429b822b975a13d2113c6a1001e169c4cd9539054e3b6452e41df8332000401381df00c5084e8a5804504f2189430b8a9324d607c416389b50b921dfc3c394e483e3188416941e78002009c4908e5700c6011408c8199070e07c400580ff03ce105a0f8c6d725de26a20f3c001004e018c0cc8393008a010413a82a1070e2484007897b1cae03fc1d483bb005654540f8893903cd07c616994930d0d079e000802700c601147574199869a066208cc00101560ea40008027001e248472b806312f601140e98119061a26a43be878b07820e1c34340ef832203ba0f0caa51826121c5f041df808a452c757411983a6077c000802700c6395c05890870016078413f8085077a046418181e683db3b041758fba83cf09fc02283a903ce49741638365073e07b422494c50d4205d20f6c045152e52d4351817483cf504c0ba411983a600040138063229602c484380451a4a0462042c001004e018c72b892107521e441e2877d0efe49ac4d7836305a6163c04241e1808a011c007862704f2112c31286171a462a4c17582ed24d6540476541df83a6000401380630082003c490897b1cae0ea413a83b907260e1c3c885510056002c1dd804500820a8402381df05a6079c2c4858f2a2a19220efc04512a5074e1a680358002009c01a4119809e13d44fe4115822a04620e2cefd2a7106f622a84811cd906be013819f03521e520ccc001004e)) (q (ReplayFast.packedGroup 6 0x164c38a41d385ba09dc007800306860ea41a686f90dce1bcc2cd82ff017e16f486289eb025a16bc0c481a1035616dc0fa81d3060a034452842dd85ba000c1a68627017e1bcc495800f06861be47a4859b098a0fec4f0436b8e4a0daa1fdc3fb058e142a1fdc4b30a0a0f5216ec34d00060d0c17f86270de609f405f87fb19f639c41ea83db05ba216c3f183fb0312025c06f85fa87f7026c843826724490d96a198364832306440c98e6285430ab415d8b6309810a7e862854503a508ae20c8b6106a507de2fd8fba82530a842e780c916c1000e0948003229609dc707841f083613b472640d3a72a1e2414f8c0880070ecc0948003072a0e4c2d4841b03ee0d0406941f784ee106c1a48e0f05fe4d0c8f1812d0d4233447498bd082b752bc1af83052729027ea3989ea80070ecc00181290836027c49280d3a13a383a04fc0b10c4e0c5c1fd85a88007189c09483170006034c20d841f07ca136c04f89250f7613c469c83c503ee0ff42f7822b15d604945be815b0fe62244300838508ca3ae2300cb83247e301a115cb0d04562cc402d90648bdf122c09980a70dda2ff21feca8b0266029c3768a90813f034c20f841b0006189c0758129074a0c5c1fd92ed041e027c27a83fd0066260a266c48b090e2e2a264c05b1a850fee20f84db08361a8427a83f51506017c2a88133070a52147e28e4501ca2a2a115caad09162aba069c0d30006107c37a80f081334a7c04c822a83473c042f78a7081a7000c31386a101e1000e0948003034609f422b808908360fec069894887f713d420f41a38f7634e409640d3928604b2001c62701d604a41d2841b083e04b469c820f034616bc3be877b0f76000c35084f5099213341fd83f5035a26d4069868f24ba4b9c17f8e0e8bf70bb47f8437b86f61daa2f7cfeb1d2e037472744c185760ab45b3417f9ba60b7c7004129898204a41a684f302fd134e09687fa82530ecc26981290bde0a6c70741298252134e20d93431c1d04a620f841b0c4e17bc13c8277075617ec3128447069a383c60c86f5043a0c5c2e3912d0e4602fc26981288bf711fc707841b083e46d42fbc4f1069917be707841f0bde4d0c20d45f3970a0de458b44c1883e1bd426040cf88fa11ec067952a8bdf106c8f1912d0b8e46d484e86a917b6106a2f0d17d27c216244ff44d38b0e048400cc4db15e2134c27880188b9f3934484858906a517261a18e4d062904a60e08129198d1716218915285bb380416e8e128b7f14542e185bf174a2fd415e8a8a8b7f4e142df45c397822a245d186b117dd16fe5648d5d1b9a2ba22dbccfb1ce20f6c95f8d8a8b5339447f682551c11169e3ce90bc8b27037c6fd45879ffe0954706457b8b5e04bc4bd8111062908f611e82ed1cb608ec7b1423d85da095411e8df88ae70d0c18a8d2101351216242848b14d9120e9a1822d2a36012424145698a5614a46058bb317a61ac454c455f89122e6a2a9c48b0abd154602f86951505032e06589d48a9f121452344b7896e2bf20d6c1ad034607d2268c4f51a4a134494f45378a1e107a290c2ed1bf114762d9917e8a332cac58b8a490d622c7a034c06905f514565d58bfd17921ac4548450fa2fe16ec20c450baaea2eac1b98b928a1318a44704019820e006487f91eb0b2913ae5d284eb06e64a2c5c6450596e60e0401340ff81fe2e9227fd0db009d13f60bd851a89d72e941bf8b2889a72e945fc8a8b15d61e8402d8af889a31344a6744a1838245c403940fb804e03ec25044d1a7ae4282267d4cf1a524282260c6270d4112de1768b02896712cc17682db205912ce83882e1202d12b652e8a4d09122c82255c7850f161e3c41d44a196f22f945c68ce717d912765af802715222fe46008bfc81e303c45064361a79e2d3219dc33b173e0cfc1b0437786ee546224cc7230a4112466bc8d0d0b3111ce5f4846581c603946e5442b9cea3eec06f8e0481030204409440b881619aa211c9870cd50bde10482f6882f398406f8ec08817433468343f3a99253b452243e783d634521e1cc3315150efe0fd8a3c871308240ff8a2c86eb25fc190436f842615821b2cc850b3221ac56243639c660bc46eb436186762b321aec2e905ae3872194d00d05c2410a18ecc7f04ea0daa18dc0af0065061e00d899082ab00540c3403fa2c2055401f4313897a35f2186c21d036105d6847817505d23f1216ad5ad0ac100fe7d5803f1d8507866a98db11aa6095c0f042cb8902033c91242c99c1209447d342c1a2c653cc7d342a78b661662152c59f23450a562de8ce4830f004c0c3894e85172a4c187415582ae05546e94271828e42da132c59d0bbd09864f082598bf217f41f64243808e0712113c11b0839084e9a1841883e3016c10082d483d334bc8da41e785da40d20f0c2511c15077e2ed81b083a7253c91241c5a13a4e5cac141b18dd61b7c1f9867702e106be2948a98834f19fc3a181708333436c84e84d109a617149cb4185904a08b49a1822f0292570a0c1ce2d0e6238c20bcc11505a505d68478f9e80c30ccc19a806082c7266c23d415f96522e941ba8b8c8253057c58040ff87022fe207dcaf109be0062079c14b253e07d456c84b281e30bb4a6f409b8cb62c545c24075950e28e42708a8e8017002c569406394de12645d2405f83c2017c550848917b9017e242848b1509) (q (ReplayFast.packedGroup 6 0x5661c08738821f18ac316880c80bb0004087862502b2114402e41598c4a10ac0df810f2266084430b8349025a056402787fb0322133c86d41bf8856189c0008019025a06fa215c46507c6043c000862508a610ac00c82fc88cb043c000853688a7113402e437d9e6e297c67b837d055e295a215c3a5041e10aa1a5cbd1069630ba215d08d0cce0702079c3f901e5056e0ad829e88530cf45b743f987f2046a0aec7a502b90ff619f890a87ef2974256848b14ba153c256434b891618ca108c12d053d056e1a5812e806b00d479d410f87ee1134228840302b64cfc00c810f053d056e221844d001e13d40ad829f06921fec04cc09909e906fe56b83f2821f5014096810f042206fa1f9c2c114e20fcc76e415ba80a270c0868d9702b613621fdc10d09b10fde312800300020bf21e9cfa11ce63d9c70180691f4d041e0838f30871308141c443d18b121af40a343bd8f3a263c85e42f98ffe08a43c589a8853f0a7c17c8b9487631df425541e783ce0ba477b43a9a34600f448443678002091a17ec247234615820f3c1e71ded017602e841e853f0b9c17282e91ddd045608a82cc832313146a88add10f505664b88a0680c71eac1db84c3108e0744383405f87ee190c23d405385e2374a00cc34d0322000c313844302b209dc13d8371069a00643018317089a185c1f18367017e0a7c1c6805300be27ac15f90a100c613f43d083b105fa170a029cd11001e0c5c0678ccf13d6014c1d485cb0df2104c4f0899507f630842bb850916e50ea6707858b080e11ea029cd110822100c02989dd08f90a7e05f86030032056413b86270006110c1b8844d06ce0e6c1a7921307520a7c02f43a988c204cc1d483c31b56154c5f643a99ee61f547ef42fd908620d487d8a69099a2e3214fc1330b86018c14f82fd24a90dae07280e31b860bc46e743678b060dc4a3391e306ce0e3466f90a109fa16fa1b3c3710736484c8f18c91053f14642b4851482b30d340ac8191832255fa0acc00300320644ab684510c4e02fc1e9813302b10646226800282b305647dd417ba13a1d94241415982b22cba067c47f2686033a0accff10e6a3faa083c2f11d3d00d60c883d08033000c2d1862708861144018844d0242003c3018317000200642078405025a53ec1a686f90dce00d41b881a103560d0c4e1812f11ca146c1d4857b002a0444912829f08fe1c2c05f836500be34fc08385c30eea495c27c88d505c23e4a01ac001001e423484b847d2b0605ec27e812f0222043c1b580bf06ca00d40ac83c31f7d006600080030062168c30b862708861134090800f062e04b41a689ab05620d9c0d083431386146c2bd8227017e00642c343678006168c22684510886189c0968031069a0ac4000800f06ce100c278817b280e0ef20bdd3e102f617821ded08d08fa02fc665836500be161c39a87f086cf000c2d184430c2e00c41a6800f135600041a189c3044e15ea1b2ce091fa23fac7c88fdb1cf23f9c01b850085bb044c4bc41d38ad630142b6401180223ae20adc6bf1369000e00080028237032c24040f3804a032c63a408b901604b2020c2dd14e900ce0ee90c8804f055411840038766010430b800f000600cc37e8627004e166c4e387c1070e4cfc299834922fe51f48a98c588083009c8a58003138e00ce01994fb004d00ce1d986270006272c0078627004e000c1fe85d5008200cc89989b528ce04b44f58d21073500ce13b827b00061754013859b075619bc4da84192ac21a4c096835303b2077422380330116056a020c003004e189c1fe804122961754373800f01e626d4ab081db06c903ce00180270c4e0ff4020914b0baa1b9c007859b13661664ab081db017e074a020d14b0dce1ee400785cb0c06088461d866f083255843499343225a0764291844708a614cc23f836b0236026c02081590a2a170c31480bf06ce2a32062cf310476384a051c1dd0ae1009e05180ab014602c4051827b01d609e431380030b360ef41d280f30dfa1bcc37c86e70baa10a44da80a1015e056c1158027018903ce051827b04f2000c894917f0b7603cc20c43bd814609ec07582790c4e000c2cd834d0dfa1be437385d506863d242cc80a1015e056c115841912f639341b2d46703a715cc495415b90d62d82051c3b301450566239842a81e713441a440a38006028c37e862722fe33ac2dc803d0b3651f4894840903a6172c26d83a5062e0d2427a929f1a4a533c25390a1070e43dc1de80f302b233fc2504159801e04b401980cb02b22a0c02f85510db21ad44788385116a12b452e958b0a9d05666c09115046e09342904027a86e04b4053802714d605640928385055e3ae2051c0a3083104a64ca815b13c9031609680c52a89028e001862703a60e9433783fd0de61be437383411a7204b4019800f13c2166c84e846516c212a41fa836504ee0e1c09482cd13d6028c66f4365874a09f41e2826903b60d92232d09d132a04b4019800f286e119413b8129014e29ac0ac8125055e44846e94465825a029c0138a6b024a0e1469a43fd8a1e000a182d38f1f050b762428a7283a7000c4e383b300060d3416e827703a6166c1a186f91e9202fc00786f30b9613144f0837106860ea43018317060a15dc31483fb11c22dcc4ca43fba86e2652182c9eb19f639c409683db0312216c3f19371012e) (ReplayFast.packedGroup 6 0x42d442e803708c605cc1f845ab83d60c4462641af8a5606ba145d1a311460a2a2d3c0011841168e1d98006896304cc25845a1853a0a022c9c0b105e9163654591f714dd162e6e4824d1ce5161e71982e11c290c1e3c2877d097a0c1a2c1c5dd069915f62be80011c3915f61268f9c8af71efc1a6457793e233022b9c6a7000d0a9e2ce86f1054e473a2b8d421268631921b0c36106620cbc55e4569931e52fa2b3c775076d157e0038286854f1d343a18677054d157610380e6893b12740fa45538dea4c2a2a8d371250a4eba2a7c5810afa227a29bc7b10b3a1d043078661163a0a9a287c64f26e500ce28780328a4326c478d43f387e6445228dc7b11d19146610184e10d5a0cf487745158a4655fa019c4ed07ea338c01984808a1f0fd43bf878b09da28c2285c00101f10dd61ba8ad68a130ccc99045058efe3522181c39f06061e2227ecf9904aa380208fc1e5023d0c1e183822e89df371412a8e7e815302a409644cb87260a1a262c4512a4912762658c28893313e44f744478de2019a1f9c2371bdd0f9e6dc95668787169437784ef15dd0efe2ea950f08490eae14d8ecc87530bfc9cd9322874b2eb486f43918a1a115201cc57d00710df638d943a865b0ec426c432585b60bb470e42c985fe42da151ce1b1cb5096e326872c84a71fdc44992230aba131a08fc1eb023e032a121c1f9077d08e6137827e845717749a642138262084a113c9a32ae106c63cf8566834733e447a82371bd904ce6a88c3481a70b6c75a40999ba60bc4709404180824cc4245855e806b479462682a2803332c4553400b864a2b32003c6270002002c04c859b000e00d413b800f01a6175409983c72ac2202c0ec8617136a26ac00c83908267003c01a8277000e026400580d30baa15842cd85dd0252185c4da81e10472172c1b886030266068c3148c890d061a046a78535286e2dcc15c832d11c1068e0f08561047217542ee800f052a089c20c824307c650dc5b981b10346501c15c843a844f353c726830928ea36ba099c00f006a09dc0038099001617542cd89ab0bba1eec381868303624094a8d91e3069504a616480fb849636b2069c0990b36001c30f82fc80170264003803504ee003c26d840f082a1024069861701f617544f086f10dca1bdc27884f304f609dc2b08129017e0b241e983210266478c1968333001504ce91281470012501c21d41298c2e09ec13b8393025a04a48f1834b137d04a688781dd03b204b42b0859b0b96003c85b8ce1028e524ca3a9515088e127421d80a7025a03844df8df302660b043768ee31b562a6207dc099001e00d413b800701a6166c20a82fc81a710542cd86110ba6198c3308561052a368c21591e503d632f204cc001013102460488fed04a63e9a04cc007048d00668ad839a800f00d430f83ab000e034c00c83930131034e37991c28133000c003840f080a187c01a844300320e941c383b9077644cc226812d01321b9c1a080d3025a006489983bb07720e1c1d58001062e09ec09489d1044e4bcc82a825b01f5089e66f822b0696311c1e140d382f6034c1a58cde813300d4001861f0756001c1d2866f081e44cc1c384050886168c000827b04ee180c1a483a9225213141be8866800f187c00180350756110c000827b04ee003c04c8393000e00641a1933d0dc629fc86d83e3083a1f6c1f386830b91026630f8003006a0eac221800101321a8453f86f5044e383a04cc0030c3e04b422684430002006499f80990682383c0bd834b1ca2160a04cc0030c3e113400c812d00020d2404c841d1c1e0004896809e81334cfc22180010806026404f43ab872a1d5c00c431b9caa3a6c06e8ff0845727ac60e8cde8007187c00140358c4e13f424c80350b42003c0008c5f1cca1a849d8881d0386256c341822b0886113422883e3145609f41348d8706420b0418d812d025e0ac400a83c30466274218dd56d07e508ae01a93b109fa1a0c40e86a100020eac24c85a1001e08ac09680b104fa0c6c282897f053606c420f4505903a000428480090a091426000812f002a1416119856086371a840008504845700d462f800f0b42070c40e93b1000213f418d85090a1609e4050822a8a17000430f803506364ec427e868309321a844ad8c5f001e16840e1827d04d2361c19080bf0fd9142624c8001006a1a84282c6f1048d140600d817d04e513f624c861f006a1a849d8895b0d060f44a3383211f3e0b6c7c34499806a187c00184510d421bcc37793b1088609f424c84d18002383a24cc221019e429c43e40358c3e00d2078c2072406039a02ec0dd1cc500d602e86270c3e126400780030032168c228844311d2452c3dd812d089a00041e2827d03b207742fa80f10baa10144ff847d069600d2078c00f18fa100c23e834b01e1068e35c81471b0e006c2d34035806a2fc40d14499801e12644ad80bf02e9133e14c8c0c8933186430885dd13561c02223c4470932150a266cadb15da122451c44c1978e2a3c2448bfa88530a7c0399012864710a419144b39e7e54da256d30d053d0c76390831c87170e2c30444ab8b1a1742254cc0313650ece00083b2894f087c38744a1801e1a9c4fb44858f52257a241c21b177911fe2c08b6088e71eec3cb4465870a235a229c78b1905072629481c88857087c5ec41bf89e22dd20c8c0eb0b55))))) (q (q (q (ReplayFast.packedGroup 6 0x48439e41bb87662ad452b813d09be56520cecd7901ce0ecc52b80b309e23434ac18ccf15c20f945a8845d084211b2023cb43075a2ad407383b314ae02cc583812d093e04946fb861116aa04fc5ab85230d6e0e6c38d87af2b1a0e7c34886990d36269c64b898716a22cfc5ad8c5b07ca011a093cb590766295c55a8201020a0ebc4258803108e1fdc0dd8b07025a049409f838f16be049c295846501be06720ddc3b3156a295c5ac8007040204141d7884b10f222d442388270fee039c1c68a6516be02c40dd86910382148c6d082f716b6136c11541c1956a039c1d98a570382425c090859516aa07542789583199e2d6c1f28c5b16a106ee9f58b5719a614e415f81c102420bca082c37f07022c1c5328b5e81cf0ecc52b80e704022ad2073c0e71569040e20482cb082a1582073c0e71692094c0f88b5d0766295c0818b55020a2d6410b805b24721fe447881bb10422d7a0ddc9ed16b904160818b5503e22d741d98a570aae1e9427a8105090e2d4495288fd0992172c1f28c4518dd0416081855709ea2d5409e8b5d04a649a498d8105116201542e588930c9a131a081c1bb11621fdc08141bb96ba07c40738b4928b22d6427187a50766295c05994970da62d44291863b07ea11ec2188b57129614945838b5f072e186c1138d82820707c40738b4928b22d640738b4903e22d741d98a5709c610f42f08b0681cf094c0f8864b16ba0ecc52b83ad040e1e9c0dd8b590f7a2ad46cd83b700b6211c42587f70fd248e45aa803309da2d44af494c7016e148c58380e718c214cc5af8b570706040a0ddc88f156a2d743d383b314ae081c1d6825303e2366c87f89990cf60facaca805b08fe212c2438b550a46074409087e916a2039c1fa808d031e45040dd8b0684a72ad419b8b5c83e32ad412983b314ae2d6c0f88b4916ba0cf412d8b590a7e2d7ca3394fb09da2d54a31851884a707c45a48b5b0766295c1b0825316b2096e447877284a72c1c1b08ab504b62d7c5ad81f116920ecc52b891b108e081c24285cb16ba0f8463084db09da094c5aa425b96b607c45a483b314ae246c42288c31086081ca3385ef16ba1e8cae7838316b212142fa88bf16a200cc6338b5516ae152c35685190a52096c92a45f58766295cae78b590706081c3d185330c922d5c2a485f5106112165ad81f116920ecc52b891b108e23b45ae87a327ea567c5a8803316a90d861b081f196b62d7455a8337156a07c45ac83b314ae223cac588b3118a22c4476848b0cb22d742e684850ee21b6a0f8c3b314ae2d7432d81f116a1196e3e08b5d2436319c8db8b5f16ae2014583465987662db2329c5cb09a1194648e8aea8c9b0f9420e46498a4614cc92a8b5681eb169c014802d01e918ce9668bfa8c230de459c41458d6e191c88183f50eca0514308853480cf019c3d8862287c31ecc29d8633233e14ec3d983e10ad6486ca43834d08220bf2051c0a31dad191617890088c8319042df82df0af9190617088228c732324859888b1efe09546fe4633881e15aa316c7b3245e4aaa1abd0fb06ae05a4593435f85fe0d7a315c12d027d1896092813e8b4f169c33342a78b4e0a9a29bc5a70a6d0c0e2d383028787169c1e143bf8b4e0efa08ac5a7022914762d3851c804f169c01341ad8b4e06b2311c5a71a9906962d381a48627169c18941df8b4e077a0bcc5a702f105562d38154861b169c18642598b4e0962002c5a7000904762d3811c8907169c24146218b4e307a30cc5a7129d16462d385908c2f169c3c046118b4e1d42307c5a70e6501e62d380788c13169c33b45b38b4e16ca2bac5a70ae9141e2d38506884b169c21243ed8b4e0fb21efc5a707bd0e7e2d3839e83eb169c0fa449d8b4e1272303c5a705361e32300c40308a909862d3821d04c117ee5f88dab0c0e2fca2fac6c704b5095e17485be848b3b1c12a8dd28103169c0408272847f08fc1228dd2847f095c11f8dd0824f14ac09345018fde56b20e7c1cf101d127e09e87ad09be19d21e6c24d1bbd0b2e31d9311059504fe09f80011bb10d56075859904e61c8428041fd8a16001a09fc24d1d71040e6bb88451186212c420880303fa49544d2921d0a0620c41e6806b21d219cc0818d9d119242d444393bb093e02dc1aa813f0f8917be1ce83a31691173e018802d08bd15a619b92e48647083c1a1400b8646002c57140198b9e530400c40f981f2157a275c0070501000e001828684e316f4138447988f2116a065c0cb08f9133e74080df1fdd037606e80e51d310f2e0cc8e4c864f100c3e9431b8636037c0728e8284bb2d3c1568a7882030f2c0804223864e088c12e44858f46249a23fc05b056e2be2122c2451d3d01be341806e87f3163c23f43f1843a15a200bc01707f1090e2cb83f083ff07fc12143a78092133a04ec001013906f60f281bc8573082424240638572018a015c393005503fe27580fe86d30e9c1b4447f8b2e11fa239c21d08e50fe600483f8877b300c1de45e18666244a025c37100950fc62c483f0861b167418645318a7620aa13ec599086e14c207cc28701f209f22e8c0312155173e0fc81fb03fa28d207cc00104f203e2148d123052106e6101837f2a8206e22e4c0071159170e076914f0cbd0db6143836d050116fe0008de3049a3b2a2dbc2d70af90fc635d8c2c837707940ee81ba82e7) (ReplayFast.packedGroup 6 0x177418b8c8f15ad062e02d81f9108e212c3fb87e90316069a17bc11127990b4e01886830ab61504661420da39e16743d88537084503d6096820d01e90b1629a86811d55082e8e8854281bb0374267405d882e039402e41af841606bc54d85271541095e17382568577145c1c842a7a99e273206dc2bb091608243d2805b09c60cfca1c931b1da61ddc0e881cb01b509e6092837f027d09ce87293ae84cb006c162827284571a0c1ad806d00360fc210fc3b30eae087c01c8b88843f00e43ac8683043e16941c782d3059e41cc00d86a30456116a12dc43302c5094e3bc86a2810b2a0c198804080730e3c532868305a60e5413a82cf0286005495d821f0072169422283e1010a012c4cd80b30432185a01cc68305a6006c3ac9073059e1d3c3a2821f08aa102c115803900960c0c18586c104ca20da01cc68305a609d41ca875908aa41cc00d821f059e08ac0a180150f16341c8f1803884571d3c3a28613134e0d420ebc4db09fd0756353800f130d02ce14480b3131d00e61a68039259d071e3a0874b0a6e1472008c6830021008601090b8838300843ec41bb804222ea0d3c02103ad034e010881080971d3c3a2839e8023004402580d2833b129c6c341938a8a0c4a0b2c9eb05fe10ea08bc6190465042631e83d12a361582063c0010ac102ee17f8d3080ef16ac85e827080b316743048598804300843e781650812031a010c077120a01640108153038101de05d8164804301dc3e9890d00b200842a58547080e24140a984e7112a114422290b5107a109c41440c780ee1f4a02cc0590d2e008205dc077081a1f4a03bc00100ee243448291a5033901de01080bb0826240403b937c81770084482819d00ef11442228861107a08ac414402180ee02ec0108059115606ec1ed85b510a220a44438117119604240634117915601dc2da8829022e06ec01080590176087c84c868303aa1ae448086eb023a1bac0b881a70b6626e208bc1bb022e232c34192ad02cb07544804117817606ec8aa82db02c9031e54a8818817701dc0dd85490a96031c41e811702ca1d5c05d881907b62144443849b0ce24ec208bc8f900ee22ac2a485470326094a063c07707b2487a010c8ab00ee15242a3825b00ee06ec06388190d0222ac2a685490042240408b87d30b6a20a465f939d07ea449a08bc1c700ed00860dd859d018e206445580770d0215342a485b5105232fc9ce8021022e449c219899b0762166415385bb09ad096e47c818f04a70ffc1ed40c780ee496c3e893ec80ef01dc455890d00b2094c06388f9031e06ec2d2854d0a92152c2a383e304b62c844b98b33166210c43b48c4684b715342a58b1f00662c92063c54d0a8e096c5e1844103761694620921107ea031c23d8c51001e1a044cd425b8a92152c2998c5300662f8a129c18904b61f3c13c88f90822241412988a110ba067419342798376110429c8541080629fc29e854d0a92152c2a38bd318a22ffa12dc0590376136c12d88f904f2241444088190a8229fa13cc1bb0a9a15242a58547080e53ec29c854117a62ffc53f8c7684b7062412d89050826240413c88a104a509e642e937d080e1f4a12dc4db0a46346c02c854702a62baa03bc8ab00ee24342038405120a095448040778fa6243413c890126fa218c43087d1114a21b403b8829088223e412d818904a5096e018854904b509e60188549082624140ce886310c21f44452886d00ee20a422088f904a6062412dc5d10ab6206464988ca84a715242a3852e821319e408484a2845721b421341c18a96151c44b84e6837708ac0e088ab0376113c48641bb845606ec41e81c111560f6c42890b5084e1124414422b8ffa06ec41e88f9045624346b388a527d908ae0e088ab11f206ec41e87fd088a0f2441441c18ffa06ec41e81c111f2094c40c8d67114a233c1768c6d05c20594457897d119507063fe81bb107a094c40c822b121a16d40e0882884571104115882883830b840e0422b8a9a4eec43987e304a62064178937704560162129cbdf121a094c4148caf088223e2129c54d277621bc3e88dbc845706242e841c7838e0f6a0f8c50d093907561278910837706ec0fe41c7a1da4df20e0ccef119506ee13c844b08a222bc414890d09ca10ba0cec54d0a96577a0b9c59d0de2177a093c59d28fa1a8432593c480cf019c350410580d605ca073c79328b612ba05fc3b3017d035e5348a6315222a2c2959028808f295c0738ab5008e035c6cd800100b61eec69c8b07025a04941278dde81af011c1d980e71b361eec69c8b07020a2d7c1c2812d156a049409f83871686295c000805b1be6306c6eb80d7068204ec59f41058766039c0238d9b14ae0a5c1ca8d8f05762d6a023cdf30766295c073810516b2011c245848716b617245a84047808e2c1c55a812d13d1011e0238b490726039c0238a1d169104160238b490dba039a023c0e7008e0ecc52b8ab5040204141d7884b0a2a2ad40938b0701ce13cc40186930a6626dc5ab41278562039a023cab50766295c5ac8201020a0ebc42588791006211c41380e70166001c0938b43008e06ec5aa86b7033a2d7c3d7871729420e7a0cecab50766295c07381bb16aa13c435b8007040204141d7884b10f2211c3fb8711016206746d081c716b61a4445e419d8766295c55a85230a4a2d5c0ce81351a22)) (q (ReplayFast.packedGroup 6 0xdb20fbc5f90bfa10920fac52105c203120a0c241028107b62d1802d006205c414341e997ea0af45d2419985aa35b20b8d42908bd058e22f8d5708b1050e2e98d6881972e1c00780ca811713cc045409b88ae11641088542810f15840438dc90ae638c40a182751c3e026c9128009002a0bac09780e0813715840438dc90ae638c40a1827508e2387c0b185bd0d4e003c31e826b04ce01643d8809a82c70bb471941439bfa3884093c64b21ce21644684087810e187c96440878d4e02342af8561011a09dc8d480870f7e3a34168408784ee013404485ff010e42dc6d98ca90b3a161a043c63d04ce25141cd40838106021c0fa411f8efe4b4a087c371070a452c59b40d582d24ba2054c2df1ba501c69a1951b090101be23d80cb02223be2036c1dd2b8d019e34b828680a3058c23e86810d06047a01dc13f05ce402a01bc683043e1a9200ec01d1a060f1c00e81ed1d8100861179319068900761e3801d1fd600847d382e905ae0b947f88f911f761674037402980a24f42010c021000205c41cb8419222a0e5c0cc8d99225a07a423a80670e29008600e8feb089e113410a401d800200ec01480371f8e05c47f38e0907b600747dd82db1f2201c448a401d90a2221c379859d079e172c1cb8fe9003a3e4433c8c551972324c7e884bb09ee13ec2dd8021051e3db47ed9193283a19f423a814280432154871885119b202a47f790e7275e043c3978020805304a47d3803b0b3a00a416b82e51f223eec088868300da0ef406a403b9fe23c3c7f881711fce0e5c7f480371f8e0f6c42b88c105da3eec42a90e30ce6172c66c803b1fde1cc42f583dd12ca1b2436585e50bc6008201dc1110e1207f201bc523006e00c40b884510826110c202940706c900de01881711fce0e5c7f480371fe2104c2028fd10076049c62a8362824f3fbc44490e302521bcc093806680770e5c7f494070ed900de7f781711fce1a4433984131c120ba47d3803711ce0bb42f58fbb0e2a1b1448a8111006216f417f82f7054a23ec8f2822e806f05c47f38397082638241748fa70ce63fa4432888d080a3f4401b8c55097212fc7c8849b07de3c9c08893d109ee13e42309323002600ec7ed417183ee3e9c17482d705ca3fc47c88fbb0d02087c0b841f7815207dc4e48ff105a627241a842d39fd63fbc3988fc707b6215487182ed05c24ebc7dd8f9112fa3db20fbc2d303ed0d461cb840509621c52169c9c91f4e4dac16983cb1f8d0b4e169835087972a547ed8fef0bce329427b83db10a242d4216806b19d239e20fbd42903ed0f262d28766878f00042d443c18a9e468a1cbc0010b520e5c38a8001078204a437e8832878300041f9439780020e441988ec103da16a21c8c00102510d8ea038f9086c30a5c350435185ae3e42198c12d14ca4eb20f6cc81024207b416f8f91003b087c00e40a9800e02a42854329825a32b407042118a821d6c3aa8210863f0b847cd4309861200047154309849a3eaa0f5c1792449077e00a95ac8287012c35040f594e232b415e94e080cf16f410d81df00cd01362de804d04660c248628001063e03d407087ed05be093470a40f58b7a01341198143244a07ac09687df01ea2994350860709d50c7e2de804d04660c2486281eb03b619042d38031065216f40268233028643143ef812d000206241ed885b0b161f8c1608096860b06840d581f48607514c31542a185e237e213dce4b08c63922136c2eb05da16fa120c2e90b6d08262448bc883c3114ca354187a6220c12013c219004d05e60bc800103c105e686c87bf0f7a1df4696863d0d4e05e4202820907c60904009818684830004007946b04d9082686c8d2d02f210143de877d0c7a1a9c0078877005e17b20bcc00121b21efc3de877d0d4e158420c909d00a2082413482670532090405880af0432361c32e8178848300042b082091a5a43643de8419213a1efc353824104db119c56b82c08483099c6394209a1b200042b085bd08321a9c3bd8573001e0f2c6a785d90d1a09f4a67415582aa08ca0d7c2090b8505ee18f90e681c303840008dd681c3093475b40c18182000407083411ad9038613680c109a205ec07081af072a1eec25e83870b8906be13680c109a2427407086430f760f140ee848081c30304268826d1e6608ba060c0c10f7606bc88781dd01c209b4000848126861582060c1af01c209b497085bd23c61eec88781dd03b60f04799909b204a11cc3098c4f22a20c0c13a80c0835f09b43dd8341047e3ccc0d7423f8ae643320d7c341216e038421286fd04f6003c13680010f7634e436e85db0baa24a44d68723126e0a840d7897713a1038613d826d0c761eec69c864701c20d0485b812d00020d82070c27b04da18ec003800f0c7e278488086dd0c8e1eec69c878b0002443c0ee80e1025a08fc9a182712a2a1a0c2fd85430b7e0ba4771423f847e375c1208ea084f72f3c136c3b30f7609ec1a8834104da177425591bf045e1342136c0010f7609b469c812d066109b63dd8d39025a09b400087bb1a720d86070833684db0d443dd83412b5a00541368d39210e1bcc00080e10b7e09346ea435180021eec8f683c71ada17741a5812884af095c1b14337849a08dc6e8433181c20c9e12783cc84f70004003910b04f625a2005c48700150c2e53286a0860716f42cd842a834f) (q (ReplayFast.packedGroup 6 0x3572042c8e9025a035c36e83ad1aba0214074c0e91651021606b86dd075a357447481ff0f76023c04280ef0182016c27880f1008e051458f822d0fca21d462d83e529ce010a078c48b0f7603c405a82b50c62122c02d81af0b961f22078c341141e2c2a077c08501ae23a409683ad1aba000404780c100b60364702818d01dd021606b86dd075a357447481ff025a03c41ca808f09161ea41d68d5d0182016c08787e911be046c042910901ed046e27886b70f76172c37f8f35103a0714329410f81da43f405a80f782362c7a078c3ad1aba03a609280d881af1b741d68d5d11d207fc0478a8b14921ea40788a910a5604b453880e9027e03dc543838714d2035c102834109b631ca07bc52b0f520eb46ae84df040a0e1c53440f181e21c7447487bb025a29c492e8047018237cc132834114c634c4ac840f191d229a4524812d14e20de41ca813e81d30e1452440d9818203da047c10f00e301c4078808f07662a345fd833515da03a4a70805b0e36168c1ca94cb044a148c5fa931302b901c60878bfb066a03c403887b5011e2cac5f7816b07662a340fd8aed29c2036402d85a306920e541818379171e1c741c5925d20d64aa41538047074602d40e0813d17ce31a494f9433073d043e04783b3151a030457694e1025a03de02d80011ba501c65f7808f16562ff41c2810f17ea1e7c03894e101ed04de096831a821f03c404780e909e625dc40040f1876604da074c08f0c661a8409694e10b7d023e57683b3151a023c5fa853f17fa03a40878ba681d3023c9288bf4811f155c0788bc5011e04ec79e88e917f629945fe831707662a341008071036222cc3f388b10fee083c05b805b07fa03a4090808d072605448de852306f62e3a09dc8e92625023e5d383b3011d03c60788277174d04e61d98007099503c61d680f1027201c409d8bef0a4a0e048fa413b875a155c03883b3151a14e490a921719fa2e3c9cf943706ed01c61d98071026f2e9c0478aec821f0ac45fd836517ce13849b140f1974e0cbc576407180e203c45fd40718dba0ecc5468aed00b60304000834b1be6380c1a08b7b1e66011c038828481e30ecc54686c5021e038c078410f95da0ecc546810f24362994989834b29c204b4000805b1ba6377415684f5023723bc023410f97f62ff43cd83b3151a2bb410086330236155c99f9251021e14cc59581c917dd046e5768bfb07662fd430a8b2b000e0a3a078c3b3151a037c00080f114ca538408d40f18d4218cc70940d9825a5384070408f951a016c19c82b7040e04dc5fa90ff108e212c40a87e9077a023c59580f12b2a036409cca6517f903c6546805b09b64c4ca1b8929199e552c477823516f6011c329822281b30ce454682b7026e081c02d8bf521fe212c3f483bd01e2023409a813d17ce333c98983eb0a4614942d1866d17dd023e546813701e20eb415b833917ea43fc425801d01b2200c45a839d011e062c1c18d050a56072c0a68afa826f04ec5958139026d04ee5468339056e081c29f8bfd0f420edc42387f700b60ac45fd94fb247213b45f34139811a0ce454682b7040e0eb40478383281e212c42085a302722f146338bef067a21c41b141398672503c02d82b7073a2ed409a813b027a2dec5f386c3071104de19c8a8d056e081c09b87e710920dfc1d74137951a0adc02d855d03a206e2078c05b06720adc5fa87ad01e2074405a80b72b2a011c5e29313286e191c494408f951a016c5d38339056e2ff41ce89f9011e189c1d08bf521fe007406c818b026e04e43e288c90c1a0f0e0008e10877b2a345e2834b21f90e86313808d0a760f8422f4389894213b426a84950b0a2fbc29984a508b6117c21b8ae0850702d414140c1818202fa1b1c33d0a0613e492a431b870a18920ffc1ff071232aa02ec09900ba0bc418d4265825a29c4070422d891243f208dc12d1ba501c6116804900e1021605b862f035d01063bf80a10c4e1df46c3800f008211ec988811b08660444132827f043e10ea020c77d0f621ecc05087af0f6a299400e83f70082361c042837f1f3e087c2ad843a867b0d8c6bb426ba836192c266848909820cf45cc4239809a1402081c5dd020615ec866407d8ae609fc6af8287041a1a9c007834d06921efc1e288c703b252fc11c807c823f004469686a080231a9c007861d0f62174c3af827f002218f4135805880230e8430e875f0d4e003c143801113461ec418380bb073e047c6cd43a18c3a0a1c3af85d90ba6363c3d883a1128a4c2c08f834c87431a9c00784a90c7a0162106d5b50a25004653286a7001e1bcc096801104190e5e6cd8179017d0dd61f1831915c10ace0278308814b18c4159409d8292523404e80a4840b08142b1911d0c210d9627694fa86c7503490e4239858e08e40a141bb91da06ea1a8c24f1cb10b7600d82dc84ef0e4c13b41158aaa04520d9c27f03660a021a2c4051ab1018e19c806286570bb484840d586f203520dac3850369036e2e680da85f3002417c43198d760fe200bc015002d090e2c0824285170f841d040478766011a13ecc5d04f9080e442828a80c7080c03141b9865e06e216ac31706e90b4e10e83c285a3093488f40358c7a00d2005c31900160caa15ec1ed280d08fe3df823e851f02c42654277816203e2120c43d0699085601883de842316942a941fd8a0e) (ReplayFast.packedGroup 6 0xd4499540c1825642ac1fd84f4815716f40f585de812311dc1c6818680ff02ac010c0d7078e104c03f83f30122270c1e380770b3e168c10d85bd01820a9401082ff132e56c41dd834c818302441e386f9138643142de821b00ee167c2d18031003a03a450880c080ff01fc06b40e982220bfc2ad88fb0646045206cc6932bd20a92048c01d0122104c07d40d78002007412685a90252376c03b82f11ca902de126801c81570074000824d1c8d028e9de8f1480db15ac036856c804b0094187409b886652da04bc5dd0f7644f4042407f8d2e03e203bc059012e01fc03b86f30b3a4c2c0968cec812f01fc07586f300b2167495686a12552070c3408c6103ae013c1a384d503b6450a03fc6f300fe0e54350409583da0f7a03fc6f3069901de379830a80b3111c2d185d3082a025c00786f100fe163c341807702122b3c02c40778de2026c2048095059601fc341840f00ee115422f8275041a3bca04ac07f0b1e1a0c204840f00ee1054051845508be025421881870c7606f418e409584ea025477940a38de2026e8f0807c80ff16740ea825280ef025c00786f10b3a102407e81c700ee486c3d9853b08aa117c03f80a302e651f401e88a30b72012c04d40a3812e003c37881c7082a28a428381430cd61a0c99e810880ef025c00786f1038e01dc2dc8a2902e501de04b800f0de2071c20a84470f62141c0a18e8d0d021a0c03b83491a5613d204ed4670039026e11287b3014610fa03bc5890ac204245148076812f03f492584090de2167435192a909ea165c3408d97065a076c04e40958ac2434413a811e8083389c2d18e31012a101471080411b920f6c42d87e31c060ecc160809b0cae025c754855703121184043834a8137389c70182c10cae33ca04ac5a31c62389c71180951c42103c184809b1c5a15640558e1f0e6e389c70186570c1a23444418493091a0b0423184451c4902ae04a8e210b3a00dc70a840f0612388c2d18e311c4e02ac6f4896b1c521a0470183b30cae0e5c04781d5118d02ae04a8e210136389c026840f0612167405580b7216e05e498883b3234655fc1a540b7845220941e887ef009e0f8434e40ab8b7a08cc118823902f2080a04dc0951c42388c2d18e311c4e11042278e251b92118c16090d6812b168c7188e2707b2106437883db10aa438c70186a10cae4f12031c405138101060208e271c42389470185a312de38c2020c0b10156021c007859d0ac20bf42de804d0de21bac36f84190426047430381bf06a5009e4c582808013002404a804100c60ecc01340638c4e29943d8862d103e05b404d4041a44a025453280ab210e366c21d40278c4e086c2de8063130229948d187af1796467c40f838f004d00269128009216e4d0c04a821b0b7a018c4c080b7098a02ac3d89467008102de3139225002642dc1b682810bf230e44a282a4812b086c2de80631302168c91283070026025405b91a30f5e2f2c212838f0fba131414040b780261ec426281fc812b160c03191a30dfa084a046c39524bd018e031808d072a086c2c0857f13c20d32031c0630b02023405b8073012a01342cf859b285230fc8ce845f062209d414a40b7812a17640468395017e2ae204ac08d072a16042bf821b13c22b5a046c06314ca1604214854f09a5018e1d9859f0b365424098858126861064912838f001242dc14385bd00c60e2c36a9467138e0102031c71d071e064202bc1a7009900960268310800f001c532808c800f02340588aeb00ae02145d28a8b03d2001c5c68bf90caa21144618843106a3644046808f0f5600942918539036e4d6c5f6860306b248b2012caeb00ae16bc9cc8085174a001c5fc8b8d151607a4007808f02420cbc32a88470fee018c1f485a30b9e00940868ccf17ca04f439e40638242018a02bc085174a2a2c0f48007171a2fe432a8843106a212c3f48d91011a062410389f3011e02c405b8123012a2ac41718bed2682518429c81cd0b46035c91b80ed00ae073a06bc66d07d1025605b8655108a230c421883510961fa438881890f56081c0ac873b0c0a0b7c9a0946121f605bc29788a1115242cc3f18263012a0a0a05bc32f0caa21144618843106a211c41387f70e221eac10380e1016e056439d82f3192e16fc29182bf16f21b8c68883150442018c02d864f140102de170934103961cf2046c007010a2ca40468bf9073604dc575408d811e003c5458085174a001c5c68b2902be07a464a8847109602dc04688030fee1eac3138aeb065e1844092852308fe018c39e84db07d204d409e845b08be2f9421a843306e902de5d28c951096200c0b48a8b040e06540928aea800f02140478a8b174a1eac0f48aeb065e159c4219123016e011c8a4825f01fe02d44258803073a001c594812d024a04fc1c78bf9036a2fb439380d701b204f40c540d79652023c0428ba50f562a2c0f4832f0ace212c4018bf9036a2fb40968125027e415466b80d6800f001c0478a8b010a2e943d581e915d60cbc2b38843224602dc023914904be0e3493b40b7811e02145d287ab15162bac96180b681b32bac5f280d709e2552a06bc08f010a2e943d58a8b016f0d2c5e180b70985021606b86dd075a3574474808f010a03a406c8b2514d604f4ac588b10fee016c28440d991d20eb46ae80d7025a04941d680d91ab903a609683ad01d2)))) (q (q (ReplayFast.packedGroup 6 0x129a024c049247602aa024c0790092011c15780708093029c024807900f9029e0ca8047055e0124238808e809301e405580a7087a29941c6804705560ab40e5814d0212312c08a8049167a17dc2b84049808e0aac05580a7087a01e4156810914ca072c1c6814d0e220e8c0cb8049017618d400b8146814f029c1568046814f029c02340c180f20d32053c0ab0556029c060810f00220512060c079066602ac15580a7026e004407340a780f204d4155813b066a1a543cd80a7018204940fc90210251030634a8335055601243cd83870292046c35680c111d612d498f947b023d030638883a3106a034c1468176814f0304053804881830cd403c80c1070e039e1a68328818304ec39580ab0736516430a812281771e6c35684e1037615a2055c047055e023a041c009051501e603c8d85010901ee16682cf002a4f2a03ccd85017d015e2d794b70259012608782ad156500d60d9812c802748ec005c049081e10542b085d30016015c11980130c3e08bc98c892f189a077c02684ed0812176400b8a29006a136403c81bd087211540d28c2a80f308bc6268159022e0aec918815480af103c20a856109da102430f85d90ba6005c86f83a5253e51d434681910c6e19ac3df843704fa06f422a81c102b207c2005c049082a158427684090c3e17642e98941002e002c86f929f28ea18dc33587bf15ad002e002861f045e4c640054049800205e40c28560802f48ec30f88ad002e08fc1a640178bb2012430f88ad0c76005c00080ab0ac1012630f8103247500ae2ec85d300921bf41a687bf00ae56c431b947503aa4334ab18a2907724c641a48059081e102403c8d250296090c6cb83130106079403d802a80f313d449c80e680af1bf403e404980b21bf4207840906924a7c27a834d082a012402b801102ce029c92c805b02d606642df4057869a4c6410b83490f7e17640e695b103aa0b1c31b83010102558c05d834d2632011c99f8557000a192c14081a308920f6c429887f091a124c13d82ad00a5012603c89c7082a158406080491452015a024c40f018210542b084090ba617740b184ed01f2012408e845e82c7177468b40c1882a15842e980c10f7a421c74682308183030420a85610812174c2ee908701f3103c0b18232818310542b085d3005a03043be877f210e08c411988770339030620a85611d1a421c9124079881e01e422f8079267e10242ee80b1005a28a406040798d2e50a407c4057805a16f40d4819f00ae045c03c86190339047602b81ac8107116408e8083033614440c94119823200720f5ccad0be604fa04ec3b3013907a61d9826a800f0ecc00341e187660992042c3b30109002e1d9800a801f003c16e406f801e01ba028c00f00a1075e007825a83a3003c0f740f5876603d20e7c00f03c107360078a1081cf0ecc0734019876600620e5c3b304b907260078c9a838f0ecc2c641c5801e1d72079c00f01e5070e1d984c083830ecc1d341bf801e0ec20dec00f092101d61d9807483730ecca0d41b1801e25e20d7c3b30695069e0078e9c8337003c5284199876629c20cbc3b303e5008e1d98022832b0ecc6cd4191801e1c8a0c6c00f1359062e007871682e7003c2eb416f801e26aa0b6c00f28d505ae1d994cc82d3003c4cd4167876646520afc00f13010576007897a82b30ecc10c4151876628e20a6c3b314cd05261d98a32828f0ecc53641458766290a0a1c3b314f504ee1d98a48826f0ecc548413587662a3a098c3b314dd04ae1d9846682530ecc5434127876629d2091c3b31515047e1d98a3c82370ecc51d411587662982087c3b3146904361d98a7282130ecc53b400f8766003a07dcfa104a2381a063c4f5056501861af80ba804f1cc401340399c7203ec01c8e350b46390c0638e1f00ee39140308e3f07b621548718a211c09018607c80391c6a38e42d18e43089238dc4b78e0480730184301828708a2390c71c8e050cae03ec71c844f088a38fc71b90e911a2229c0848e4500ee387c01c82e7027d0426178813f081e270c71e8e3b0ab213e429640fb816e093c70240c784963812030c5a31c8500e601882d7280e385a008c0112475002607d8039001200461ca8011052d00e600080fb0072018403b8059089e0dba004c0fb252e00242c180c681ff031404c82f105a103eea4a803880c3016403b817880731ec430f8e8d0c3e1ec4353800f044e1d8487980fb0072299491d85d30bb2177402c8a290cd63184138814703aa26243408059025a013c26a814900c200040cc87ec81f701dc91d40d18d8a13a205bc0011c8209347e0407f87ce023a013c27307b500160008027000a48ec09483f3041a16f411782ff096d009e91d807707210016002801d0c3e009c12680011ca5009e03f801d04ea0004093824d1bfd00160008005247603ec05b8e54800b48ec1c88001000a0b841f990b705fe02dc70c40058042187c28d923b0c7a187c98c956314520a0422f881b04d20a1c084840902f2329c01380d1000a082a013c02701fd042630f8027050209a498c931101ff164c06140fb81fe007403b80fa81ff187c14384130bba4a2207ec5a308bd00de2d2803681ef388c2318e24807700ec17282eb01c103c64c582f481df065c0cd8167119903b6190878b028e170416a40eb825a194407040e9843a0efc392927481af) (q (ReplayFast.packedGroup 6 0x16427740098786002402a80d68013004c2048fd700163f3402c900907b6214400e800904a208ec7978017009a3a0403482ed020a3ddc7e18fe3011204b4182809101e1005e004802d280e0c7a009c00b0012004c34b845e8027005c00980dc802f3fec004815102ae3ec4a1480771f860bb48044013965a0022005c4051fae0074005844f08823a0406e8fe3020a01ac3f080928017001400e84051fae00242078ffb0062172c800800b29f6315c031869300da42ac02280751fe612e404781e927ea2efa005c005003a1014004840f001606bc2cf8113080a103c01880cb086210cc1a2808527c1002e7fd801d0ab23f5c7f984b9000a2f9463b81ae80130024009900500163b22009c0011cb100467648009001701dc32240099d920b9c7d84005a476177400280110d42001400095b50092177405980090c3e002c1a4802b00fa44cc0968387167a013c67b81991d85002e00295b30c6e56d402480b30012187c60b85b1087500162ee834d000a002c2ee80130c3e002400b92990002328402483d28017177456b4005818e17742078405001657a42208ad7000a005c0048087061201d402d80df1d0e3a242318ada818f103c0bc85dd000a005c04e8309009e061420985608167001400b9259016648ec2ee843d013a004a059d23b0bba0902057c3250071002600080b10166187c91d8009005644ccada80490f7e17742ec8077025a56c40ea80a1015e0d2418c804f02ca2652059d23b0b0600266c28008813b06e45db84870675004e00580c68013004c00486a1013a00b4052d4070281027600486a10876004e024923b02f2004c94c80488027004c27a407180e2404a041c0250105003600680aa810f00040074085837e05b2007ce27048e0214710800f0b3e027405282570062039c088835b00e64b9c2c7808701124e3c1d581a6810f003c06a8dc9010a38842d180871c66060c71880b31c49035604e8275014902760438e2d010a38842d18e311bfa03546e4809d01c211147128247001e38cc4e18183093238a204ec09d0242095a06ac5a31c6237f40438e2d01aa03840c7855102f6060c3278e33001e38ba06ac0851c42168c7188dfd0bd202941b880871c5a03542e5840f001e0c247198559030631b494388c911a2038c17090b3114e270c20291650a5a38a471190fb0ce60404963883881ab021471085a31c6237f42f48e2f029e232431c8df521660a244e1934322ca38a4711834f079e16b49c68671058601cc70a40b39a26101407b4087810e021471085a31c6237242208e251c060b0432b8d9c810f02142278e20810b02142d18e30810b0f640428087014b00e417680a4810f021c71682751bfa009c052c09d1c65021e05283d90166021c71982ed007243d407340b387b202160428560814b095c04ec00f048d021e00784491c4a179c7178e210a1e389a042c6031c0601e4024828705020a641338247001e013471982f101c20c14043803d00e6039a041c5a300fe56340c6870c80ff299403c8025025a15da021c0790039009634d8a650f5e02140128043014a1d6404e807f010617ca04ec0a50a46467c01287af008602141f686210c262994190832901d607846d0809c814b00943d78043010a184c1908085004a010c2c885a30f5e1d84532919f073e1adc310861306120dc4096832901d629ac070884f024a04644238ae7105a52b41c7811680ff020c0874043a33e1a6c34c81690b4600943d7807f0a461d841b88085016607546d4808f008e18a4532872b253606bc00387a9008603541da80a50276210c05a92372246154414940d586e2149c9048db71096210c43c912301aa050c23789ef24f5035690488432246212c3f491f1113a092447140438d321a6c0ea808f000e01fc29180850166011c0b485a314ca04c4aa38b990fd6326462d842107ca010c1be407f810a1a6434d80b303aa36a4047804702d2299403f80d5233e4a6c0d78007038e1ea493189de81ab01fc04286990d3607540478a6502762c5c6d0919f165101fe34c869b03aa023c059804702d20214532807f02762c5c58f8207021e1eac24480d51b1a2ca206ac2b90ac901fe04286990d3602cc0ea808f008e05a4532837f0be604c45cc84891b1a01fc00340838c260e7c1b4826f02dd01fe15c89de804b1c740428a65004a043c2f9402594ca1d14315808514ca01fc012883510861c743a28651023637cc427407f804a20d4421871d0e8a02145328083025a006408d808f021e1eac09f80f50769009634d815f0e321c6c38e87450e861c2c3c2808514ca1ebc03f8115025a046c087813f022e03541ab82bf05b2020c08c811d00ee009208ec12d027e03d47cf86f50ade076c00081c90b8e1072042c011010901fe38d871d0e8a1c2c532812d0236043c09f8199022e0d5c16c807f206a122c0478173127901fe532871d0e8a046c08787410f0e01dc6b9807e823704b40f54119a93e2b0a08bcac9024a2c4208acba5165204b413c8aea821f0dcc1bf8b1081ab03549758b26813b35cc0474041800a0272007c07700810036006800e81a715fc06941098002397200dc01b06a9040e5c08cca81f307e49ff40e786ba161a069c58f03ad02ee89d8f78815707b409740a79e0a046476340438d6e010c0c584f103c6563428f82c480e30a7c25681ed05f2) (ReplayFast.packedGroup 6 0x3a00bc01705a2093402640178002026411b82a1066d00460008257049a10ea007c24d0496003a006c5a300c5001e03c8007087600942ed9401091d001e0f68079014a17542d1802b04b20c3409680b101560a1c2ba85a100ad0016002859f082602ec2098005000e103c2d184050b3e00340088693089e0a02008c079007e0f8c00e85a3012210ec140844500a100360158007800a001c006807907c6029421d400d8b3e104c00280ba800f001c2cf800d00fa01cc2dc804b011d00360038005081e10142cf84130baa01e4186801d0456003409687ed007e01548998387030e0242006c079003a202c1c681870119001e00285a3000e003413f82610d06019c01d400d800a001c04b840f080a24c46448017001a4c44a8588dd260a099c00881d903020aa4ab083e3042a2634190808d05dd00362cf80070baa00142078931002e05f464480970b4609fc13781d107c603cc3dc800c802f168c2028017030e09fa00bc005000e103c2d180172aa61a4a00bc08d03cd0046002829f081e0014003809703ba558400680cd019200c42539012801b023402040078b460a1c002840f080a167c0068361000d0036017815a800f168c6af802f079206c435085a3004209fc017800b088a006c027809d06110016010859f080a103c03b800500f6001c34b802f0b46104c22784450142003409981cf04ea1fea006c995009e002c899803303a606540084007802e00c400b8413080a103c03b859f000a01ec003802700ee103c2029407001a01d42f84027800e168c4ca800d0256002c89994fb0186065200bc41300ee167c002807b0b46009c12680b7002d009e03b841301fd001e0038027005a037c11d8e68805b00c4a038400804f001c07280e3057a042a003c36b00b9001603b840f00f200147fe85f108d2550a002c027080a0014988800701160232003c405000a4c4420785a300f201dc2098007005a113c349808c805b0264a7c803d0059001e03c807713d50016003800500f21be403b8413013215dc4f58061005b08ec08340058b4604b42d780050365001e03c8077081e168c202859f0826001c018802d025a0d14222809a800f010c2278693000d010e140818729f227aa003c0070916156465a8150806701b4220847d08f607749a9401782120bc46f040118022007400b86950165006600c8033008a04c2019c043006501162458026803300640038033803201140198d5d1752036c098403380d601bc044803300d101160868bb715a600ce02d80828033009c09880871752357402d804518ce00cc00c82b1162e2e845d1813d1be606d43fa80f8810f3574362805b067e020e1a68086808b00d45cc80c7003900665d5800b87c214ec2d1845f003209d429f812d24420774630921b001630fc85e8195008a10ea005c027025a009402c8ad7014e000405180bd0015006603f853b24361ecc29f812d003204fc31385050ec64a0431180a7010500662988d8d07c214ec03f80fd18c20164348853f243632b405f812d09b600640659413002a4cf446c846b172234da065d33d0075031e2448130816f195c013408583ee021202ac2d5053603b200bc055004d002e05b80170016134412a912d02fd02de00b8ec705d602dc4ac8f4f00a7087c9d6400b88360074005821100be168c00480270c9e2562005c5a30052031c709800b00a5031e00b80c184aa3d3a002c00501d1001e0028006817f0014a7040bd800a03d205dc00505f902ce00281c28123001405e408f800a470a046c005035d02260028966810b00144514083800a2c6a03ec00528f901ee00291a280e700142ef406f800a049a035c005177501a60028ad480bf04b42d180b1050e06ac05885a30502168c02f81b7050d017e0028a650d4220742d180fd0b4a00c416986a50b4e11e414e949280ab082409b401b8196034c988805f003500a6002801d0d2e023c0148f4e809b0bc400840298b46193c0044011802200044c24011887627ac00884150dfa031400283c0802310ec4f58011009a00a4709404d9f9e137479883db10a221742068ffd1fb212fc2588ff4805300140088ffd087627ac7e785bf00aa054c1ed885701fe22642de80290a9e243c2ef8fd901a23fd2008c04d0826168c008801d00d23a0c222844f000a007420980ff081e033c06c81ae80d315dc4f58e1301fe059403d834f06b602ea026d0070b4601340044063a9f200f2026c005003a193c0474045872a0114012834c808b01142d19267011a01161cc812d071e011401e8395018227aa022c5a3008a018c1ca80c10099018e3d7844f088a131461f8083038a18040c683d6809b1b142d180090e56000406281a307b60f7442b8579282901161ca834c807b0bfc03d4035800a02fa016c0cb022601ba015c5a30069009e002808e802f00042d186970015004e19583d505b615f2005c00900161a4417482ed002637147388e731cea11a4a148e771cfa009c737823b05ee39a2009c01300160b84176824709a2040c27e82f70501004e207800b05da004c0b880388027001400e840f00160bb41748691002603ec2b0814102ea0f4c17d835b00ca01cc3ee868b0c1e00f2009c40f08be50a49cc832b27a224aa005c00b0026384c00b8fcf003a0f6c42d87e3284a4f1a00bce13081e0954803401386620164123400b9d06))) (q (ReplayFast.packedGroup 4 0xdc418b801900120e341338023008e210c00882908013006402f80031ce200042008015000a33ec0048121062e002c0c481a1035606dc24b834d0686117403286e702ba0c549c782990905002e1b880230736212c395800b10061834305929b0bc6007c9e3845f0a4603ba006c01b00ee005c126824f0019005e00d80770006000400b84fd04aa02a200dc0030002027a00bc00313d601dc4ac40158006258a006c00300020582001c003000a0004123801500060014006801b002e00a200dc04924ba00f4268400d8006001400684d0802f000c2d2803700390056001801b002a000c0028469002d006e0018037000611a401a8003000a00040608098802b169400e4011816a02e404940038002004400a800300be01dc08182eb064e0912001c0150022000c000826d0aee093401c400382221f7c0014017800209b40814015802a00442d18d5f04fe099c00d8070802b012400b8011002a01dc164800100420bb40624021800224aa00ac01700220054088805f0752008425940158092005c008857709a202b400a8c148043000411e401da61601fca0040178022012400d817480230af4008801d002e01dc000841e803b004400dc0010ac2091c003c59d000e01ea00bc01100a6004402c83668023004400b82ff007a0e1c1a1400f8002) (q (ReplayFast.packedGroup 2 0x4a002c0030002003402f80050092093411b824f11e60a8c862869705020a64182812c800b003434b800d00be000c000840104aa005400490c505020214002813907720e1c040829901290026001800103e90016140825f001a017c0018e710002100412a8015000a33ec1ed885521c6216c3f1823b03da) (ReplayFast.packedGroup 1 0x5a3000200140074001800a000c00082470ac2001c0a0400580060004002800d00be002412680ae8013003402f80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36111 : (runProg 6 (evenMask 217) (s36111,get4 s36111 0) p36111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u26 (R u20 (R u18 Z875 18) 20) 26)
  have u2 := (R u26 (R u20 (R u18 Z878 18) 20) 26)
  have u50 := (R u26 (R u20 (R u18 Z879 18) 20) 26)
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36111 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R Z7562 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R Z4670 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨Z2750,(R Z6793 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R Z7831 u104 104),(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4880,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2028 u104 104),Z6131,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6957 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨Z1370,(R Z5053 u76 76),Z1370,Z1370⟩,⟨Z2313,Z6416,Z2313,Z2313⟩,⟨Z3119,(R Z7154 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4342 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),Z5648,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2527 113),(R Z6632 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z7440,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,Z7604,(R u65 Z31 65)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨Z1871,(R Z5974 u88 88),Z1871,Z1871⟩,⟨(R u102 Z2796 102),Z6819,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3742,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1176 u88 88),Z4900,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2108 u42 42),Z6168,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7056,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z459,(R (R Z4022 u42 42) u106 106),Z459,Z459⟩,⟨(R u20 Z1399 20),Z5168,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2347,Z6474,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z7310 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,Z4464,Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5732 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6668,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R Z7502 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7649,(R u65 Z115 65)⟩,⟨(R u20 Z976 20),(R Z4749 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1955 102),Z6023,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2847 127),Z6836,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1236 26),(R Z4983 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2204,(R Z6323 u104 104),Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4078 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,Z5440,Z1427,Z1427⟩,⟨(R u102 Z2394 102),Z6555,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3208,Z7344,Z3208,Z3208⟩⟩,⟨⟨Z722,Z4510,Z722,Z722⟩,⟨(R Z1654 u88 88),(R (R Z5818 u42 42) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),Z6711,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3300 127),(R Z7519 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3645,Z7707,(R u100 Z180 100)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4827,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1977,Z6083,Z1977,Z1977⟩,⟨Z2886,(R Z6887 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z368,Z3832,Z368,Z368⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5033 u76 76),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2252,(R Z6379 u88 88),Z2252,Z2252⟩,⟨Z3100,Z7113,Z3100,Z3100⟩⟩,⟨⟨Z591,Z4142,Z591,Z591⟩,⟨Z1482,Z5495,Z1482,Z1482⟩,⟨Z2475,Z6591,Z2475,Z2475⟩,⟨Z3227,Z7395,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z746 79),Z4638,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5836,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2700,Z6746,Z2700,Z2700⟩,⟨Z3372,(R Z7543 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7566 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4682,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1852 100),Z5860,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R Z6799 u88 88) u104 104),(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z4884 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2040,(R Z6143 u104 104),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z6974,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,Z5099,Z1381,Z1381⟩,⟨Z2326,Z6428,Z2326,Z2326⟩,⟨Z3123,Z7164,Z3123,Z3123⟩⟩,⟨⟨Z671,Z4424,Z671,Z671⟩,⟨Z1529,Z5662,Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6640 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z7490 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7617 u104 104),(R u65 Z63 65)⟩,⟨Z960,Z4730,Z960,Z960⟩,⟨(R Z1893 u38 38),Z5999,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6823,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z288 102),Z3749,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1181,(R (R (R Z4914 u42 42) u76 76) u106 106),Z1181,Z1181⟩,⟨Z2125,Z6248,Z2125,Z2125⟩,⟨Z3018,Z7065,Z3018,Z3018⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4034,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u20 Z1403 20),(R (R Z5174 u42 42) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2358,Z6488,Z2358,Z2358⟩,⟨Z3175,(R Z7315 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z708,Z4482,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5736 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6683,Z2594,Z2594⟩,⟨(R u63 Z3272 63),(R Z7506 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R Z7668 u104 104),(R u65 Z126 65)⟩,⟨(R u20 Z980 20),(R (R Z4761 u42 42) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1959 102),Z6040,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,Z6855,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R (R (R Z4995 u42 42) u76 76) u106 106),Z1277,Z1277⟩,⟨Z2217,(R Z6354 u88 88),Z2217,Z2217⟩,⟨Z3074,(R Z7093 u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z556 79),(R Z4098 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5457 u42 42) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6563,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,Z7352,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4528 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5822 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z6719,Z2645,Z2645⟩,⟨Z3319,(R Z7526 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,(R Z7715 u104 104),(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R (R Z4842 u42 42) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1984,Z6099,Z1984,Z1984⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6918 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z375,Z3854,Z375,Z375⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6390 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3107,(R Z7121 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z621 15),Z4160,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z5504,Z1495,Z1495⟩,⟨Z2492,Z6600,Z2492,Z2492⟩,⟨(R u63 Z3235 63),(R Z7400 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4650 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R (R Z5841 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6767,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3397,(R (R Z7547 u88 88) u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7573,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4696,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1859 100),Z5869,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u86 Z2783 86),(R Z6804 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),Z3716,(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨Z1150,(R (R Z4888 u42 42) u106 106),Z1150,Z1150⟩,⟨(R (R Z2053 u36 36) u38 38),Z6156,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2965,(R Z6985 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z3927,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5131 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2330,Z6440,Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z7170,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,(R (R Z4444 u42 42) u106 106),Z690,Z690⟩,⟨Z1536,(R (R Z5691 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R Z6648 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,Z7630,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4738 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),Z6007,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6827,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3760,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1190,(R Z4920 u76 76),Z1190,Z1190⟩,⟨(R Z2133 u106 106),(R Z6268 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z7079,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4044,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1407 26),Z5179,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6500,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3194,(R Z7319 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z713,Z4492,Z713,Z713⟩,⟨Z1628,Z5741,Z1628,Z1628⟩,⟨(R u49 Z2606 49),Z6692,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3292 127),(R Z7510 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R Z7672 u104 104),(R u65 Z130 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4767,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u102 Z1969 102),Z6063,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2872,(R Z6866 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z346 79),Z3816,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R Z5006 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2236,(R Z6364 u88 88),Z2236,Z2236⟩,⟨Z3087,Z7097,Z3087,Z3087⟩⟩,⟨⟨Z579,(R Z4108 u76 76),Z579,Z579⟩,⟨Z1452,(R (R Z5481 u42 42) u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6572,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3217,(R Z7378 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),Z4542,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5826,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6732,Z2678,Z2678⟩,⟨Z3324,(R (R Z7532 u88 88) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3668,Z7726,(R u1 Z211 1)⟩,⟨Z1063,Z4853,Z1063,Z1063⟩,⟨Z2002,(R Z6114 u88 88),Z2002,Z2002⟩,⟨Z2912,(R Z6946 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u100 Z2276 100),(R Z6398 u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3111,(R Z7130 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z633 15),Z4172,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1500,(R (R Z5601 u42 42) u106 106),Z1500,Z1500⟩,⟨(R Z2504 u104 104),Z6612,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3241 63),(R Z7406 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4658 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R (R Z5845 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6774,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,(R (R Z7551 u88 88) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,Z7585,(R u65 Z27 65)⟩,⟨(R Z810 u76 76),Z4710,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5956,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u86 Z2792 86),(R Z6811 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z275,Z3729,Z275,Z275⟩,⟨Z1167,Z4894,Z1167,Z1167⟩,⟨Z2096,Z6163,Z2096,Z2096⟩,⟨Z2992,(R Z7020 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1395 26),Z5144,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2342,Z6456,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z7304,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4454,Z695,Z695⟩,⟨(R u86 Z1546 86),(R (R Z5725 u42 42) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),Z6660,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R Z7498 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z7640,(R u1 Z101 1)⟩,⟨(R u20 (R u18 Z972 18) 20),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u102 Z1906 102),Z6016,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2837 127),(R Z6832 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3764,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u20 Z1200 20),(R Z4962 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2191,Z6290,Z2191,Z2191⟩,⟨(R u127 Z3051 127),(R Z7084 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4064 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u20 Z1411 20),Z5189,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u102 Z2383 102),Z6524,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3199,(R Z7336 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z718,Z4502,Z718,Z718⟩,⟨Z1644,Z5749,Z1644,Z1644⟩,⟨(R u113 Z2622 113),Z6703,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3296 127),(R Z7514 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3639,Z7682,(R u20 Z147 20)⟩,⟨(R u20 Z988 20),Z4807,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6075 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2878,Z6881,Z2878,Z2878⟩⟩,⟨⟨Z357,Z3827,Z357,Z357⟩,⟨(R u26 Z1291 26),(R Z5011 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,(R (R Z6373 u88 88) u104 104),Z2241,Z2241⟩,⟨Z3095,Z7104,Z3095,Z3095⟩⟩,⟨⟨Z586,(R Z4118 u76 76),Z586,Z586⟩,⟨Z1471,(R (R Z5490 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2465,Z6580,Z2465,Z2465⟩,⟨Z3222,Z7385,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4624 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5832,Z1712,Z1712⟩,⟨(R u100 Z2685 100),Z6737,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3345,(R Z7538 u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3686,Z7811,(R u65 Z221 65)⟩,⟨(R u86 Z1112 86),Z4858,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2019,Z6120,Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R (R Z6952 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3873,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1363,(R Z5047 u76 76),Z1363,Z1363⟩,⟨Z2300,Z6404,Z2300,Z2300⟩,⟨Z3115,Z7144,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),Z4180,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),(R (R Z5634 u42 42) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2518 49),Z6624,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z7410 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4663 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R (R Z5849 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),Z6778,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3437,(R Z7558 u88 88),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z7563 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R (R Z4672 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1846 100),Z5855,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2753,(R Z6794 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3694,Z7846,(R u65 Z233 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4881,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2029,Z6132,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R Z6958 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,(R Z5054 u76 76),Z1371,Z1371⟩,⟨Z2318,Z6420,Z2318,Z2318⟩,⟨Z3120,(R Z7155 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4344 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z5649,Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R Z6635 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z7482,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,Z7611,(R u65 Z32 65)⟩,⟨(R u20 Z922 20),Z4724,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R u86 Z2797 86),Z6820,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3745,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1177 u88 88),Z4901,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,(R Z6240 u88 88),Z2109,Z2109⟩,⟨(R (R Z3015 u90 90) u106 106),Z7057,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4024 u42 42) u106 106),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1400,Z5169,Z1400,Z1400⟩,⟨Z2348,Z6476,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z7311 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4466,Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5733 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6672,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),(R Z7503 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7651,(R u65 Z116 65)⟩,⟨(R u20 Z977 20),(R Z4750 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1956 102),Z6027,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),Z6837,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3787,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1242 26),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2209,Z6336,Z2209,Z2209⟩,⟨(R u127 Z3063 127),(R Z7090 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4092 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5447 u42 42) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2397 u106 106),Z6556,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3209,(R Z7346 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z723,Z4512,Z723,Z723⟩,⟨Z1655,(R (R Z5819 u42 42) u106 106),Z1655,Z1655⟩,⟨(R u113 Z2634 113),Z6713,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3316,(R Z7520 u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3647,Z7709,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4831 u42 42) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1978,Z6084,Z1978,Z1978⟩,⟨Z2896,(R Z6894 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z369,Z3841,Z369,Z369⟩,⟨(R u26 Z1298 26),(R Z5034 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2261,(R Z6383 u88 88),Z2261,Z2261⟩,⟨Z3101,Z7114,Z3101,Z3101⟩⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,⟨Z1490,Z5496,Z1490,Z1490⟩,⟨Z2477,Z6592,Z2477,Z2477⟩,⟨Z3228,Z7396,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z747 79),Z4640,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5838 u42 42) u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2701 49),Z6747,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3380,(R Z7544 u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7567,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4684,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1853 100),Z5863,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z6801 u88 88),(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩⟩,⟨⟨Z244,Z3703,Z244,Z244⟩,⟨Z1130,(R (R Z4885 u42 42) u106 106),Z1130,Z1130⟩,⟨Z2050,(R Z6144 u104 104),Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R Z6975 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,⟨Z1382,(R (R Z5120 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2327,Z6432,Z2327,Z2327⟩,⟨Z3124,Z7165,Z3124,Z3124⟩⟩,⟨⟨Z676,Z4426,Z676,Z676⟩,⟨Z1530,Z5684,Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R Z6643 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7491 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z7624,(R u65 Z65 65)⟩,⟨Z961,Z4732,Z961,Z961⟩,⟨(R Z1894 u38 38),Z6000,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2808 63),Z6824,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3756,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u20 Z1187 20),(R Z4916 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2128,Z6252,Z2128,Z2128⟩,⟨(R u63 Z3023 63),Z7067,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4036,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5175 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2364,Z6492,Z2364,Z2364⟩,⟨Z3177,(R Z7316 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z709,Z4484,Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5737 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6684,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3273 63),(R Z7507 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R Z7669 u104 104),(R u65 Z127 65)⟩,⟨(R u20 (R u18 Z981 18) 20),Z4763,(R u20 (R u18 Z981 18) 20),(R u20 (R u18 Z981 18) 20)⟩,⟨(R u102 Z1960 102),(R Z6047 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,Z6862,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3811,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,(R Z4998 u76 76),Z1280,Z1280⟩,⟨Z2219,(R Z6356 u88 88),Z2219,Z2219⟩,⟨Z3083,(R Z7094 u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5460,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6567,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,(R Z7355 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),Z4530,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5823,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6720,Z2647,Z2647⟩,⟨Z3320,(R Z7528 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3663,(R Z7716 u104 104),(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),Z4846,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1990,Z6100,Z1990,Z1990⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6925 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z377,Z3858,Z377,Z377⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6391 u88 88),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3108,Z7123,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4162 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,Z5506,Z1496,Z1496⟩,⟨(R Z2501 u104 104),(R Z6603 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3237 63),(R Z7403 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4652 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1785,(R (R Z5842 u42 42) u106 106),Z1785,Z1785⟩,⟨(R u49 Z2713 49),Z6768,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3399,(R (R Z7548 u88 88) u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7577,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z4698,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1860 100),Z5870,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2787 102),(R Z6805 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),Z3719,(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨Z1153,Z4890,Z1153,Z1153⟩,⟨(R (R Z2056 u36 36) u38 38),Z6158,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u26 Z2972 26),Z6991,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3976 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5135,Z1392,Z1392⟩,⟨Z2331,Z6446,Z2331,Z2331⟩,⟨(R u63 Z3138 63),Z7171,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z691,Z4446,Z691,Z691⟩,⟨(R u86 Z1540 86),(R (R Z5692 u42 42) u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2536 113),(R Z6651 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R Z7495 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3579,Z7631,(R Z87 u82 82)⟩,⟨(R Z967 u84 84),(R Z4739 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1900 102),Z6008,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2820 63),Z6828,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z300,Z3761,Z300,Z300⟩,⟨Z1191,(R Z4955 u76 76),Z1191,Z1191⟩,⟨(R Z2134 u106 106),Z6276,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),Z7081,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4046,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 (R u20 Z1408 20) 26),Z5183,(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R u102 Z2376 102),(R Z6507 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3195,Z7327,Z3195,Z3195⟩⟩,⟨⟨Z714,Z4494,Z714,Z714⟩,⟨Z1629,Z5743,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6696,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3293 127),(R Z7511 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z7679,Z139⟩,⟨(R u20 (R u18 Z985 18) 20),Z4800,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u102 Z1970 102),Z6067,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2873,(R Z6867 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z349,Z3817,Z349,Z349⟩,⟨(R Z1286 u90 90),(R Z5008 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2237,(R Z6367 u88 88),Z2237,Z2237⟩,⟨Z3091,Z7098,Z3091,Z3091⟩⟩,⟨⟨Z580,(R Z4110 u76 76),Z580,Z580⟩,⟨Z1468,Z5484,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6575 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3218,(R Z7379 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z737 15),Z4543,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5828,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),(R Z6734 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3325,(R Z7534 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3670,Z7730,(R u1 Z212 1)⟩,⟨Z1075,Z4855,Z1075,Z1075⟩,⟨Z2003,(R Z6115 u88 88),Z2003,Z2003⟩,⟨(R u49 Z2920 49),(R Z6947 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z3864,Z390,Z390⟩,⟨(R u26 Z1311 26),(R Z5042 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u100 Z2285 100),(R Z6399 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3112,Z7132,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z634 15),Z4174,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),Z5604,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2505 u104 104),Z6616,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3242 63),(R Z7407 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4659 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R (R Z5846 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6775,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3432,(R Z7555 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,Z7587,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4712,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5959,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u102 Z2793 102),Z6815,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u86 Z276 86),Z3735,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1168,Z4897,Z1168,Z1168⟩,⟨(R Z2104 u42 42),Z6164,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3002,(R Z7021 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z5145,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2343,Z6460,Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R Z7307 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,Z4456,Z696,Z696⟩,⟨(R Z1549 u90 90),Z5728,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2568 113),Z6663,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),(R Z7499 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,Z7642,(R u1 Z103 1)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4745 u76 76),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u102 Z1907 102),Z6018,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2840 127),Z6833,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u20 Z1201 20),(R Z4963 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2192,Z6292,Z2192,Z2192⟩,⟨(R u127 Z3056 127),(R Z7085 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4070 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1412 20),Z5191,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u102 Z2388 102),Z6532,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3200,Z7338,Z3200,Z3200⟩⟩,⟨⟨Z719,Z4504,Z719,Z719⟩,⟨Z1645,Z5750,Z1645,Z1645⟩,⟨(R u113 Z2623 113),Z6704,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3297 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3641,Z7685,(R u20 Z158 20)⟩,⟨(R u20 Z990 20),Z4809,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6076 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2881,Z6882,Z2881,Z2881⟩⟩,⟨⟨Z359,Z3829,Z359,Z359⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2242,(R (R Z6374 u88 88) u104 104),Z2242,Z2242⟩,⟨Z3096,Z7106,Z3096,Z3096⟩⟩,⟨⟨Z588,(R Z4120 u76 76),Z588,Z588⟩,⟨Z1478,(R (R Z5491 u42 42) u106 106),Z1478,Z1478⟩,⟨Z2466,Z6584,Z2466,Z2466⟩,⟨Z3223,Z7389,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z743 79),Z4632,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),Z5833,(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2687 100),(R Z6741 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3357,(R (R Z7539 u88 88) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3688,(R Z7824 u104 104),(R u65 Z225 65)⟩,⟨(R u86 Z1122 86),(R (R Z4876 u42 42) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2024 u104 104),Z6122,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2935,(R Z6954 u88 88),Z2935,Z2935⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3874,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1364,(R Z5050 u76 76),Z1364,Z1364⟩,⟨Z2301,Z6408,Z2301,Z2301⟩,⟨Z3116,Z7147,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z648 79),Z4184,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R (R Z5635 u42 42) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),Z6627,(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨(R u127 Z3248 127),(R Z7427 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4664 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),(R (R Z5850 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R Z6779 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,(R Z7559 u88 88),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R Z7564 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z4676,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1847 100),Z5857,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2755,(R Z6795 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z237 65),Z3696,Z7847,(R u65 Z237 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4882,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2038,Z6136,Z2038,Z2038⟩,⟨(R u113 Z2952 113),Z6960,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1375,(R Z5055 u76 76),Z1375,Z1375⟩,⟨Z2319,(R Z6423 u104 104),Z2319,Z2319⟩,⟨Z3121,(R Z7156 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z660 79),Z4356,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R (R Z5656 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2529 113),(R Z6636 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7483,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7614 u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z923 20),Z4726,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1886,Z5984,Z1886,Z1886⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6821,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3746,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1179 u88 88),Z4902,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,Z6242,Z2121,Z2121⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7061 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z471 26),Z4028,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1401,(R (R Z5172 u42 42) u106 106),Z1401,Z1401⟩,⟨Z2351,Z6480,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z7312 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,Z4468,Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5734 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6676,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),(R Z7504 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7662,(R u65 Z117 65)⟩,⟨(R u20 Z978 20),Z4757,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u102 Z1957 102),Z6028,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),Z6838,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3791,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z4987 u76 76),Z1273,Z1273⟩,⟨Z2211,Z6340,Z2211,Z2211⟩,⟨Z3071,(R Z7091 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4094 u42 42) u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5451,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z6559,Z2401,Z2401⟩,⟨Z3210,Z7349,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),Z4522,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),(R (R Z5820 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),(R Z6717 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,(R Z7521 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z194,Z3649,(R Z7713 u104 104),Z194⟩,⟨(R (R Z1048 u17 17) u22 22),Z4836,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1980,Z6088,Z1980,Z1980⟩,⟨(R Z2906 u104 104),Z6896,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z372,Z3847,Z372,Z372⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5035 u76 76),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6387 u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3105,Z7115,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z619 15),Z4146,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1491,Z5497,Z1491,Z1491⟩,⟨Z2478,Z6595,Z2478,Z2478⟩,⟨Z3229,(R Z7398 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z748 79),Z4646,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5839 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R Z6765 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3392,(R Z7545 u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7568,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4690,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1854 100),Z5864,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z6802 u88 88),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩⟩,⟨⟨Z247,Z3704,Z247,Z247⟩,⟨Z1133,(R (R Z4886 u42 42) u106 106),Z1133,Z1133⟩,⟨(R (R Z2051 u36 36) u38 38),Z6148,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),Z6977,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5123,Z1388,Z1388⟩,⟨Z2328,Z6436,Z2328,Z2328⟩,⟨(R u63 Z3126 63),Z7166,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z688,Z4440,Z688,Z688⟩,⟨(R u86 Z1534 86),(R (R Z5689 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2533 113),(R Z6644 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z7492 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z7626,(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R Z4733 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),(R Z6003 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),Z6825,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3758,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u20 Z1188 20),(R Z4917 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R Z2130 u106 106),Z6256,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z7069,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4038,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 (R u20 Z1405 20) 26),(R (R Z5176 u42 42) u106 106),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6495,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3182,(R Z7317 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z710,(R (R Z4486 u42 42) u106 106),Z710,Z710⟩,⟨Z1606,Z5738,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6688,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3274 63),(R Z7508 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R Z7670 u104 104),(R u65 Z128 65)⟩,⟨(R u20 (R u18 Z982 18) 20),Z4764,(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R u102 Z1967 102),Z6052,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2860,(R Z6864 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5004 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2224,(R Z6360 u88 88),Z2224,Z2224⟩,⟨Z3085,Z7095,Z3085,Z3085⟩⟩,⟨⟨Z569,(R Z4102 u76 76),Z569,Z569⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5462,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6568,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,Z7359,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),Z4538,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5824,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2665 20),Z6726,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3322,(R Z7529 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3665,(R Z7717 u104 104),(R u1 Z206 1)⟩,⟨(R u86 Z1057 86),Z4851,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1999,Z6106,Z1999,Z1999⟩,⟨(R (R Z2910 u88 88) u104 104),Z6929,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z378,Z3860,Z378,Z378⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u100 Z2273 100),(R Z6392 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3109,Z7125,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4164 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,Z5507,Z1497,Z1497⟩,⟨(R Z2502 u104 104),(R Z6604 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3238 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4654 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R (R Z5843 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6769,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3408,(R (R Z7549 u88 88) u104 104),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R Z7581 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4706,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1864 100),Z5922,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u86 Z2788 86),Z6806,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z3725,(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1154,Z4891,Z1154,Z1154⟩,⟨Z2083,Z6159,Z2083,Z2083⟩,⟨(R u26 Z2978 26),(R Z7017 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z7293 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,Z4448,Z692,Z692⟩,⟨(R u86 Z1541 86),Z5700,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),(R Z6652 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3262 127),(R Z7496 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7636 u104 104),Z88⟩,⟨Z969,(R Z4740 u76 76),Z969,Z969⟩,⟨(R u102 Z1901 102),Z6012,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),Z6829,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1192,(R (R (R Z4959 u42 42) u76 76) u106 106),Z1192,Z1192⟩,⟨Z2135,Z6280,Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R Z7082 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R Z4050 u76 76),Z512,Z512⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5184,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2377,Z6512,Z2377,Z2377⟩,⟨Z3196,Z7329,Z3196,Z3196⟩⟩,⟨⟨Z715,Z4498,Z715,Z715⟩,⟨Z1630,Z5747,Z1630,Z1630⟩,⟨Z2619,Z6699,Z2619,Z2619⟩,⟨(R u127 Z3294 127),(R Z7512 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z7680,Z141⟩,⟨(R u20 (R u18 Z986 18) 20),Z4805,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6068,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2874,(R Z6868 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1287,(R Z5009 u76 76),Z1287,Z1287⟩,⟨Z2238,(R Z6368 u88 88),Z2238,Z2238⟩,⟨Z3093,(R Z7100 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z581,(R Z4112 u76 76),Z581,Z581⟩,⟨Z1469,(R (R Z5488 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6576 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,(R Z7380 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z739 15),Z4550,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5829,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6735,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3326,(R Z7536 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3680,Z7762,(R u1 Z213 1)⟩,⟨(R u86 Z1110 86),Z4856,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2015,(R Z6116 u88 88),Z2015,Z2015⟩,⟨(R u49 Z2926 49),(R Z6948 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,(R Z5043 u76 76),Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6400 u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3113,Z7134,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z645 79),Z4175,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z5606,Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6619,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R Z7408 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4660 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R (R Z5847 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),Z6776,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3433,(R Z7556 u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,Z7592,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4716,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5960,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u86 Z2794 86),Z6817,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u102 Z277 102),Z3739,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1171,Z4898,Z1171,Z1171⟩,⟨(R Z2105 u42 42),Z6166,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3012 u106 106),Z7031,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4006,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1397 26),Z5147,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2344,(R Z6468 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R Z7308 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,Z4458,Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5729,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6664,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),(R Z7500 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z7645 u104 104),(R u1 Z104 1)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4747 u76 76),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1911,Z6019,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6834,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3767,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1202,(R Z4964 u76 76),Z1202,Z1202⟩,⟨Z2197,Z6307,Z2197,Z2197⟩,⟨(R u127 Z3057 127),(R Z7086 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4072 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u102 Z2389 102),Z6539,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3201,Z7340,Z3201,Z3201⟩⟩,⟨⟨Z720,Z4506,Z720,Z720⟩,⟨Z1651,Z5751,Z1651,Z1651⟩,⟨(R u113 Z2624 113),Z6707,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3298 127),(R Z7517 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),Z3642,Z7692,(R (R Z163 u2 2) u36 36)⟩,⟨(R u20 Z995 20),Z4811,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u102 Z1975 102),Z6079,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2883,Z6883,Z2883,Z2883⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨(R u26 Z1295 26),(R Z5030 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2248,(R (R Z6375 u88 88) u104 104),Z2248,Z2248⟩,⟨Z3097,Z7107,Z3097,Z3097⟩⟩,⟨⟨Z589,Z4138,Z589,Z589⟩,⟨Z1479,(R (R Z5492 u42 42) u106 106),Z1479,Z1479⟩,⟨Z2468,Z6587,Z2468,Z2468⟩,⟨Z3224,Z7391,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4634,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z5834,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,⟨(R u100 Z2690 100),Z6743,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3359,(R Z7541 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3689,(R Z7825 u104 104),(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4877,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2025 u104 104),Z6124,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6955 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3875,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1366,(R Z5051 u76 76),Z1366,Z1366⟩,⟨Z2302,Z6411,Z2302,Z2302⟩,⟨Z3117,Z7151,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z656 79),Z4186,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z5639,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6628,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7429,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4666 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),(R (R Z5851 u42 42) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),Z6781,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R Z7560 u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z3460,(R Z7565 u88 88),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨(R u15 Z766 15),Z4680,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),Z5859,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z6796 u88 88),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z4883 u42 42) u106 106),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2039,Z6140,Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z6973,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1376,(R (R Z5095 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2321,(R Z6424 u104 104),Z2321,Z2321⟩,⟨Z3122,(R Z7157 u104 104),Z3122,Z3122⟩⟩,⟨⟨Z669,Z4360,Z669,Z669⟩,⟨(R u86 Z1528 86),Z5660,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2530 113),(R Z6639 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z7489 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R Z7615 u104 104),(R u65 Z62 65)⟩,⟨(R Z943 u17 17),Z4728,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z1892 u38 38),Z5988,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6822 u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u86 Z287 86),Z3747,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1180 u88 88),(R Z4910 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,Z6246,Z2122,Z2122⟩,⟨(R (R Z3017 u90 90) u106 106),Z7063,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),Z4032,(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨(R u20 Z1402 20),(R (R Z5173 u42 42) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2352,Z6484,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,Z4470,Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5735 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2593 u82 82),Z6680,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3271 63),(R (R Z7505 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7664,(R u65 Z118 65)⟩,⟨(R u20 Z979 20),Z4760,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u102 Z1958 102),Z6031,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2852 127),(R Z6841 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R Z4989 u76 76),Z1274,Z1274⟩,⟨Z2214,(R Z6352 u88 88),Z2214,Z2214⟩,⟨Z3073,(R Z7092 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4096 u42 42) u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5456,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6560,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,Z7350,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4526 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1657 u88 88),(R (R Z5821 u42 42) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),Z6718,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,(R (R Z7524 u88 88) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3651,(R Z7714 u104 104),(R u1 Z199 1)⟩,⟨(R u86 Z1051 86),Z4838,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1983,Z6092,Z1983,Z1983⟩,⟨(R Z2907 u88 88),Z6898,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z374,Z3848,Z374,Z374⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6388 u88 88),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3106,Z7117,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z620 15),Z4147,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1494,Z5503,Z1494,Z1494⟩,⟨Z2479,Z6599,Z2479,Z2479⟩,⟨(R u63 Z3233 63),(R Z7399 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4648,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1782,(R (R Z5840 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6766,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3395,(R (R Z7546 u88 88) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7571 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4692,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1858 100),Z5867,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2781,(R Z6803 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z249,Z3706,Z249,Z249⟩,⟨Z1141,(R (R Z4887 u42 42) u106 106),Z1141,Z1141⟩,⟨(R (R Z2052 u36 36) u38 38),Z6152,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2961,Z6979,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z5127,Z1389,Z1389⟩,⟨Z2329,Z6438,Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z7167,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,(R (R Z4442 u42 42) u106 106),Z689,Z689⟩,⟨(R u86 Z1535 86),(R (R Z5690 u42 42) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2534 113),(R Z6647 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R Z7493 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,Z7627,(R u65 Z68 65)⟩,⟨(R Z965 u84 84),(R Z4736 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,(R Z6004 u104 104),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6826,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3759,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u20 Z1189 20),(R Z4918 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2131 u106 106),Z6264,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z7075 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4040,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1406 26),(R (R Z5177 u42 42) u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6496,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3191,(R Z7318 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z712,(R (R Z4488 u42 42) u106 106),Z712,Z712⟩,⟨Z1627,Z5739,Z1627,Z1627⟩,⟨(R u49 Z2598 49),Z6691,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),(R Z7509 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R Z7671 u104 104),(R u65 Z129 65)⟩,⟨(R u20 (R u18 Z983 18) 20),Z4765,(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R u102 Z1968 102),Z6060,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2871,(R Z6865 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5005 u42 42) u76 76) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2229,(R Z6363 u88 88),Z2229,Z2229⟩,⟨Z3086,Z7096,Z3086,Z3086⟩⟩,⟨⟨Z578,(R Z4106 u76 76),Z578,Z578⟩,⟨Z1447,Z5463,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6571,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,Z7374,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z734 15),Z4539,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5825,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2668 u36 36) u50 50),Z6730,(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,⟨Z3323,(R Z7530 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3666,Z7725,(R u1 Z207 1)⟩,⟨(R u86 Z1058 86),(R (R Z4852 u42 42) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2001,Z6108,Z2001,Z2001⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6932 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z379,Z3861,Z379,Z379⟩,⟨(R u26 Z1307 26),(R (R (R Z5040 u42 42) u76 76) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2274,(R Z6395 u88 88),Z2274,Z2274⟩,⟨Z3110,Z7127,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z632 15),Z4168,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1499,Z5600,Z1499,Z1499⟩,⟨Z2503,Z6608,Z2503,Z2503⟩,⟨(R u63 Z3239 63),(R Z7405 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4656 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R (R Z5844 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6772 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3415,(R (R Z7550 u88 88) u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,Z7583,(R u65 Z26 65)⟩,⟨(R u79 Z794 79),Z4708,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5942,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6807,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),Z3726,(R (R (R Z273 u2 2) u22 22) u38 38),(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨Z1155,Z4892,Z1155,Z1155⟩,⟨Z2095,Z6160,Z2095,Z2095⟩,⟨(R (R Z2986 u42 42) u50 50),(R Z7018 u104 104),(R (R Z2986 u42 42) u50 50),(R (R Z2986 u42 42) u50 50)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5141 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2339,Z6452,Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R Z7300 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,Z4450,Z694,Z694⟩,⟨Z1542,Z5706,Z1542,Z1542⟩,⟨(R u113 Z2538 113),Z6656,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R Z7497 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7638,(R u1 Z92 1)⟩,⟨(R u20 (R u18 Z971 18) 20),(R Z4743 u76 76),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨(R u102 Z1905 102),Z6015,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2834 127),Z6831,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1199 20),(R Z4960 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2189,Z6284,Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R Z7083 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4052 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1410 26),Z5187,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2382 102),Z6516,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,Z7332,Z3197,Z3197⟩⟩,⟨⟨Z716,Z4500,Z716,Z716⟩,⟨Z1631,Z5748,Z1631,Z1631⟩,⟨(R u113 Z2621 113),Z6700,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),(R Z7513 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z146,Z3637,Z7681,Z146⟩,⟨(R u20 Z987 20),(R (R Z4806 u42 42) u106 106),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6072,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2875,Z6878,Z2875,Z2875⟩⟩,⟨⟨Z356,Z3826,Z356,Z356⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5010 u76 76),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2240,(R Z6371 u88 88),Z2240,Z2240⟩,⟨Z3094,Z7102,Z3094,Z3094⟩⟩,⟨⟨Z585,(R Z4116 u76 76),Z585,Z585⟩,⟨Z1470,(R (R Z5489 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2454,Z6579,Z2454,Z2454⟩,⟨Z3221,(R Z7382 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4622 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5831,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6736,Z2684,Z2684⟩,⟨Z3327,(R Z7537 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z218,Z3684,Z7763,Z218⟩,⟨(R u86 Z1111 86),Z4857,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2016,Z6118,Z2016,Z2016⟩,⟨(R u49 Z2929 49),(R Z6949 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3868,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1362,(R Z5044 u76 76),Z1362,Z1362⟩,⟨Z2295,Z6402,Z2295,Z2295⟩,⟨Z3114,Z7136,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),Z4176,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z5630,Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z6620,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3245 63),(R Z7409 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z758,(R (R Z4662 u42 42) u106 106),Z758,Z758⟩,⟨(R u100 Z1797 100),(R (R Z5848 u42 42) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),Z6777,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3434,(R Z7557 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3539,Z7596,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4718,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5968,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6818,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u86 Z281 86),Z3741,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1174,Z4899,Z1174,Z1174⟩,⟨(R Z2107 u42 42),Z6167,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3013 u90 90),(R Z7054 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,⟨(R u26 Z1398 26),(R (R Z5165 u42 42) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z7309 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,Z4460,Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5730,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6667,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),(R Z7501 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z113,Z3596,Z7647,Z113⟩,⟨(R u20 Z975 20),(R Z4748 u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1923,Z6020,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6835,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R Z4980 u76 76),Z1235,Z1235⟩,⟨Z2203,Z6311,Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R Z7087 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4076 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u20 Z1414 20),(R (R Z5436 u42 42) u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2390,(R Z6543 u104 104),Z2390,Z2390⟩,⟨Z3203,Z7342,Z3203,Z3203⟩⟩,⟨⟨Z721,Z4508,Z721,Z721⟩,⟨(R Z1653 u88 88),(R (R Z5817 u42 42) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),Z6708,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),(R Z7518 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3644,(R Z7705 u104 104),(R u100 Z174 100)⟩,⟨Z1023,Z4812,Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u104 104),Z6080,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2884,Z6885,Z2884,Z2884⟩⟩,⟨⟨Z366,Z3831,Z366,Z366⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5032 u76 76),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2249,(R (R Z6376 u88 88) u104 104),Z2249,Z2249⟩,⟨Z3099,(R Z7111 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z590,Z4140,Z590,Z590⟩,⟨Z1480,(R (R Z5493 u42 42) u106 106),Z1480,Z1480⟩,⟨Z2469,Z6588,Z2469,Z2469⟩,⟨Z3225,Z7392,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z745 79),Z4636,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),Z5835,(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50)⟩,⟨(R Z2695 u84 84),Z6745,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3365,(R Z7542 u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3690,(R Z7829 u104 104),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4878,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R Z2027 u104 104),Z6128,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6956 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3876,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1369,(R Z5052 u76 76),Z1369,Z1369⟩,⟨Z2312,Z6412,Z2312,Z2312⟩,⟨Z3118,(R Z7153 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),Z5643,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2526 113),(R Z6631 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7431,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4668 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5853,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z6786 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3454,(R Z7561 u88 88),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36111 ok36111)
