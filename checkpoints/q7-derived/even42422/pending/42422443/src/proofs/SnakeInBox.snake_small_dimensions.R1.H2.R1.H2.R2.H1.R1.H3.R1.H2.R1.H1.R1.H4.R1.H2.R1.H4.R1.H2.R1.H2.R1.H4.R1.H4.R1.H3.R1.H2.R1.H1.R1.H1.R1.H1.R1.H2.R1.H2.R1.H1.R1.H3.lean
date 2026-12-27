import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457297) (lf 891789696731316236) (lf 90117)) (node (lf 6509830169) (lf 1008926174237950042) (lf 103366441533496) (lf 6509830169)) (node (lf 139100906021021) (lf 7600959370658021179432) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 860277698176778252) (lf 1925283) (lf 1925283))) (node (node (lf 109962438189188) (lf 3375425) (lf 8707664924895688933396) (lf 109962438189188)) (node (lf 31339370061833) (lf 4295393296) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181295691) (lf 117653516058668) (lf 7181295691) (lf 7181295691)) (node (lf 7449731119) (lf 114355585286192) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3211625) (lf 101166076067876) (lf 10134659219)) (node (lf 35737416622125) (lf 95661001654296) (lf 35737416622125) (lf 35737416622125)) (node (lf 102158438020456222074355730) (lf 981886979388424244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 6051162634893771505672) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 1134996726765027356) (lf 103365502009386) (lf 14698111115)) (node (lf 35737953558581) (lf 1134992876326191132) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 1008926169741606976) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 8117396129536604045320) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3440925) (lf 7674692288364302270476) (lf 1089541)) (node (lf 29140078370853) (lf 756690501989793808) (lf 114361826410556) (lf 29140078370853)) (node (lf 96718788228421268288241696) (lf 8265105207707556298792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 105012756545548) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3162443) (lf 9002920916466635718676) (lf 13624500363)) (node (lf 58827831894059) (lf 927851479636181008) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628113) (lf 1117005965339246636) (lf 7315628113) (lf 7315628113)) (node (lf 17181819088) (lf 12819300408) (lf 17181819088) (lf 17181819088))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 8117504231320823922724) (lf 83418980840614172431630340)) (node (lf 92487031319405306755432466) (lf 1135009369000722456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 1008916274136809524) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284664) (lf 6936642379230459625480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 10939269164) (lf 909828284765110320) (lf 86322065875085)) (node (lf 66524816023593) (lf 8043681221830785957916) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890977949) (lf 9298167929425630068808) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 115457848393736) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1351813) (lf 3162407) (lf 9003001976861882023948) (lf 1351813)) (node (lf 56628003266567) (lf 900812289282998288) (lf 120959835799626) (lf 56628003266567)) (node (lf 43435608825863) (lf 963865983540641836) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500738633) (lf 12819005460) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1171471) (lf 3227987) (lf 747687705076613156) (lf 1171471)) (node (lf 33538124898317) (lf 1117015860944044048) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 1116988373152989230) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 13557555274) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 10938941456) (lf 936839987327270950) (lf 12282159251)) (node (lf 64324987412517) (lf 1117005965339246616) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672326) (lf 900819985864589366) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250203) (lf 738665112659066888) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615890572) (lf 4496818228) (lf 936859778536783920) (lf 8117414157133615890572)) (node (lf 103916399648939) (lf 92362466754600) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 9298167937122211463254) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 7674512144379207122956) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3211569) (lf 6936741465019331723284) (lf 1122313)) (node (lf 26940786663461) (lf 117653515894800) (lf 134156257230956) (lf 26940786663461)) (node (lf 1035945575462789254) (lf 100059853537324) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943787) (lf 14966620196) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 3539291) (lf 11006246948) (lf 26939175837705)) (node (lf 26941189349415) (lf 954855485616750616) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223377) (lf 8265069182209072152622) (lf 6510223377) (lf 6510223377)) (node (lf 9298276040563618513108) (lf 14765514844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 10939105304) (lf 11140923430) (lf 1269787)) (node (lf 30239992635415) (lf 8043537106642709839900) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 9298167921729048674362) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 8707628889501600137224) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269911) (lf 963872585778118714) (lf 1099008059235991600) (lf 1269911)) (node (lf 33539064504365) (lf 954855485616848936) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564941984) (lf 860285394489851912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260675) (lf 8707601870102859120652) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 990868890009862156) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 1135043456478969976) (lf 8117477220718175928376) (lf 15100813469)) (node (lf 138551150198940) (lf 9150485872852442087464) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 765688908842614796) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3506497) (lf 101165002326036) (lf 5033287691)) (node (lf 101716168335525) (lf 136347495333904) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314800843) (lf 138546787123244) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958063) (lf 1826864) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 3244397) (lf 7453331372673524531236) (lf 12013723795)) (node (lf 35737416622097) (lf 1008901980485435416) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605361361107) (lf 109955995140148) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 7305541231908302716936) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537051025429) (lf 837761900606865448) (lf 8117504234619358806058) (lf 33537051025429)) (node (lf 35737953558553) (lf 85766202359836) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 1135043453861691456) (lf 6510321749) (lf 6510321749)) (node (lf 1056891) (lf 7674692286165279014920) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 9002857861673805905932) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 85766202163216) (lf 120958896275516) (lf 88255274378863047984037892)) (node (lf 614467) (lf 9150566937645734903848) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 738671709124853780) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946263563) (lf 3457357) (lf 9002947938064399990804) (lf 1946263563)) (node (lf 837765199679471754) (lf 1008916274136809488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495245659191197708) (lf 1008923970718318636) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7852679219) (lf 12617244732) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 3391869) (lf 11006705700) (lf 85771907383428)) (node (lf 837769598262853778) (lf 119852807749656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531287651155091476) (lf 1117005965339246644) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 2056315) (lf 666607518621007880) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 117658683621420) (lf 1062950674377408560) (lf 103914654638229)) (node (lf 12416630952) (lf 7896134290838605381660) (lf 12416630952) (lf 12416630952)) (node (lf 139103322218709) (lf 8043744299713359953998) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3162411) (lf 6567779561946705330196) (lf 4764803079)) (node (lf 96218610196615) (lf 981877083783626768) (lf 8707854105766852788298) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 1135002771930857516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 105013293416468) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301985295) (lf 3391829) (lf 6789167521225479897124) (lf 5301985295)) (node (lf 26941055082509) (lf 900805692213133336) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 954858784151830574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 111057654505546) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 10939105296) (lf 1098969576328527910) (lf 14429905047)) (node (lf 64325524332597) (lf 1117015860944044056) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 8265069186607118663734) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 747672308155727880) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 119857706909748) (lf 13959299120) (lf 778273)) (node (lf 138001394393259) (lf 954855485616783400) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 105013293342740) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 9002677717688710758412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 828743699055116308) (lf 22541666230281)) (node (lf 31339370061863) (lf 138546786959376) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453641) (lf 1008906378532012076) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 12819152934) (lf 1941613) (lf 1941613))) (node (node (lf 82208726765350394861289480) (lf 3440993) (lf 6789203550022498926628) (lf 82208726765350394861289480)) (node (lf 91277957943850287122169870) (lf 1116985074618007576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448521) (lf 8265096203806836424750) (lf 14027448521) (lf 14027448521)) (node (lf 1135041812513980628) (lf 1564776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959644179) (lf 123156241842200) (lf 936842186350526506) (lf 3959644179)) (node (lf 101717107957927) (lf 783712100156801052) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 981894675969933376) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180221) (lf 846751500763267080) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237135) (lf 1135009371618508858) (lf 7453331380370105925682) (lf 1237135)) (node (lf 68723570860077) (lf 8264961092519480180776) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 909832137216704520) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 765688905688498188) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 6936777489418304241676) (lf 1335429)) (node (lf 319523) (lf 95660598820880) (lf 115461069619256) (lf 319523)) (node (lf 516155) (lf 8265069178910537269288) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 891789698409218060) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3211591) (lf 8707709960891962720276) (lf 9597722763)) (node (lf 101166412513444) (lf 109955995140112) (lf 101166412513444) (lf 101166412513444)) (node (lf 128656686538890) (lf 981894675969933356) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040911023) (lf 134155384815664) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 3277173) (lf 8707709969688055742500) (lf 14161436819)) (node (lf 35737416572945) (lf 109955995041816) (lf 35737416572945) (lf 35737416572945)) (node (lf 981902380739747986) (lf 119852807749684) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528306077753) (lf 630578721601978376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569877) (lf 1116985077504344104) (lf 134151828045866) (lf 51131384569877)) (node (lf 66524279136281) (lf 1116978477548339228) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321693) (lf 8043735289215570313288) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 7453376393276635529224) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 114358605185036) (lf 10000343173)) (node (lf 1026913085091496068) (lf 1008892084880637968) (lf 9003002003250161090620) (lf 1026913085091496068)) (node (lf 15369576581) (lf 9298275998224501112872) (lf 15369576581) (lf 15369576581)) (node (lf 16040911047) (lf 860285395295158292) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020038157) (lf 3440975) (lf 1098959680724336660) (lf 3020038157)) (node (lf 8633913991695749628042) (lf 1008919572671741968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1117015860944044076) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558702747780) (lf 3539325) (lf 9003001990056021557284) (lf 116558702747780)) (node (lf 8929061901273685835922) (lf 927851479636181016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295916693) (lf 1135023662652096564) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 6272631650169745866760) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 138549404860460) (lf 12616958000) (lf 121506572181645)) (node (lf 136351858475176) (lf 9298113862040845713436) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520916) (lf 9298140911126400680014) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023615) (lf 6051198665889813790732) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 7453223277486374420500) (lf 10134560903)) (node (lf 100617059360903) (lf 95660598984720) (lf 129756331606096) (lf 100617059360903)) (node (lf 127007486189767) (lf 109955995041836) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 765702102982148132) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3408215) (lf 93469494558756) (lf 13892706439)) (node (lf 59926672416781) (lf 1134992876326060056) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465225) (lf 1116988373153087534) (lf 5436465225) (lf 5436465225)) (node (lf 112434676543674628493180980) (lf 14966980688) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143619751945) (lf 102265520603152) (lf 101166210285606) (lf 18143619751945)) (node (lf 33538661720085) (lf 6420223628153316507676) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553853078) (lf 900822184887844922) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366077) (lf 765686706665242632) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188431) (lf 136347495456820) (lf 14764703792) (lf 188431)) (node (lf 9224227824150620029082) (lf 783718698434543656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695248) (lf 860268901815189512) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018081) (lf 6567779557548658819084) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 990873288056373268) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 927837185984806928) (lf 57728185999399) (lf 57728185999399)) (node (lf 1477237857751474184) (lf 900822184887795756) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 8389500973) (lf 846770194809847850) (lf 8389500973) (lf 8389500973))) (node (node (lf 82209907429036952849072136) (lf 3539297) (lf 7674647265562168016932) (lf 82209907429036952849072136)) (node (lf 131403384971431) (lf 102258474057752) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 100059853537332) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 15838576735) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957988797898440714) (lf 85764860043292) (lf 1062942977795948586) (lf 85232590957988797898440714)) (node (lf 100617327796375) (lf 85766202294300) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 963883575726948416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 9127198728) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627507527822) (lf 117658683621440) (lf 9002857882564526833714) (lf 8191210140627507527822)) (node (lf 68723839311925) (lf 900812289283194920) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 14966390792) (lf 1892581) (lf 1892581)) (node (lf 3457287) (lf 7674611223571009454092) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 101164465455116) (lf 1204363)) (node (lf 1368227) (lf 116553869885456) (lf 134152767569976) (lf 1368227)) (node (lf 1564855) (lf 8265096200508301541416) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 12818939916) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3342663) (lf 8707754996888236507156) (lf 11476787339)) (node (lf 101166412497032) (lf 119852807749648) (lf 101166412497032) (lf 101166412497032)) (node (lf 5436432397) (lf 954876376337989676) (lf 5436432397) (lf 5436432397)) (node (lf 140753462198480) (lf 11946156082) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46731190542357) (lf 3375481) (lf 8707755005684329529380) (lf 46731190542357)) (node (lf 32439284441139) (lf 100059853537304) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 927851479636181044) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 6272559592575707807752) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663781805736280084) (lf 4496719916) (lf 891810587452260400) (lf 85837127663781805736280084)) (node (lf 31339638497305) (lf 954848888547180572) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718556701) (lf 8265105225299742343240) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 909801898499457032) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 9396092940) (lf 11074117765)) (node (lf 56628003282983) (lf 92362466721808) (lf 13288407110) (lf 56628003282983)) (node (lf 15302459524) (lf 95661806960684) (lf 15302459524) (lf 15302459524)) (node (lf 15503777959) (lf 909832138022010900) (lf 15503777959) (lf 15503777959))) (node (node (lf 9463480452) (lf 3211601) (lf 6789149506826970382372) (lf 9463480452)) (node (lf 59926672416811) (lf 981902372551442448) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 95661807009838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 14966898758) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 3473791) (lf 6936741474914936373286) (lf 3691192343)) (node (lf 33538661834789) (lf 1135017065582231576) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206549) (lf 1135026961187029044) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599003) (lf 6936714436824497684488) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 100066497314868) (lf 1098981670956531760) (lf 8117288054694580748428)) (node (lf 32439015923739) (lf 9150593952646429409308) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763703452) (lf 9298140914424935563348) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 6789068428839538032652) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 8707601874500905631764) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 4295327760) (lf 14764802140) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 119852807651372) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 909817291058266148) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 3359067) (lf 801730896981262372) (lf 26939175854093)) (node (lf 59927477723149) (lf 819747494782369816) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523123217) (lf 8265042160611307880494) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028069) (lf 14966997074) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428900450345598996) (lf 119857706909712) (lf 103365233573926) (lf 10330428900450345598996)) (node (lf 93091568025198314593337364) (lf 7379454319987958022172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626206978123) (lf 1008908577555349562) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 7453250292487068925960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 1008906383028650038) (lf 1062970465587003440) (lf 1319063)) (node (lf 35738222026805) (lf 8264925063722461151272) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450596896) (lf 860280996443275272) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92368171745412) (lf 3359035) (lf 7305712375291212873748) (lf 92368171745412)) (node (lf 57727649128485) (lf 1008901980485435408) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399305) (lf 1135009369000722476) (lf 14027399305) (lf 14027399305)) (node (lf 138554371817700) (lf 14966669354) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 3260771) (lf 9002812838871671652388) (lf 3422724115)) (node (lf 1071961176664260750) (lf 116553870049304) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 1135007169977434164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 16376389748) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 6936804527508742930474) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 963856087935975452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1135020364117164096) (lf 6510321755) (lf 6510321755)) (node (lf 139104664395965) (lf 1098953083654111240) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4362346525) (lf 138549404860480) (lf 134152364916786) (lf 4362346525)) (node (lf 33538661785629) (lf 981877083783823400) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 1098983321566609416) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 9002776796880513089548) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3490065) (lf 909804095509233676) (lf 286725)) (node (lf 4362346513) (lf 1135026963804553306) (lf 9002857885863061717048) (lf 4362346513)) (node (lf 12685099164) (lf 7822320299542938452008) (lf 12685099164) (lf 12685099164)) (node (lf 1990819) (lf 738667311078342668) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3408193) (lf 9002812830075578630164) (lf 1138699)) (node (lf 57728186064937) (lf 109955995041808) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 119852807749676) (lf 5302214667) (lf 5302214667)) (node (lf 1958123) (lf 122609640030256) (lf 1958123) (lf 1958123))) (node (node (lf 10403094675) (lf 3260777) (lf 828752498369429540) (lf 10403094675)) (node (lf 26941189365777) (lf 95661806960664) (lf 26941189365777) (lf 26941189365777)) (node (lf 120410953392339) (lf 1008908577555300404) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 6272523563778688778248) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 92369915838504) (lf 8707709972986590625834) (lf 14698373275)) (node (lf 31339772813337) (lf 783712101364776988) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369947) (lf 1135026961187029056) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 828737105206640648) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3473693) (lf 103363488743436) (lf 872488965)) (node (lf 55528357437477) (lf 85764859985936) (lf 8117504244514963456060) (lf 55528357437477)) (node (lf 96718788228421268288176160) (lf 9150548923247225389096) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449944167) (lf 76972794044428) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3244363) (lf 114359142055956) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 954873077803057168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241787917) (lf 1135020364117164076) (lf 6241787917) (lf 6241787917)) (node (lf 17181802704) (lf 12348809272) (lf 17181802704) (lf 17181802704))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 8707800041680603316260) (lf 83418980840616371454885892)) (node (lf 102816619585683) (lf 109955995140120) (lf 102816619585683) (lf 102816619585683)) (node (lf 1531287651155091538) (lf 1117002666804314164) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 136905708437688) (lf 7305577260705321746440) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914386186381) (lf 4496818220) (lf 936849882931986480) (lf 103914386186381)) (node (lf 66524816023577) (lf 8265042150715703230492) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 9298276015816687157320) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 120955406614536) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3211559) (lf 1062926485121990668) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 927833887449874448) (lf 13556842570) (lf 88859811084653856798556166)) (node (lf 56630687883271) (lf 981880382318559276) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500509225) (lf 9932890132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3154255887) (lf 3277139) (lf 8707610890496253411364) (lf 3154255887)) (node (lf 59927477723179) (lf 756690501989793816) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 1135002771930906670) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867123) (lf 13556768842) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 89620666875920) (lf 11140464678) (lf 14429642899)) (node (lf 64324987412501) (lf 1008922871206674456) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 1008906378532094006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 8707601867903835865096) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 109962102112308) (lf 13556596784) (lf 270363)) (node (lf 103916399648923) (lf 92363272060968) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 9150593986731289870426) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 81373255860236) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13745036271623) (lf 3309873) (lf 93468420816916) (lf 13745036271623)) (node (lf 31338833174565) (lf 119852807585808) (lf 1062970465587101788) (lf 31338833174565)) (node (lf 1035945575865442438) (lf 900819985864507436) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846250187) (lf 990882084351082532) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361882121) (lf 3318163) (lf 90166933192740) (lf 44531361882121)) (node (lf 25841409253391) (lf 963862685005709336) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 9150512897748741242926) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135043461982863588) (lf 14764728412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946378251) (lf 10939170840) (lf 801734195516145706) (lf 1946378251)) (node (lf 65424633258007) (lf 8264898035527627112476) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 927851479636181056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 9002776794681489833992) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269903) (lf 981886984287633466) (lf 6936804531906789441586) (lf 1269903)) (node (lf 33539064504349) (lf 1008898681950601256) (lf 33539064504349) (lf 33539064504349)) (node (lf 9445746397716005126304) (lf 1004400582565707784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3285391) (lf 9002749775282748817420) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 76972793659404) (lf 1106053)) (node (lf 15033704604) (lf 85763786211344) (lf 8707773031077955321912) (lf 15033704604)) (node (lf 138551150198940) (lf 9298059825442386935848) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852597349) (lf 860285394758287372) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885902347) (lf 3522881) (lf 9002839851673342902292) (lf 2885902347)) (node (lf 92919941079177) (lf 138546787024912) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768011) (lf 927851479636181036) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 120952655151152) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 3285391) (lf 7674692301558441803812) (lf 14161207443)) (node (lf 35737416605737) (lf 1116988373152940056) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410819158163) (lf 113254932676660) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577650871) (lf 7453115184498247565320) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 92369916002344) (lf 8707800044979138199594) (lf 18143888187405)) (node (lf 66524816023607) (lf 900805692213329948) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 7822347338732888768584) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 103363220307976) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 8117459182130410602508) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 900805692213133328) (lf 12617318460) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9298140890235679752232) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 747678908379611156) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140957189) (lf 3490125) (lf 9932963860) (lf 1140957189)) (node (lf 1053944579064422562) (lf 1117002666804314128) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285802479628) (lf 1135024762163740716) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7718199347) (lf 14966816828) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747794) (lf 3416479) (lf 129753378816036) (lf 116558702747794)) (node (lf 1089973376620322978) (lf 123151745286168) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832804051) (lf 981901273039798324) (lf 14832804051) (lf 14832804051)) (node (lf 8389615731) (lf 8707529810309797806088) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914654638221) (lf 119857706909740) (lf 1098979471933243440) (lf 103914654638221)) (node (lf 136351858475176) (lf 8043708243428550230044) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 8265105228598277226574) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 8707854069482969071624) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 6789140490831622602772) (lf 4765048839)) (node (lf 127005338443943) (lf 1008898681950502928) (lf 1062960569982451786) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 100059182432300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757367775272) (lf 81370840555540) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11745222795) (lf 3424597) (lf 6936741473815424745508) (lf 11745222795)) (node (lf 59926672416805) (lf 981870486713761816) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125265038) (lf 963865983540789294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 1062960575552520266) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 4496654352) (lf 6789203551122010554406) (lf 963870385950048390)) (node (lf 31339638464533) (lf 1135030259721961496) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 8265096208204882935862) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 91268592222216) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 123156241842228) (lf 990906273405468720) (lf 221207)) (node (lf 138001260109995) (lf 981877083783659560) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 860264503768612872) (lf 1827031) (lf 1827031)) (node (lf 2105597) (lf 6125057699778824273932) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3424565) (lf 846758097833033748) (lf 40133852274697)) (node (lf 26940786663433) (lf 95661001654288) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 1116992771199516716) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501035) (lf 14966636582) (lf 8389501035) (lf 8389501035))) (node (node (lf 82209907356971112272592904) (lf 3473761) (lf 6936777502612443775012) (lf 82209907356971112272592904)) (node (lf 91277957943850287122137102) (lf 1134999473395925016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206735) (lf 9150539919346505515054) (lf 15101206735) (lf 15101206735)) (node (lf 1135043461982748884) (lf 852063) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107127827) (lf 136350381572120) (lf 11408900138) (lf 6107127827)) (node (lf 101717107957911) (lf 85765396987932) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 1008916274136809536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 909801896485978120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564823) (lf 109955995140131) (lf 7674692309255023198258) (lf 1564823)) (node (lf 68723570860061) (lf 9150404808059149271080) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 945830694914506760) (lf 942183) (lf 942183)) (node (lf 3416479) (lf 6789167508031340363788) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 97865930522636) (lf 1138823)) (node (lf 352291) (lf 3489857552) (lf 120958627840056) (lf 352291)) (node (lf 516151) (lf 9150512894450206359592) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 909832137485139980) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3227975) (lf 9002857866071852417044) (lf 10403029131)) (node (lf 92919873962120) (lf 113254932676624) (lf 92919873962120) (lf 92919873962120)) (node (lf 128657491845258) (lf 1008916274136809516) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040714415) (lf 909832140035276850) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3309941) (lf 9002857874867945439268) (lf 1220629)) (node (lf 11215841098488869093392) (lf 113254932578328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1089988771796639890) (lf 123151745286196) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13872528070710259515448) (lf 8707493781512778776584) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 1134999476013858856) (lf 8707854088174666743850) (lf 51131384569869)) (node (lf 35737953542185) (lf 1134992876326256668) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 8265096218100487585864) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 108860778528776) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 8117504218126684389388) (lf 11074084997)) (node (lf 125355399856260) (lf 1134992876326060048) (lf 114362497499206) (lf 125355399856260)) (node (lf 15369674885) (lf 95661001654316) (lf 15369674885) (lf 15369674885)) (node (lf 16040911015) (lf 828743699524943892) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020136461) (lf 3457359) (lf 9003074038853966594068) (lf 3020136461)) (node (lf 26941055131685) (lf 1117005965339246608) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523139655) (lf 1135030259721961516) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 945864779774967878) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 3359103) (lf 1062939679261524004) (lf 1237015)) (node (lf 33538930286643) (lf 954873077803057176) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319253) (lf 1008923970718318644) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255135803) (lf 738665108900970504) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 95668450787374) (lf 990895278289027120) (lf 121508719730837)) (node (lf 16644513960) (lf 8265105201110486532124) (lf 16644513960) (lf 16644513960)) (node (lf 1008927827197329564) (lf 9150593980134220103758) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958111) (lf 6272559594774731063308) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 7674584206371291693076) (lf 11208302727)) (node (lf 127005875364007) (lf 3490021392) (lf 134154378182736) (lf 127005875364007)) (node (lf 113812943986823) (lf 113254932578348) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 122606552743972) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3424599) (lf 765702103586127908) (lf 13892968591)) (node (lf 33538124849165) (lf 92361929850904) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223439) (lf 1135002771931004974) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028083) (lf 114356189388880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 31337759285257) (lf 10939269136) (lf 828753597881057318) (lf 31337759285257)) (node (lf 64325524299813) (lf 756690502795198492) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 927843783054721082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 6567806576947399835656) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778263) (lf 138549404860468) (lf 852016) (lf 778263)) (node (lf 9224227824150619963546) (lf 7379481348182792060968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 666607518017028104) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105569) (lf 6789140486433576091660) (lf 2105569) (lf 2105569)))) (node (node (node (lf 79791760605869319544422404) (lf 3473719) (lf 81370840170516) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 954858784151683088) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399367) (lf 954865381221548076) (lf 14027399367) (lf 14027399367)) (node (lf 13429788191944845590572) (lf 909832139498405930) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82209907429036952849055752) (lf 3162467) (lf 97867541135396) (lf 82209907429036952849055752)) (node (lf 131403384938639) (lf 4295327768) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618231379) (lf 954863182198259764) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 15839518828) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 89620667007004) (lf 1098971775351783466) (lf 10537361555)) (node (lf 135801968418983) (lf 900805692213264412) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 981897974504865856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 990866690986606600) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1318945) (lf 119857706909760) (lf 9002902918560800620594) (lf 1318945)) (node (lf 35738221912093) (lf 927833887450071080) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 105012488110088) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 93467883945996) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3244315) (lf 8117396131735627300876) (lf 1335435)) (node (lf 1400995) (lf 117653515730960) (lf 108864268189756) (lf 1400995)) (node (lf 1564847) (lf 9150539916047970631720) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 9396019212) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 3424585) (lf 9002902902068126203924) (lf 13624270987)) (node (lf 1400875) (lf 123151745286160) (lf 1400875) (lf 1400875)) (node (lf 7315628107) (lf 963883575726948396) (lf 7315628107) (lf 7315628107)) (node (lf 17181819116) (lf 14966734898) (lf 17181819116) (lf 17181819116))) (node (node (lf 29138736029701) (lf 3424633) (lf 9002902910864219226148) (lf 29138736029701)) (node (lf 32439284424723) (lf 1008906378532012056) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045651) (lf 954873077803057204) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 666607514862911496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280076) (lf 100066497314860) (lf 936846584397054000) (lf 85837127663781805736280076)) (node (lf 66524279119913) (lf 1134992876326354972) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 9298122893429356281928) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 8707773004689676255240) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1155205) (lf 3260709) (lf 129751768203276) (lf 1155205)) (node (lf 56627600613383) (lf 819747494782369808) (lf 134153707094086) (lf 56627600613383)) (node (lf 15302557828) (lf 900815587817930796) (lf 15302557828) (lf 15302557828)) (node (lf 1108016365720617126) (lf 909808494965243924) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10470137994) (lf 3244369) (lf 6936723459416915230756) (lf 10470137994)) (node (lf 33538124898341) (lf 1008923970718318608) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300615) (lf 954858784151732270) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 990900776048754758) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 3506559) (lf 801731996492890150) (lf 5838675991)) (node (lf 33538661834773) (lf 963883575726948376) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443416725) (lf 1117015860944044084) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 7305649318299359805448) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 102265520603188) (lf 945864778902454320) (lf 8117414157133615939732)) (node (lf 67623924949035) (lf 9298167905236374257692) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232471708) (lf 9150593983432754987092) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 6936642381429482881036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 9002749779680795328532) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 109955994976272) (lf 129757136912476) (lf 8486322021408760414342)) (node (lf 1035945575865450695) (lf 123151745187884) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906726091) (lf 945846088077295652) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3391835) (lf 828752495148138532) (lf 44531361898509)) (node (lf 90673421238059478307651596) (lf 92363272028184) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412305) (lf 9150485876150976970798) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028053) (lf 990907373118521426) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330428896601853558792) (lf 123156241842192) (lf 846767996390572070) (lf 10330428896601853558792)) (node (lf 93091568025198314593222676) (lf 7600815248872875294748) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398212635) (lf 1135009369000771642) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 93467615510536) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 1135007172595253302) (lf 1098999263142838320) (lf 1319055)) (node (lf 35738222026797) (lf 819747494782468136) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 1004396184519131144) (lf 141302345474209) (lf 141302345474209)) (node (lf 3219847) (lf 90169349013516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109960357789828) (lf 3391803) (lf 7674647256766074994708) (lf 109960357789828)) (node (lf 31338833158153) (lf 1116988373152940048) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362699792520) (lf 109955995140140) (lf 114362699792520) (lf 114362699792520)) (node (lf 1957999) (lf 105015977410608) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3309923) (lf 6936804524210208047140) (lf 5570207763)) (node (lf 1071961176664227982) (lf 123151745122328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 102258876825652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 1062970465587028060) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 89620667170844) (lf 101166478721066) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 981870486713892892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 981901273039798336) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 97865662087176) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6509830173) (lf 1008916278633300040) (lf 9003001997752602951730) (lf 6509830173)) (node (lf 68723570810925) (lf 1008898681950699560) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 1099000913752653832) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 801717702841729036) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 936825693676109836) (lf 155655)) (node (lf 6509830161) (lf 1117015863829921888) (lf 108863999754296) (lf 6509830161)) (node (lf 16912982202) (lf 8043681228427855724584) (lf 16912982202) (lf 16912982202)) (node (lf 1089999768121016482) (lf 1004392886252634124) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 2885787659) (lf 3440961) (lf 6936804515414115024916) (lf 2885787659)) (node (lf 57727649128457) (lf 116553870114832) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107521035) (lf 123151745286188) (lf 6107521035) (lf 6107521035)) (node (lf 1958119) (lf 1564720) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 3309929) (lf 8707691955289546227748) (lf 12013707411)) (node (lf 35737416622121) (lf 900815587817930776) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605092925651) (lf 1116994970222805044) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 630578717843881992) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 783718705078321192) (lf 9002857878166480322602) (lf 1286173)) (node (lf 66524279136309) (lf 7822203199355556839452) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869853) (lf 1117015860944044096) (lf 6241869853) (lf 6241869853)) (node (lf 9335178535360133824700) (lf 8707691939896383438856) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 846753702739410956) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 783712100156669968) (lf 9002947960054632546364) (lf 88253503491431971867082756)) (node (lf 96718788228421268019740704) (lf 9298122875837170237480) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986815079) (lf 1062926485121916940) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140957195) (lf 3375437) (lf 8117504222524730900500) (lf 1140957195)) (node (lf 90068884532266470469812234) (lf 963880277192015888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315529741) (lf 1117009263874179116) (lf 7315529741) (lf 7315529741)) (node (lf 1990771) (lf 14966784056) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 3219847) (lf 9002947946860493013028) (lf 117108525670547)) (node (lf 133603213631667) (lf 113254932676632) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509879316) (lf 1135017065582231604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140754200477880) (lf 7453151213295266594824) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121506572230797) (lf 109962102112300) (lf 12348489776) (lf 121506572230797)) (node (lf 66524279021593) (lf 9150485866255372320796) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733455517) (lf 7896161339924160348238) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 9127657480) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3309863) (lf 6272631656766815633428) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 954855485616750608) (lf 129755928952906) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848834) (lf 1008901980485435436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004648) (lf 14966489108) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301739535) (lf 3293523) (lf 765702099828031524) (lf 5301739535)) (node (lf 59926403964941) (lf 85764859985944) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 900815587818078254) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 14966931530) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 92369915805712) (lf 91266444820518) (lf 12282159239)) (node (lf 33538930286629) (lf 1008926169741606936) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 1116992771199598646) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 9002749773083725561864) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 113260637044788) (lf 990902974870536240) (lf 270359)) (node (lf 138001394393267) (lf 900812289283031080) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 9298167939321234718810) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 8117234002149041668108) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133852209159) (lf 3162419) (lf 8707628896098669903892) (lf 40133852209159)) (node (lf 22542605918217) (lf 123151745122320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 963870381587218476) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 90166933577764) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 3375457) (lf 1062939679261065252) (lf 44533509398541)) (node (lf 61026049810471) (lf 981877083783626776) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396644407632502259728) (lf 7896161322331974303790) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1135043461982863572) (lf 14967079004) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959660571) (lf 10939269144) (lf 828755793683021866) (lf 3959660571)) (node (lf 93696104730989123407855638) (lf 9150341751067296202780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 954873077803057216) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 801715503818473480) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564827) (lf 1008908582051905594) (lf 101167015591986) (lf 1564827)) (node (lf 68723570860085) (lf 1134999473396023336) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564843680) (lf 891817738707189768) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293443) (lf 747674507178983436) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 1062926485121531916) (lf 1138821)) (node (lf 1335331) (lf 92361661284368) (lf 114361557975096) (lf 1335331)) (node (lf 16912982172) (lf 7822347321140702724136) (lf 16912982172) (lf 16912982172)) (node (lf 7047258149) (lf 846753702135431180) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033385995) (lf 3547567) (lf 7674692292762348781588) (lf 5033385995)) (node (lf 101716168335497) (lf 102258876825616) (lf 101716168335497) (lf 101716168335497)) (node (lf 128657491869899) (lf 954873077803057196) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943791) (lf 122610311200816) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 3482023) (lf 103365099356196) (lf 12013756563)) (node (lf 26941055115281) (lf 100059182432280) (lf 26941055115281) (lf 26941055115281)) (node (lf 133605361377491) (lf 116553870213172) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 76974940848136) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 927833893154439208) (lf 11409358890) (lf 33537050976269)) (node (lf 31339772715033) (lf 927827290380206108) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767837) (lf 8265069196502723313736) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 8707709954294892953608) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 8707754992490189996044) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 954848888546885648) (lf 129754989428796) (lf 88255274414894044026257412)) (node (lf 15369674953) (lf 9150593959243499175976) (lf 15369674953) (lf 15369674953)) (node (lf 7449927719) (lf 860280997248581652) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3359055) (lf 129752305074196) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 1135017065582231568) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1495254456089526284) (lf 1008926169741606956) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577896691) (lf 990895278490615868) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 3441021) (lf 134151425392676) (lf 116558232961156)) (node (lf 1089971177395601554) (lf 136347495432216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206611) (lf 1008922871206674484) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615723) (lf 9002677715489687502856) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682637) (lf 123156241842220) (lf 909830483788398640) (lf 121506840682637)) (node (lf 16644513974) (lf 8265069172313467502620) (lf 16644513974) (lf 16644513974)) (node (lf 139103322218653) (lf 9298122896727891165262) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 1062924286098735112) (lf 2023663) (lf 2023663)))) (node (node (node (lf 79187223900077411688054791) (lf 3244331) (lf 6936714443421567451156) (lf 79187223900077411688054791)) (node (lf 100616656707719) (lf 1116985074618007568) (lf 120960238452816) (lf 100616656707719)) (node (lf 98531217821735768159698950) (lf 102258474123308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757233557544) (lf 1062930883168428052) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13892706443) (lf 3539285) (lf 7305676355290286866468) (lf 13892706443)) (node (lf 33538393350157) (lf 1008892084880637976) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092016033906830) (lf 981880382318706734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 13960208464) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13745439023113) (lf 95668450738192) (lf 6936777503711955402790) (lf 13745439023113)) (node (lf 64325255864357) (lf 1135043453861691416) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 8265123229802647207990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926889558125) (lf 747672311913824264) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221199) (lf 136347495333923) (lf 1062963868517138480) (lf 221199)) (node (lf 7010609527555859234970) (lf 1008898681950535720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 630578720997998600) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 6272631652368769122316) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 891794094777827348) (lf 40134926016521)) (node (lf 57727649128487) (lf 95661806960656) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1135007169977434156) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 105014769352746) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 82209907429028706310520840) (lf 3490145) (lf 7305712384087305895972) (lf 82209907429028706310520840)) (node (lf 91277957943849737030778894) (lf 95660598984728) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206729) (lf 8265105211006091182126) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 1826920) (lf 2023543) (lf 2023543))) (node (node (lf 6107127819) (lf 138549404860440) (lf 990885382684278826) (lf 6107127819)) (node (lf 101717107859607) (lf 819740897712635932) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1117002666804314176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 936823494652854280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 109955995164736) (lf 103366038880306) (lf 1564815)) (node (lf 35738221977645) (lf 837761893963087912) (lf 35738221977645) (lf 35738221977645)) (node (lf 942115) (lf 12818907144) (lf 942115) (lf 942115)) (node (lf 3383707) (lf 6936741460621285212172) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 8117369110137863028748) (lf 1204359)) (node (lf 417827) (lf 4295163920) (lf 12348883000) (lf 417827)) (node (lf 516143) (lf 9298086847040151207976) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 909804096918732812) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3260743) (lf 7453376399873705295892) (lf 11476770955)) (node (lf 828755251310133384) (lf 116553870213136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241787979) (lf 1117002666804314156) (lf 6241787979) (lf 6241787979)) (node (lf 16040960209) (lf 945860937054306354) (lf 16040960209) (lf 16040960209))) (node (node (lf 46730922074131) (lf 3342709) (lf 7453376408669798318116) (lf 46730922074131)) (node (lf 11215908654132547092496) (lf 123151745187864) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1089990970819895442) (lf 136347495432244) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872496543863466164280) (lf 6051198663690790535176) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85835946946058649289785356) (lf 95668450738220) (lf 828760191729549360) (lf 85835946946058649289785356)) (node (lf 35737953542169) (lf 7379535384781250838556) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 9298113886230101524552) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 8707754990291166740488) (lf 974959) (lf 974959)))) (node (node (node (lf 1122437) (lf 3178789) (lf 8707800028486463782924) (lf 1122437)) (node (lf 1368103) (lf 92361929850896) (lf 115462009143366) (lf 1368103)) (node (lf 15302557896) (lf 819750793317302316) (lf 15302557896) (lf 15302557896)) (node (lf 16577781959) (lf 828743701672427540) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771370446980) (lf 3490127) (lf 6272640672762163413028) (lf 85771370446980)) (node (lf 33538393350187) (lf 963886874261880848) (lf 33538393350187) (lf 33538393350187)) (node (lf 100948774286038799349235726) (lf 1135043453861691436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 13289119814) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910035) (lf 3383707) (lf 1098968476817358884) (lf 1677910035)) (node (lf 31339638579237) (lf 1008916274136809496) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482325) (lf 1008926169741606964) (lf 16443482325) (lf 16443482325)) (node (lf 16980599027) (lf 6567779555349635563528) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730829) (lf 95668450885678) (lf 103361072824368) (lf 121508719730829)) (node (lf 1531963) (lf 8265123215508996046876) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 9298167932724164952142) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958079) (lf 666609713886167052) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 90169885884436) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 100059182366736) (lf 9003002014245277368400) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 116553870114860) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 846766896274964516) (lf 7181262891) (lf 7181262891))) (node (node (lf 927837190347636870) (lf 3490135) (lf 8707628904894762926116) (lf 927837190347636870)) (node (lf 59927477723173) (lf 783718697226534936) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465169) (lf 7600959373956556062766) (lf 5436465169) (lf 5436465169)) (node (lf 136905641320661) (lf 14094426194) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84626873552489231146975240) (lf 113260637044752) (lf 9002839861568947552294) (lf 84626873552489231146975240)) (node (lf 64325524299797) (lf 6715371533333206204444) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 954865381221597242) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 6789167505832317108232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614215221262) (lf 138546787147828) (lf 15838576688) (lf 86441664369572614215221262)) (node (lf 9224227823600260169882) (lf 7600842277067709333544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 860277697908342792) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 6936714439023520940044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111943) (lf 3506487) (lf 1098959680723877908) (lf 110512261111943)) (node (lf 31339370061861) (lf 963865983540641808) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512009) (lf 981886979388424236) (lf 13490512009) (lf 13490512009)) (node (lf 16980484331) (lf 12819185706) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 3195235) (lf 8117369123332002562084) (lf 1204243)) (node (lf 855780147877691534) (lf 109955994976280) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026200147) (lf 1008906378532012084) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147447) (lf 16376127604) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 85766403620892) (lf 6789203553321033809962) (lf 10537361547)) (node (lf 7010591510958326464662) (lf 927827290380140572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1008919572671742016) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 74773770403848) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830105) (lf 123156241842240) (lf 9002947954557074407474) (lf 2214830105)) (node (lf 68723839311917) (lf 954855485616947240) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 74773770788872) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 765688909446594572) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 8707691942095406694412) (lf 1335443)) (node (lf 1466531) (lf 123151744958480) (lf 111063291478076) (lf 1466531)) (node (lf 96716463925156082222497824) (lf 9298113868637915480104) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547813) (lf 14966423564) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3457353) (lf 111060607123476) (lf 11476885643)) (node (lf 32438747504683) (lf 136347495432208) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241738765) (lf 981897974504865836) (lf 6241738765) (lf 6241738765)) (node (lf 15973843152) (lf 105015306682418) (lf 15973843152) (lf 15973843152))) (node (node (lf 46732801155093) (lf 3449251) (lf 111061680865316) (lf 46732801155093)) (node (lf 92487031319406406334308386) (lf 1116992771199516696) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995624981) (lf 963880277192015924) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283577) (lf 6567707497755597504520) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663780156267462668) (lf 102265520603180) (lf 1098976173398310960) (lf 85837127663780156267462668)) (node (lf 66524279119897) (lf 7600959364060951412764) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890978005) (lf 8265123239698251857992) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 114358336749576) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 134149814779916) (lf 11074183301)) (node (lf 30239724199943) (lf 837761893560287248) (lf 114362765934666) (lf 30239724199943)) (node (lf 1630279) (lf 927837185984806956) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 945860935041040404) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 85771370446980) (lf 3162451) (lf 7453232293481722200100) (lf 85771370446980)) (node (lf 24741897609229) (lf 1135024762163740688) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967755) (lf 981880382318608430) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 108858631249990) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 10939293748) (lf 828753594659766310) (lf 5838659591)) (node (lf 64325524299827) (lf 981897974504865816) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364884) (lf 1135030259721961524) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315739) (lf 7453223270889304653832) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939724) (lf 4295393315) (lf 13288128560) (lf 8117414157133615939724)) (node (lf 94905178124558541550665754) (lf 9298275991627431346204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 9298167936022699835476) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 7305577262904345001996) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 6936723450620822208532) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 113254932512784) (lf 15838576744) (lf 8486322024707295297670)) (node (lf 963883583378350214) (lf 136347495333932) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906726059) (lf 12819136548) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3473755) (lf 846766893926055972) (lf 26939175854089)) (node (lf 90673421238059478307602444) (lf 900812289282998296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223433) (lf 9298059828740921819182) (lf 6510223433) (lf 6510223433)) (node (lf 136905641205973) (lf 115455701016658) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330428900450345598984) (lf 138549404860432) (lf 9002857875967457067046) (lf 10330428900450345598984)) (node (lf 1499191) (lf 7822176177757792567324) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 9298059835337991585850) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 8117333079141820743688) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 102265520652346) (lf 129749620686896) (lf 1564833)) (node (lf 35738222026781) (lf 92363272126504) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942032) (lf 74773166424072) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227907) (lf 8117306059743079727116) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812293645844612) (lf 3506491) (lf 97866467393556) (lf 900812293645844612)) (node (lf 57728185999397) (lf 1135002771930857488) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 113254932676652) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 103360468844592) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570256915) (lf 3342691) (lf 7453313358275015016484) (lf 5570256915)) (node (lf 8781505959233624260750) (lf 136347495268376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 900822184887795764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 134153237332072) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 927831143905607708) (lf 9002839863767970807850) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 1008892084880769052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1008922871206674496) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 9002812823478508863496) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214797329) (lf 1008919577168183374) (lf 1098976173398753330) (lf 2214797329)) (node (lf 68723570810909) (lf 1116985074618204200) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 860268902083624972) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 828739301008605196) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155659) (lf 3178773) (lf 9395634188) (lf 155659)) (node (lf 6510092321) (lf 1135030262339436640) (lf 111063023042616) (lf 6510092321)) (node (lf 138551150198940) (lf 8265042157312772997160) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 860280996711710732) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3473729) (lf 7674674278363839266836) (lf 5033271307)) (node (lf 57728185999369) (lf 123151745187856) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 136347495432236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958095) (lf 778288) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 3342697) (lf 9002839860469435924516) (lf 14161191059)) (node (lf 26941189333009) (lf 954858784151683096) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211795902611) (lf 1135009369000722484) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 6936606350433440595976) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 92369915904040) (lf 8117477213021594533930) (lf 15944730714125)) (node (lf 35737953558569) (lf 837755296490618908) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 1135030259721961536) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872510601273245884) (lf 9002839845076273135624) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 8707709956493916209164) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 85765396856848) (lf 115461338054716) (lf 88255274414894044227608610)) (node (lf 581699) (lf 8265123222106065813544) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 860277698713649172) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 3391821) (lf 8707800032884510294036) (lf 24740957888523)) (node (lf 129205167055019) (lf 981894675969933328) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315628045) (lf 1135023662652096556) (lf 7315628045) (lf 7315628045)) (node (lf 7852679251) (lf 12819333180) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 3375485) (lf 120957285662756) (lf 117108525670533)) (node (lf 133602945163411) (lf 116553870213144) (lf 133602945163411) (lf 133602945163411)) (node (lf 1531287650685304852) (lf 1008919572671742004) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140754200461496) (lf 81372987424776) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88521223348365) (lf 113260637044780) (lf 101162049536048) (lf 88521223348365)) (node (lf 136901614297257) (lf 9298059818845317169180) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 8265096221399022469198) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 129751499767816) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 738671705970737172) (lf 2617319431)) (node (lf 100617059377319) (lf 963862685005709328) (lf 134153975529546) (lf 100617059377319)) (node (lf 98530627489893313900199942) (lf 1116988373152940076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 990873288258060308) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3154239495) (lf 3342675) (lf 6567806592340562624548) (lf 3154239495)) (node (lf 33538393350181) (lf 85766202163224) (lf 33538393350181) (lf 33538393350181)) (node (lf 8191291231262545068174) (lf 927837185984954414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 990902975072010314) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642887) (lf 2953076752) (lf 1062940778772693030) (lf 14429642887)) (node (lf 33538930286613) (lf 1135026961187029016) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164807) (lf 8265042165009354391606) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 6272640657369000624136) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 116553870114851) (lf 1062960569982206000) (lf 270351)) (node (lf 103916399583387) (lf 927833887449907240) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 9298276029010826690656) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 8707529812508821061644) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13745036271621) (lf 3309875) (lf 801722100888240148) (lf 13745036271621)) (node (lf 57727112241189) (lf 136347495268368) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 981884780365135916) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 3408225) (lf 1098968476816900132) (lf 44533509398537)) (node (lf 91276186993368266130636814) (lf 1008898681950502936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085573321) (lf 8043735274921919152174) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117027414004498644) (lf 852031) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107144219) (lf 113260637044760) (lf 846770192460939306) (lf 6107144219)) (node (lf 93696104730989123407757334) (lf 9297915703657241051164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 963880277192015936) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 828737101985349640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826971) (lf 1116994973108994106) (lf 9002839868166017318962) (lf 1826971)) (node (lf 33539064438813) (lf 819747495453573160) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 891787499385962504) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 6936723446222775697420) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1098955282677366796) (lf 1204357)) (node (lf 303139) (lf 2952986640) (lf 9002947957855609290808) (lf 303139)) (node (lf 532543) (lf 8043708250025619996712) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 891817738975625228) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033517067) (lf 3162439) (lf 103364025614356) (lf 5033517067)) (node (lf 101716168319113) (lf 1135009369000722448) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860593516682) (lf 963880277192015916) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040911055) (lf 6980100144) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 3178869) (lf 8117414159328276348964) (lf 14161240211)) (node (lf 35737416605713) (lf 4295393304) (lf 35737416605713) (lf 35737416605713)) (node (lf 1089990970954121427) (lf 117653516058676) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440393833) (lf 8117197971152999383048) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129237020685) (lf 1008898686447255592) (lf 129753781469226) (lf 51129237020685)) (node (lf 66524279136297) (lf 1008892084880834588) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 9298086864632337252424) (lf 8389402717) (lf 8389402717)) (node (lf 1056863) (lf 9002857859474782650376) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 111060070252556) (lf 9463472261)) (node (lf 92370051022980) (lf 963856087935844368) (lf 134153036005436) (lf 92370051022980)) (node (lf 14295834757) (lf 9298167911833444024360) (lf 14295834757) (lf 14295834757)) (node (lf 6912794663) (lf 81370236190740) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946296333) (lf 3408207) (lf 134150351650836) (lf 1946296333)) (node (lf 1053944578863022218) (lf 981897974504865808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1495254456089575436) (lf 1135026961187029036) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 16846332147) (lf 909835989198389318) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848892909928580) (lf 3506557) (lf 8707854084876131860516) (lf 954848892909928580)) (node (lf 1089973376418857106) (lf 138546787123224) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443416787) (lf 1117009263874179124) (lf 16443416787) (lf 16443416787)) (node (lf 8389615707) (lf 6125057697579801018376) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 136350381572140) (lf 936852081955274800) (lf 103914386137229)) (node (lf 136351858475176) (lf 8265096193911231774748) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053717661) (lf 8265123242996786741326) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 1098953083654569992) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 7305649324896429572116) (lf 9597689991)) (node (lf 127005875314855) (lf 1134999473395925008) (lf 13959495760) (lf 127005875314855)) (node (lf 118211393167559) (lf 4295393324) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 1099000914557960212) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3359063) (lf 7674611236765148987428) (lf 11745222791)) (node (lf 59927477755949) (lf 1116978477548142616) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712209) (lf 1008901980485582894) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 13959422032) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759301653) (lf 10939170832) (lf 6936804525309719674918) (lf 31337759301653)) (node (lf 64325255864341) (lf 756690502258327580) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 9150593966940080570422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366109) (lf 9002758780282980319240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778267) (lf 136350381572148) (lf 14093533232) (lf 778267)) (node (lf 9224227824150620029098) (lf 1116985074618040360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 666607515869544456) (lf 1843297) (lf 1843297)) (node (lf 2105593) (lf 738667307924226060) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 9932505108) (lf 40134926082057)) (node (lf 31338833174537) (lf 900815587817930768) (lf 31338833174537) (lf 31338833174537)) (node (lf 1477224663142154248) (lf 102258876825644) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8389501029) (lf 122606955397162) (lf 8389501029) (lf 8389501029))) (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 7453286336677250744356) (lf 82209907429036952849072140)) (node (lf 96218744414351) (lf 3490021400) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329751240) (lf 837769590141796404) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147507) (lf 15839256684) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107389979) (lf 756694358065217564) (lf 93465468076074) (lf 6107389979)) (node (lf 135802102669479) (lf 837755296490553372) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1135017065582231616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 945830694041813000) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826959) (lf 113260637044800) (lf 8117414167024857743410) (lf 1826959)) (node (lf 35738221977629) (lf 9150422822457658785832) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 9127583752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408135) (lf 7305676342096147333132) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 7453313345080875483148) (lf 1335431)) (node (lf 1351843) (lf 109955994812432) (lf 129754720993336) (lf 1351843)) (node (lf 1564859) (lf 8043735271623384268840) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 1004417075508805644) (lf 1941733) (lf 1941733))) (node (node (lf 13624254603) (lf 3293511) (lf 108861583835156) (lf 13624254603)) (node (lf 101166412513416) (lf 117653516058640) (lf 101166412513416) (lf 101166412513416)) (node (lf 7315529803) (lf 1135017065582231596) (lf 7315529803) (lf 7315529803)) (node (lf 17248919761) (lf 12819251250) (lf 17248919761) (lf 17248919761))) (node (node (lf 29139004497941) (lf 3252619) (lf 108862657576996) (lf 29139004497941)) (node (lf 1466419) (lf 136347495333912) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113170) (lf 138546787123252) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070710259417144) (lf 6124985639985762959368) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127537679366701088780) (lf 10939170860) (lf 846774590507466800) (lf 85837127537679366701088780)) (node (lf 66524816023605) (lf 900805692213428252) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820701) (lf 8043744296414825070664) (lf 6241820701) (lf 6241820701)) (node (lf 974943) (lf 111059801817096) (lf 974943) (lf 974943)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 120955675049996) (lf 10000375941)) (node (lf 30239724216359) (lf 783718697226534928) (lf 120959567364166) (lf 30239724216359)) (node (lf 14228717700) (lf 837765192095219756) (lf 14228717700) (lf 14228717700)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927))) (node (node (lf 85771370446980) (lf 3539279) (lf 747687701318516772) (lf 85771370446980)) (node (lf 26941055131661) (lf 1008922871206674448) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 837765192095268910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 13288333382) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 3408255) (lf 765703199339659302) (lf 1677910023)) (node (lf 64325255864371) (lf 1117002666804314136) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832803989) (lf 1117012562409111604) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 6789140484234552836104) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 1008901984982138926) (lf 1062952873400696880) (lf 6936696433977169445004)) (node (lf 33539064487979) (lf 9298140883638609985564) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 8265123246295321624660) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 6567707499954620760076) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 738671709728833556) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 102258474057744) (lf 14093713490) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 117653515960364) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 909832139095752740) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3539287) (lf 9002776810074652622884) (lf 9346855575561)) (node (lf 59926403915789) (lf 92362466721816) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 7822320302841473335342) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576213) (lf 14093639762) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330320810210796666888) (lf 116559171977232) (lf 7453331373773036159014) (lf 10330320810210796666888)) (node (lf 64324987297813) (lf 756690503600504860) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 981886979388473402) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 6936741458422261956616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 100066497396790) (lf 16375513136) (lf 1319067)) (node (lf 1548349) (lf 7822203205952626606120) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 1004392885984198664) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261111941) (lf 3522871) (lf 6936777493816350752788) (lf 110512261111941)) (node (lf 26940786647049) (lf 981880382318559248) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 1008908577555300396) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484325) (lf 11409285162) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 3228003) (lf 801730900605157412) (lf 1812111379)) (node (lf 1071961176664260774) (lf 113254932512792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63227757748243) (lf 1116992771199516724) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986798679) (lf 16375513183) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550643867) (lf 89620667072540) (lf 6936777505910978658346) (lf 12550643867)) (node (lf 9076653869361651925158) (lf 954848888547016732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 1117005965339246656) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527037) (lf 1062924286098276360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214830097) (lf 136350381572160) (lf 11946229810) (lf 2214830097)) (node (lf 68723839311901) (lf 963862685005905960) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 1062954524547579912) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 8707628891700623392780) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 729663413244969092) (lf 3391773) (lf 7305757406889440149516) (lf 729663413244969092)) (node (lf 1351717) (lf 136347495104528) (lf 9002920938456868274236) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 8043744278822639026216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876133) (lf 990868890211549196) (lf 1876133) (lf 1876133))) (node (node (lf 13624369291) (lf 3539273) (lf 8707773011286746021908) (lf 13624369291)) (node (lf 58827026571307) (lf 138546787123216) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315480589) (lf 1008919572671741996) (lf 7315480589) (lf 7315480589)) (node (lf 140753462198480) (lf 12348547128) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46732801187861) (lf 3506553) (lf 8117477209723059650596) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 102258876825624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 981894675969933364) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200477940) (lf 6789068426640514777096) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85837127663781805736230924) (lf 4295327779) (lf 846777889042399280) (lf 85837127663781805736230924)) (node (lf 35737953443865) (lf 7896107269240841109532) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103322218715) (lf 9150593976835685220424) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 8117504215927661133832) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1220741) (lf 3326245) (lf 990868890815528972) (lf 1220741)) (node (lf 56628540203047) (lf 92363272028176) (lf 8117504252211544850506) (lf 56628540203047)) (node (lf 47834058006599) (lf 954858784151683116) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500754985) (lf 945837291984273428) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10470137988) (lf 3195219) (lf 91270471270436) (lf 10470137988)) (node (lf 59926403964965) (lf 1008926169741606928) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300559) (lf 1008901980485484590) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 945866978798223434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 123156241842243) (lf 846767993437683750) (lf 5838921751)) (node (lf 29140480991253) (lf 1008919572671741976) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1135043453861691444) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 90169080578056) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414155484147122316) (lf 10939269172) (lf 1098987168514752560) (lf 8117414155484147122316)) (node (lf 94905178124558541550600218) (lf 783718697226567720) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 8265123247394833252438) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 7453151215494289850380) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 765693303735009300) (lf 13356032135)) (node (lf 1384489) (lf 116553870049296) (lf 16375513192) (lf 1384489)) (node (lf 1035941177416278150) (lf 138546787024940) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943819) (lf 11006631972) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143082815497) (lf 3490139) (lf 936838887815643172) (lf 18143082815497)) (node (lf 1433647) (lf 927833887449874456) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 7822347324439237607470) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461525) (lf 1062964968028889170) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345582600) (lf 92369915805720) (lf 108862791794726) (lf 10330428900450345582600)) (node (lf 31339772796967) (lf 7895963154052764991516) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 9298086856935755857978) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852565098911132447113276) (lf 765686710423339016) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1826977) (lf 927843788759089210) (lf 134148204068912) (lf 1826977)) (node (lf 68723839311931) (lf 900812289283096616) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714698912) (lf 122604673695752) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3252619) (lf 738667311682322444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109962438189190) (lf 3350935) (lf 801722104512135188) (lf 109962438189190)) (node (lf 57727112224777) (lf 102258474123280) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107553867) (lf 116553870213164) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 122608834625584) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570453523) (lf 3178857) (lf 7674674287159932289060) (lf 5570453523)) (node (lf 26941189365801) (lf 138546786959384) (lf 26941189365801) (lf 26941189365801)) (node (lf 102158438020455122562727954) (lf 927843783054671924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 1008895937198424092) (lf 7453331375972059414570) (lf 12550627467)) (node (lf 1515577) (lf 1116978477548273692) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 1008923970718318656) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131196) (lf 101164197019656) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362346521) (lf 1008923975214694486) (lf 7674692312553558081592) (lf 4362346521)) (node (lf 68723570745373) (lf 1134999473396121640) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 666609717040283660) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 846753699786522636) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p32147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118421b85072575212e30385f307870f0c2494313806a02e430d92190002187c88092df0c2e485c80c82d710824224016820f0c0e08ac41d87e3101220dc3ed8861106a1f5c43285f7006a007c8d280f50bee17cc15782ad076a0b7c190831323ca044490880af257d210600085f70c36486430f910125be00d400f80f50c2e485c10786070be63a84752810523ca1aa4972884b106a20dc3eb87db10ca218419083b525aa4ba48bd82b11082454417792eb020240640d380b6908317cc30d92190002187c88092df0bee00d400f810523ca03d410786a90c0e185c90b92e5109620d43eb886506420ed4974917b05620b7c083921125c2210428c86290486012c97352eb85be00d48d2831301ca01ec23c920ca5d3187c880820f0c36486400085f725be00d400f810523ca1aa407a86070c2e485c972884b106a1f5c083921125c223cc28c842b0ca617bc31392e7a40a11d421b52d58bee17cc15f92d49097083c9719019044e0b544259200a5cb187c9669100a5c7083c01582d704594b86215883510761f5c3f188bd122213fc36892d90aaa1d243a79201242614dc0d985b8a5bf17dc1ab83412112479401892db820a007a96ac2af22f5000630f8000909706bc05a4001a5b64b5490085f70be63a84752910100564064000917b25be0aba000d2db2202014c8a882670c2e485c1088055240a189c02191a505c2212c00052d580a64544108861b2432181c30f910104ce0d4c30b921725aa0b5411352df80a2013c00592cf078e07c296dd2db00a608a48a852cf835602d2114c2110c36486430385f70be6187c30b9101242e099c114822b057e0b541a092cf22f54b6e96d92dd8c3e440296dc04300aa481441a87d71082014c8a882110c4e099c12192db22f60b848d252db80aa4814313805322a220d43eb884100860844133824305be17dc2f982aca5ab014c8a88267043e181c96a8465052201fa96cc35325af1d4436852d5906e1f6c4808055240a4b4e3138646a5a30b2c8d252cf855e48041e091e4a59b09e48d252cb806e02da964c4b109764814313804908914ae6018807a87870f0c290851f2426159490843c39186244495c86d10e9e484a0d4d215041e181c2fb85f50be23a8475292bd23ce08b4844825f04fe099c1a9803f020a3dfc8a8832f065a4804029837104b20f0c00f80cb03e206a409452c78e1605241bc52c5858a0af490b861922014b0e2b28514a5833dfc07091a4a56f12ec22f4ea38bea006c00c861b0c3e4864880802b045a0d0419791e49d3f0afc16b917b012a4062022c61f220201148448617242e003421b85370936484a022c617242e1944214861b2432181c041800d041e3a7c751802d06ae4b0480c809522f610dc15f8519257a20d441d87d70fc61f54424880912220a9424d92130a564adc90881650d4e03ec368875100894b0630b849f242d1fb6009800d00f51fae2fa843a808b048c090800903ea04dc0cd881d103e1fb43f5882910220754022815ca57f147c07d8122a57b184c1ab822ca5771c2c0a4854ea57315542b2921108561a9c07d84fea56f083c28c85350a564864908835701f608b495ac123256720ec958c90b101120ae015820f0a323a7c751818f0316061c90985350a564864908835708561a9c07d822d106a20ec3eb87e30faa212445e88091222002415184ff02421b4409b80c70e5e158c0ea88db125620aa957c03b08714ab609d86f32557057438b92a9902e23bc48f52a78d0e1a7a952c68905f54a8e20981390dea0d9c38b886d126a2462098c7390add04ae098800f02554a8695082cb05923c4a950cf0105a23d0a040c095016901fe040800b00fd4a7e2e385e48d470404094469d8d3a1e7c35141038cce02842484101820604040f840018572000294bd2971081132634984c885f3106c17c47878b9a1a4c26647858f0a1e6c3c3529d8b9a1322423c7e9108d225e47188969143248c450529b8fae223a118c21704614a664479297924623fa454c90d1151000e49188488003000c000865305454a563f188c2a527189c22452918fb62402448c7db11214a3e30f92869097212c1214843924a210a946c61b0a7610ea17ac41b05e94a2e23984389097210c492884aa513248c420484d922e2132943c21704654a164758801921a2002941c143028e007a0a0c1450282007a940c73902f215ba93fc0c3061203c2255c671016212aa93ec05f04b5356643c8935124d108e20784228dd7041419646e58dd617d43724d579aae35641ce8385163135666ab8d4507062cb26abc39707020e5458e4d5598ee3fa416b917098ef0b2c16482b31fed31d689590e105a23f6a639cd5507da0f6463a8c770aee31ca6aacd551aae0f8464185771909355e6ac85771aad355663f83e11aa949ee0ec81e1037949e630587110d9949de0ed81e3037949ce1b483aca3cf083c11450e9843217ec192825c866b43a419a91e6a05340447ea834120510cd69399113066a47c2874d0e906920ccc1a290f8a4e349c41a4834521cd49d63d1879b02ee0f42939c337069a43aa937d0dd0682465a8f3d26f21d3479c19e835321d1479e883833923cd49c686d8353235549be87d91e30682480a936c4dd09be1344558526b80ae016c0f85269807610ea097c037025d499e16182cf05aa4312932c2070841) (ReplayFast.packedGroup 6 0x4a9620d92a4a503169c94042f788360bda17ec41b05f908be10b822e899b173426642a984360aa2156c21b05590aae10d82aa8ad717242b546eb843a1baa263c5cd098d13162e684c489971734265437788320dda1bdc41906f50df620c837c87ab105c1ea43cf882e0f3a1e6c4170799096e10c825a84af086412b425d84320972157c21b055d0ca610e8328865b08741964255843209522a9c5cb0aa515462e585508a9f172c2a7437588320dd21bcc41906f10cc610e833086570874195432f843a0cba158c21b0561152e2e5854a8a9b172c2a645e18b8e17822b9c5c90ae515be2e4856e8adb17242b645718b9215c22efc5c70bbd17762e385dc8bc7171c2f153498c324b42981c21b26054aee2e592ba838308740e052c788324b1a946c03f25194d1e34486a0a68b0464697534382b24d064748813923a204a46ac8ef11a921c648e8870a67f1a2434d533d80d23d9a99dc177036d4ce64058912a66f185c21d53358cea19dc30242f38f720bcc0f8533380be18e42315331819e032c00f532f8b7e1f1c2ea5071a0e246cc0c69008a65b0664413c88d104d4cae0b7873309e61582994c73b079d17662df85d8a64f1a143418604a64b23a448dc91d12352c662df81fb0b1a17521c7c38f16322b6c1c58ad896330e8c1c88be6871f0e941c783a116314c8e30f92eca63f1e743d2877c97d71af498f4b1d97d62c72990c5cb0e0e11542a8531f8222144a98ec7cb10924c4c3024d458cce18121e8c41707a1214643f885097d735141cf838917d535165fe838d1a894c6e020843a963b2c74574838716594c66989931780a6096a98ac5c90b96143a989c6370c661ee218fc215063d4c4616782d91f9d4c3e39d83d090931f2c424530d920a1fde47187f6a617030c17553098bde091442388fc87a7105c1e95307882e1cec1e9530582ee06f2981c66701420aba980c7bd0d8e1d6a17dc41b05f508ce10b861d04654bfe17b8d578d221a343024cf78426021415245e589da1f4c2f24b0d9aae2c3497f8cf1074633da97fc38907223452586cd57162e2c341c58b0ea5fb1e943cd8724a5f7084c04782a4a5e3085c97852f98c3a1b8a97bc0fb005a0d5c28f92bd25eb4acc090480b91c6202a979c039045d230e309820f118622f448589231076243c11583a50d9d4bc601c8232a5df18543bb86e2901b21fc40652ed808208c293ec63924f94bae08f8198a5d31f0421046738c1e009c33952e78c22194c109808525c60a8c972c00310694b867b687c90f714b7e04782a290cb248c43252dd8222145a1b2c41306c924062078900a5ab01640698462a5a300e411852cd812e123a964c17902ea123a962c88110b324d442c41978b7e175c0cb914191ce207e495881e9edb1cdc39ac7350c0902fe86f914104ca3db205dc0bb001a02fa12cc21904b14ade04b8490a4fb086493e5207839a03ba8f2c7390b4e1e0a8a8c1670ac513262e680d309913a8e04b84929d3f1cf4284856e979316fc10389010bae242644488ed91de23b2480c2070849223e399816f0779218620b874310931a0c3dc48418b8e16ac2f0482b8b92105c3a287b8901300fc21c41c18d7a044419641bf837e075c0e047f58c1a08aa3f4c62f0096112a3efd1e700e21f5e41b89250fe9000600092148ce7083c216c35305aa08b21e1c037025101160c285b8800300047bf861f220209fc1e186070c2e485c96891e710721f7c48488350fae23cc02292070ca2083c30d872324320a645e786730d8a1b0c5e492cd085a18f45e247e3830a15543a485b88fb700dc0d781288e4f1cec3dc47238e4e1e7439143c3804e4b72022c0450be60f0c213842b240a484430b9217092612442b284bb2426128490645eb8f961df21e1c04500023dfc30d92190c0e17cc30f86172202485c13f84910fc6406401d87db106a20fc3eb87e9118e223c2f583c324191f6e10791e704560b541ab80bd240206bc84445eb80023dfc23685f3008a124c2aa861b2432181c2fb88370fb6240432385eb0c4e18a4902915100be007c07a84a12426159490884ff0a3e08a484447e384fe0b5c8f388350fae223c1e184a524190f0e96484bb08d64812189c8cf126a203a114c1b1016d06a613f91e6808b00047bf80972032008c050917b258a084c00c80130c36486430385f10c3e185c880921704fe194c8f388350fae23cc252920d094e484c022921108561a9c2f78627240a11cc95b40458bea14ac96140018002185c90b4001a5ba00040d4804508f2125c90641a98c36000474f92190c0e481c04b9019005608a442487d7106a06a4971834123c908a60009207012e406401580a122f6194c30d8e9f041e020c00692190c0e0a941da8ea310761f8c40484a5094e48349098479086e146429585372422422407d83571056048a000c61b2432181c2fb85f30002187c880820f25be185c01a9217003e2104844802d10c20c4c8a88629045220d441d87d70fc623cc1e192cd885219442f743138c36486400085f70c3e440401a801f10c24b3418943c38786481a430c6a70d52484408891e490971d3c29086d08627187c8808841211200b430d921900024b7c1078607045620d43eb88f3109220ec3f185f7006a007c30b92170be23a94189917b0ca60afc42592070852023c2f782a30c4e0b7c902825d08ea)) (q (ReplayFast.packedGroup 6 0x1cc41df51518cba0aaa4e8c2c91fe119f610387c70bb105ae544816b099e19f469d87d3272927363e0862a8cfb4c2c0b5ca8926fa4cac3e9820902d64a7a315c42309eb1d74220c8fd110505ae9be82090fa605ac2f0416d84060c3c9eb416b89d634a42768d231a2a080c9be83d713a227342ba85ad0b4216ac69f8d371a5e1f040b593d9084505ae23f872f018a2224441887f116a22ac47e85630aba12dc25a84a922a205b40b584f50cfa18ac22080ab25cd4cae5448d3b26564f6e68a93d9861e31729bcc24706f607a4952532ba6564de469f532b9a2a1f1c10283d718ba4cac69480c527af02c49d6532b8f964cac95153d5853a0efa9bccd15040a0f5c2c7936ea6570f5c1028d150f8e4de462e8d23016213a499593aca7a7234c2a253d180d603c29e7c20500d64f362ec934102b94ea639d93a8a79700ec21b537d881a2a249be8d3b0f9a4f2c2679394a797317454493cb081a4df469d8b9118ba2a2405681f707ae02ec80284eb1a52031407787fb100222b44438d150806108c39d878d275312dc23e847f1a6e167c9d4537d951213845448c5d26fa4f2e1878d14a793066c40f88e70ba54df69be8b90a78f01ac07993c5a50a17629e1c8590ff54f062cf85e0a77f1ccc23f8562a77b10849b2815ca777032425c53b9899e17729dbc6f9027e15129dac1650b2607ec473881f015e066a9d9cfd91fe20acc80253b18bea0cb29d7c30901864eb6211937b01dd4eae99386a0a753060c2b84931904e24c29cac4d527294e9e267869ca74b0b5c7f853a382de1ccc1df53a1a6ae03ba1bac32306e94e7e3df858f0ce24d4e9a985d6a40f481c0cd539d8c2e10d29cdc13b02b94e6610485ad0bc54e5e104929ea72b4a8c69453938c324bb29c8c1790ae14e3e31c8460a71b1cbc2b1538b8306100a9c4c1d102a94e1e0c187450ae14e1608c8198a7071eb42a85381a6e64dfe44488ed0bb14df61eb81fb0b224dbc68a537b900622229bcc2070f8e108c44488ed09ba17629bbc5ad26c54dd621182dd10ae221a9b9c7c708454dc60198230a6df1f1c211936d9212175a9b5c16503354da604b80bca6cf1ce42b85365902e22229b1c2090bc14d862798560a6bf22b43fd535d8d120be29adc69305f14d6634082eaa6af2004411535591a6150a9a9c75d26a323f4473534fa50a03c2995c0c51a514c7644488ed265d4c6610485e4a6232144417530b89c22a2297fc13b02b14bde47a88e4a5d3013c02881f0a5cf1f9441652df83aa23da96cc01300f14b3e227855092231cbc48852bd818a03c2951c6870d4108be019822ea5271efc2c9934aa2df402c8ee82c522dd49fe34482f6a4cb044435e832e925b24b4409815ca2a31d6c307875c9793086498e42f388360bca58ec41b25fd24ee10c931891870d34461419783f6065a2eac7c30ba9212e307884a9273184c96c4937881e2f2249ac391254524ce2e0932a90931cdc424492b85aa4c42494c41526150e3e1c78b1c924b103c9744923841e4bda48ec2d725cd245e32a92de922317048a8490d884e4a4a485c02d25791fd610787f491df00bc96748e38dfa1c7a112c20f04491096207842485d3105417442a584260a92151c2130545121e214848691bf080c93f45d78b7e175a222c4270889112e213844a86cf104c1b3424584220912121c21104850bae20a82ea85cf105417342ed882a0bb2115c20f0455089e1078226845b083c1164321842a0c8218ec2150639223620792648843103c210441f881e107a20ec40f083913f621584fc888f109c2234449884e1122226c427089913e621584f88a0310ac28044fb885613ea2afc5c10abd158e2e08562896f171425b455d8b82157240dc88d1035222e446888a90ef223443b4819911a2062402c88d1009075647781d4904b23bc41248ab91de22aa45ac8ef116921fe47788de900723bc401481791de205a004c87f001120fe43f883e8ff321fc3fc486990fe21a23f2c8e30fc9231647188c48fcf24343f348b3921a22ca44ec90d11392176486885c90af243442b48cb923a232a435c91d10d5234e48e88d29137247444d48fd925624a246dc92b11b5232649588c8914f24ac453487b925621ea42ac92b10a923d649a88f48fdf24d43f748d9926a2362467c935119d22b649a88ac90f324d443c486d926a21b247dc90b122105c648b81709177245c45d48a3922e228a45cc925117120c649188308fab248c3ea48bd924622f23ccc9390f3123e649b879891ef24ec3cc48f592661e622f7c8f90bdd23ce47b85ee906723d42f7483191e617ba417c8fd0bdd20b647d85ee83ab20c40ea4829905e075240dc83303a91fc641681d48fdf20a40ea4171903605c2026c7ef00991f9e3f8804c80131f9c00447e58fca00223f0c7e100111f763ee80088fb31f6400447d58faa0022216c20f0c1e10b29a6c03f0a6e10ea1dec41107790efe20883be8ac317042b045418b8615022a1c5c30a8515162e18544896b171425a44b98b8a12e227fc42b09fd4d2e2df85d48ba316fc2e845d38b7e174a997c207265d4ca620b93288263172409845e58b8e179298bc219262d351610d8d44a61f105c98752f3842e4bca480c7c712014bee32a92faa5bb1af496e52e38c224b8a420c2091081223e208888e8fd3109c3f447eb80761faa74fc5c91d3d) (ReplayFast.packedGroup 6 0x892a60c61b255d52fe36b86df1aad52f63ce8550a9774a7c0ed929ca97319a434f54b783c215ca9fac0c927e952d63ce87ad0d3552ce379813b0a8950e610280c528721762a58c1830e8a15baa17c7bf285d52be100806b09c63a32a56c5ab29571f449b1537ba6f610920b1c0a902c6066aa54c70906f9529e3df857b0bad52962bc847f09a648faa51c7c7293d528610284db18b9527e10284e30bb1527637c813f06cd526e1ff829d25cd526609d86f30a85525e41f882e9f0709ec8714f679ece3e0c8818277234d3e0e142827f21b53d9e7b38f8304f23cda9a9c73126a521de2ec949110ee23c2a4ad2830aa1043e1c8810ea92721e49735491872204e4a47c6f506cd5236a4682d705a2438aa46d00b05963f7aa45d48b1ffa0b2c7e9548b85ae0b4486d5489a03a0b248825487a2664774164904298eb31d4a4382d70596401aa43d1d5059240eaa42c1490aa52b462bd8ad0a9071cbc9a9548184020572a3fc6f30e25319609c813b18c9043e09c94768217043c08581f0a8fb1cc49cf4bb78b1e16442bc8bb6a8f7140c2a5547988f22e425d8c58f0b2216245d854778f864f3610093cca8eb002ca39c01301792b060ff8ac0a8e308242d585de95830fc43e0839508412acea388ac109a62acaa38c4e109aa36caa37c7c10e5e160c315541381a21a1ca09546d82ee0f4aa35c79b0d414ffe0359400a1d343a49ff5469848e0bf258bc2ad0d162c5aa33c69301a6132aa32d0dd1ffe0af48b3546388ea0a4aa14c13f285151861ed93a3853a4e8aa2fc09528bb197415653d9a58a0ba29b9c40127b1215e103937290a70a741ed82db10a6215c42c888705d21e34211545b89a6138426e8aa0a8b305dc98754578d661b9a982c5ad04124c12a2ac30d015a3f3aa29c1670b024baa903c1f7100620949035451815e07dc270944fa6564a140774829905203baa26c205278a03c2a25c5030a9d03660b2841103ee512c0ca80d901c21fc44098154a897208440e88130fde03740aa543ba87605f419454498c2a1b8aa23c04704895116035815ca8770704a1d832aa887045c0fa8198a8830574a1fc81710e950f61a08f789773163c2cd8bb8a8771aec2b75439896e50de45988eaa86b162c100942ea8670414194543182921542a17d34b26a21d6a671c0c50186338a9a9c7bf26a5094617d824904a20ebaa16d33105f550ae0e880f0a8531be41b24d3b89c634eaa13c01502514f4e9e988b0a84b15c40f1929ca8431e743cf935aa7e724c40cd53db90261fc29cac9310eb520ce9488832a6b7091c17d81e906f54d1628192ba9a7f034c9ad4d3b87064f3a544c061046a0a5a0b5ca8927b605aa691c689281112ae10485de82d72a2425584e109be34ec691931902d534de01d93369a5f105c9f94d2980624ba400f4d15a6a24d2a5c8c035086d2c5e333929c82d712ac2678a891a5205ac2708d3b0f9617720b5c0bb1a2a2e449ca8d2909562a242708d3b0b5234bc5c880af02d62c5c09581191f7534a65448d15172205ac69f83f71a52166c8d94d29a84234ec5c88d1503f24f7c444882507ee15d4057819b033e059c69b8b170b3a4d1258cc1fb023234a458c5423903e066aa10c4e10955507e0bc85a103794dbe103936ea83b17cca0dc5ff0dcd506630e92eca82f00cca0ac619250d504e22984caa81b01a4078540b8846066c682c8251111317606280ee89572a24255816b1a2a317418791af07e60fd41ed8b911a7e34140bb930728160254a0682ad28231a24a07c7cb0d4150362f9865d25e2473416a90dea81712ac62e830f01624012a04c7d30d414e663e69398a80f1f4c94f540583b64a7aa01c0af20094dde46788e50bb105d63e6937682e705cc0ba801ea80304e40ae53ff86e20cb2414c80110514fb646d88aea7b305dc98353a982e604940dd4e8d8bb234a69a0815e895712ac9ed8a888d6f034c95244ab95124f649d486b7041231743e984eb1a5202c406280ef0ffa229c25585e099831f041fa816c895715d42d085ad1a6e34fc23f84aa939f22b425b46b795124f649d4816b139e34ec68a87c727da317480386b727fe34fc3e58cc108363a342c485791a5e34dc2e4928102f21ce48f285710a1219d495b933501a64c4c9524e8d88361f2c0b58d150f8e4f644e78e8d2366175c1ed88eb1a0a20040bb873b261e03bc3c1878101821acc9529313266933063e58c5d02d633049d783db1a0a05dc39d93070f06025433a82aca7ff163c1fa91b28d6f2a2462e900702d634543e393d90aea06942eb936f11d60f6c1fa88011a0a34fc077937d082e1cec98787cb260e03040628cc1012a4a946948689017217343dc800f06e61adc19653eda7da2a229fec29d22cd4fee343869aa7f31c0c3dc53f788fe4fd634084b6a7e71cfc1e893f18d6e1ee29f7c68105d14fb60588c5ca7d700f494353e98c924f9e9488836a7cb1aa441853d9840634523a1c74307a54f5e39c859f0f054ea69eb8a891a2a13ac69493d9151205ac68a8b91015e4ea468283dd27c702ec7ff53a983ee345406280af01de200444393df1a7e1fec45693a90f1a4e549d653e182ca0f740cd53df87ee1f0421153b587d64ed29eec80111d6174a9ebcb911a7616445448d1527b207dc9b7939587e631729bec0c3061203ba995c59326171efc2eb52e782ca))) (q (q (ReplayFast.packedGroup 6 0x1b4442581850e9216e492c551d86ae546e10788c7117a20fc487890b0ce21b42a8cc65323ce4b9467b52f5a5ea4b8aa42c70b2909545e2f985f10976117c0098490a60b100498255158f8a1084a89d4d30e25544600c80b8aa1f184c354822b063e219441a550d8fde2202a05c1f92815542e20b94d4aa1303fc35584feaa0f1dd4a81c6150dd139ee0f6822b04c239ea11ec1ed0422105c20d823f047a20bc3ea864f01060ac2a80c417189a313c1ee8b6aa9ff196c33c54fd85c23a12736c1ed045608b413082bb055239b2a7dc3df189d538630a94e0a9d71f14389842529a7222c49054d1864221a6434882ea8e71f1421253e987ee31e2986c5f30bfe1b8296bc55709fd4ade3ea8806a567004c05c4efd805e51ca774c51f0d4e4b5a766c00f1d97006405b4de5882e106c32e8de49d830b5c8f344b3809212ca75ac071261a191a259c4b308913abe29d812c9d43225c4164e9d8caa4c4497d4e9587220e8c6304e9394a639ce6198309189d39a62fc86789caf2efc1848bc29c9304eca3f8e3da552056271cc65b256d38c630a87750dc12f6ea698bda9c5b01240394e278e2205aa710c5ff0dc5382e00580150259381e33588309c0301240a980729bf3189c6f44df786560ca42fd8df3802a09726f2c095056137863da87a30d353766313846b1bd1375670984fc84af009c1a087f483db39a4a8381ed0c0e187c30d8617083610642f8825704be097402984170be6004c15885f5002a0cc46ea80431dd23ad420b841b056239d472e846b004e3bd41098627084e376474b83410fea20d494d8831121a195432984b109223b2a6ecc6a91d2d37566fc8df71bca37cc6ea8dd91bc2194c2138627041e0afc3548341106220d41134ded8ca620c23f9c00f087508962fc849083db1e8c20c87b103da5344392838f1d4107b673481ed1c0208946f646cd882e1064a7542258fe6089421c86cd1c16389c720804904be119420c8ee91dea189c710860b120e381c3244e279c1601242328519082e106429785352a1239047748ee11daa03ec7108899118e243425894fd1d82155c27f86a50d560cac74b4e21804a097c20c87f900e6054c1d68ea09c17097c20b87a308321ec4386871f0daa1c9419582891c163902707d2951129382e23280251dd23a5c72e8627067e18349f487f49c0339a4a838eb48d9b1fcc112843908ca1464a83928d269a14c475a81dd0f4617840f287ab0ade1ec438f825f08323ba477a8ee11daa189c3538e070c16192448188fb0d9a163c2c18dc283db07b43f982251c0210e2703c3ad29fd1f5e3eb91e69c0311e47664dd1877a4bea6e5c8910fb1095607c833f25650896a8384170832106c005800d001e008401f8035008200ec12a825d04be17e42fd86210662372c75a841708360ac41128e491ba2389c716860d08d60af48f38de9906e4a4432342259bda109c20b84190662106c15880491c02124c6f480871cba08942358ee8844b083c0248427082e1064198822525361f5422580fb01f214fc28b8e949c031464a848e971cba083c19f80f91bfa1fd411586131df937f641a883d0faa202c05481229b97105c20d82b11c4237f47078e0b1b963804703846b067e012424887f5096220d494d890c8fe7541c20b841908364c6c21d8435001600340078021007e00d401d825504ba097c2fc85fb0c420ac470c87b103d61544289841708320cc475a84270fe639246e88e271c5a38c471e860d0092083c15e808501fe54048f347f39cea109c04287f31bd9384e462883c8fe7119472e8049082e1064198820f044a4a6c3ea844b01f603e429f85131d2908963f9883500e202c411291e7067e183474e41edaa0e105c3da81ed0832106c26784cb29f64c6c21d800b001a003c010803f006a00ec12a825d04be17e42fd82b109220cc470384991bd338e47578e731bd2395c749842704260af40428049067e03e4a8082249c0f38846fe8e0f1c16384c6e58e011c0e109c10a833f01f2012404787f52a031f9441e54fb899e07b43da950709961e8c0ee94fb085e4a7ca2dd45b24da363426a8aa8a9f7133ca83843929f6540ca7e95012a131eac0f2852f0a6a15baa81c4392a063b8424a8ec0aa0f106420d95058c72017c12e5503899e53ec0f587b10a6a14ac2a793332a03133c3d181dd253e53ec3d8871f08f6533c1468ab329ff3a8477a87111dd153f620c841b091a123c2fc801304b953ee3da81ed0832106c265845108a60972751c65b1d4551cea39807aa9f312ec08144458c4e1112a7bc05508c153d620b841b0cba4cdc00682b0a9e7186c29a9268a9e3105c20c81110d7a0cc2a77c03508710aa620b841b055131ae643838918d553b620b841b22a153ae359832aa9d3186497854e78a7206c409554e5803204b2a71c3b70ca633da097c1b1025d538635887750dd1537e0db818d17122e1c1ef8b928553025415452b382424acc3fa54dd88d6189c024844a8a6700c429994db820e04b2a6cc8fb1075535e01a843aa9ab1ddc20254d3a9a60e1c1c68b0ea9a72b5c1c48bdca9a310641d454cf8832106c0298254a80f13aca0354cd87e22492a65c4110e6223d267ed4cb1a120f7c67e54cb87ca0fc46a854c990da2202a63c21b04320bda9f8c7cf0d351aee35d93f0a98b2a042708d12a9871cc43ae4225805a) (ReplayFast.packedGroup 6 0x16e63538005086a201c40588bd122613fc36885550e9216e498c85b08c7f184c1ab851f0d4e03ec31f470f86a2063495a822c8867196c2484257806a0084006804504ae10c601a80411e7d095e30983570a3e1a9c07d825708623eac219863f906a20f441d88bd101623ec27f92bf0fc61b42219c20f12160b247bb443186ae083c28f86a701f6063c95f8807256222f441d84ff121615542ab82bd1f363d84158c6670925095e30983570a3e0ac2022c0351f51001601d8035008200fc010800f001a002c30d8617086210cc02280050a3e3ea4005800d001e0084002851f207a002c006800f0042001428f82572259140614290e684af002c006800f0042001412b851f24c1095e005800d001e0084002851f24be09fc30382d723ce20d494d851f0be6019424884b1077e48ec34e4065893e491a002d0ab1e4e17d42f986070be23f0c12b80050be6181c82a8065213910b62d885bb066305e42b94065892209fc16b91e7106a4a6c25883bf212e129425d90a2800b42cc82c909f0d4e09fc0328493092220d441e855509624a6c45e87f7077e426423084bb0a7e429c280846d01c600140384257893e42b2032c27f0e1e095c84040458bea17cc30385f10042003c006800b085613c4a8f804500ca18fc7e38fb11f92083c353842d106a20ec001929b117a23ec49c8fbb0fc21fd47df86511062189c7de84610a7e1d2c7db884b1f664bec95d83b50661212e2fa800f07824aec19847f5892612442aa84b109f20efc29f84611f791f861658fb4885b09fc2fa8607085a095c8f38fbb1f6e0afc3368fb28c7f18fc856474b84fe1a9c07f8dd504ad1c3e8f382d3057a4244832866d87820cba31fc5f50be6181c2f8863f20aa129413f82d723ce20d494d866d2152127c8508491097612c41df909a8cdb09fc16b91e7106e4a44336849f222a13c484a846125760cb2336c6a704fe0b5c8f38835117a4a6c24984910aaa12c427f84f9000a14fc2309521212d18fe2f986070c7e20d4336827f1d8119b625290532092127c8288493092212ec2aa84b1209e5424313846b009222fc44884488c7f17cc83e88bd2a12127c2aa8493213901962fa85f308563cac78a8f2d1dfe1a9c03292e3106a20ec00188bd11f624e4790863f1e3a54242aa8493093e3c9231fc32f076a0f0468d8f1880cb083c2fa860706820d4c1a68f1d1e423c7c196832f06d20ed41e08f171e3218a432993111a3501162f986070be20084007800d00163d3c0328f3f0d4e03ec215820f06ae1c3c789863f09fa13fc29f855508c2124c7848f0b0c4e19442ab85ef1e1e23ec95886d1257e1d24022463f86ae083c4639295117a20fc48787f512161b44367863f0cda17ba387cfa706ae0ac635380fb25c620d441e883b117a202c47d84ff257e1b444258555030a1d242dc8fa280cb1a9c07d85f50be6181c7b1806505620d5c13f822b106a20f441d88bd101623ec27f92bf0da215540c2818f0e92124c2dc8315a4b6127c92042b18d4e03ec2f986070be210ac8958315042a0d0c158880b118a4afc4e3804901521f9218ac4a50be643c418a88bf1122127c8778491097612c487683bf8c4e11ac0248448862b13fc2aa8493093e43ba158c2b1100e22f47c742b192261a9c367870f0e2244ac368874b216a03ec21592bf0242062c0c3814d1f0e4a548798867042a0c7c19082b10c7e19ac2f742b1876a1ef442283150c52011c12185ef05be194c15890d0862b218c427836710de21cc436887b10ba22041df84210ca60b1404285ef05461f8431180c700c60c5417544b38c4e11ac25940658c0e17c46fe806504be0a1c1398851220a3f4486148518d4e03ec2fa85f30c0e17c485a93b1065e09cc1438851202542d61aa8ee9031a244c40592bea027404c42788c509fa13fc29f855508c2124c85a5013a0260da47b3485188d6012424f8851092612442aa84b109fe383c4864851a1fa0da485e40658be2181c6fe86a701f617d42f9806506aa0d3c196832f10a2231c48384fd09fe14fc2aa8461092642d488ac62708d6191a85ad119093e4452428c3b506ba21444238fcb20260da488290fb1a360f048645013876a430c68d90bb078242d268dc653058a33da4e3c4fd0a7e118488b40658c0e37f407d85f308563e3c463880d257e048468d8065138e02a40044f8f8d4e03ec7c3c4ff0aaa124c895849f223937f607d842b041e0d5c13f8dfc9ec71a9c07d842b1f0e3e3c7ed827f045620d441e883b117a202c47d84ff257e1b442aa81850e92161c7b14fd186d2096a7e5c629288d3e3e1ab8355069e0cb41978fe11faa3f4c1ae836907823f2c7e682110c5209cc023865326113e1e7c3834306ae3f427c3cf87050a09fc7e74f878d4e40ec7ed90132a3a08aca84883d1076155440588fb257e1b4442581850e923d8e2dc90369e9f3d3c81e46498c4e11ac3244f4f9e9e4982421c8430fb137f66fe822a9e9f17d43038021001e54947a28f4f1e8a0b5c62a4f4f85ae0cfc1a88f7d1f1e3e1c1978f4f076a0f0413395191ec53e1e1a5832d06d23e1aa92c4a5225a0b5c24f9253191a11ac923923baa2e48eaa91c36906595486235890c9bfb20f440581211a3601946fe551fa156497c07d860700421a9c92e91292072083c16b83572a3a242c27f883d1076155440588fb257e)) (q (ReplayFast.packedGroup 6 0x1d6243fc62d29d206e2439c61d25e121be1e0840490cf172c2e492dc90cb0df41d64863a6721b4207ec0fd10c62d142c98b4690c715f42c38b4a90a303249f7484f807a08ca426c0c90d024f623f3c2070f8e1cbc2bd83f1299a1f8e220875a8e9b11942e585cd1dda37c42358eb908ba116c00585f108711cce2ff86788d9f172c2e486ce8e4f1ac498a470f836e16ca367c1070a2119fe30c93708cdb0d5c115462d8c324faa315c5c90b9a17be32d848c88631efc3b043218de604ec3e283a3084a221440988d3123605742a2846b0e2d0c7e3a2818307a50a8e3e0872f0c55095e2c78713264a4d2a120c219042e0a4211dc05f271d062e27484ca830f16fc2c586c50baa04f6992871281fb2b2c5688acc81531f3c392404d8f961c9a022c2850c8d002601a80411e7e002402286a704ae1464010820f0c2601343f183570e1e02a418b813d01fa0af44858835107a20ec00188bd101623ec27f92bf0da21b3c0c3818f0f7a1cbc3ae892f124e21fc43c8dd10ac504f61ab86a70a3200d400692e3106a22f427f85550926127c7cb40fd8152008402680450c26095c28c87e30e1e002401a800d1eb60abc1e08f8a81530134022861304ae1f8c1ab80090d4e001401a800d01520b5c15e85191ef63d6c15783b50642219448786d10e9219e47d340a98042184c28c870f06ae083c35380351216248c41a883d10764a2443288bd101623ec27f84fd257e1b4436785c10276062c0c3872f0f7a1bcc7bd8321063e10441c892ad02ba203c4368879119e1fbc47a949d25ce1514171862d04ce029e0258242809b00fc01a804c801300d401f8009009b03ec793400984ae011407e85ff0c9e1a9c2178519006a010401f8021001e002c21580091e2a3c941078613010e029c41a804d12260d4c1a6832f065a3c8478f83b507820da478c8f17057a33dc8f38e9d109e08ec3f240a78bf2193c21588bd10621f5427e853f08862142026d2e3045a3cac15e865d1e310026218804504ae00241a182150c9e1a9c28c80210856184c387804d25c6218c97a88351076062c43288bd106223ec190831f09fe13f436886cf0e6604fc1c885c10e9a05743f39493101d0136022861304ae00241a182150c9e1a9c28c8021085601344858923106a20f441d8865117a20c440588fb063e13f495f86d10d9e0e44053818b0f7a189c956404d806a0af41648f77006a19747a840098a3200d40208021009a02a421886130e1e04f441f800912163e3415e865d1ead04f62188613008200d402680a901fa193c3538519004210ac463882f09fa029c3138443027a242c15e8fad0cba3d7a09ec8350faa021c7cc40a7885e002c2fc853f08c200d47c94009804210c430985190e1e0d5c0208035009a02a432786a70856203441f92bf0242242c115818b031e0af416480a7001204dc09e85ef11f64a5436886cf09fe1cbc3de83a5125a1d7209ec25f0bf2001401a800b047604f4120866d0cba0a8c7d5466d9ea63f447a342a38b723dda120cf811eaa16e47c2413d8d4e10bc28c80350042002c46184fd0a7e110c2308f928153083c1098f430cba3cc2026c035008201341078f3e809b183c32786a7085601340548830809b0134010860f216a17fc01a8041001e20d40638f311e6a19b479c40c785ae242a054c02101fa17e4353842f0a3200d4020800b085622f427e853f08c202a406387d48153021c79e83570152218a063c443093e3e42026c0210c1e42d432786a70a3210ac10982c5018e013441840c7858a021410980210c1e17fc32786a7085e146401a8041001e002c41a890b018e3cd2026c0850426000c67b804d054503f62ff864f0d4e10bc28c8035008200fc010800f0016196c33389c701fa3c547a18f3101f6183c1628213010a031e4268866809b10ac45e87d509fe13f409e80c70482110c447887b009903f64e383170016003c010803f008200d428c842f10de199c32d864f0d4e10ac107861311e621cc07d80fd106a20ec6e98dcf1e563c64001883111f60b5c49c891d19ee1b44367867f0e621ef437888f910f60ef24e3c035007e10c447980ff01f63c72479c5190c26002c0078021007e010401a842f10de1a9c32d866710e620ec47d86cf0da21ef4107864f085620d441888bd0bf213fc27e85c10a7e1cbc23088f31eb61f9e37b820f010a24743ea84150cfe04f4063824108861f9c3cc48f39ec23e5404284430fa921ce971822d057a3d82426c5f90c9e10ac427884d118a1f9447984fd0a7e110c439486f90de244e489834106863c52489cf1d06ae3cd2437c6670cb617fc2fc86a708560cbc19683b510de3c547a18f3101f60d3c10980851a363cdc4278369118a1f9479784fd009614fc439c4611e7521be333865b0c9e083c1ab8613069a3cac78c8f1f1a360da44268f1711e618a4794486799ee0ed4197470f85a61c3a431d2b525c521462308f2284af095c3f1484b8f9e1c7c3d68698900f383c27c47f586a60b4c11647e3806a00fc79345b98ef618fa12bc2570b7201123f0c355031a4afa2dcc4310a3e1a9c07d8005006a008410783570c2616e43f092bf100e4ac440588bd1076244c27f890b0da20af43a486790cba196c7ae85571eb11f862dc8035031e3e8a31fc65d0cf116e63098357041e147c07d80210c7e242c2dc80b3257d) (q (ReplayFast.packedGroup 6 0xf527a0c05f04b13cbe797826d1e814df602d937ca82744ac15c90d0a7df4fbc9b882b921a611ac86653ffa1aa0adc7f05297a52e191a9fbcf2527df3d0c15c8f30a6570b4415c8fcca5cf244c7a247dd8f8a07fc99541718f4e1e7c973413d8d8e04f42ec411b8d8e1ef406285c503fa1c4c48f8919102e22d40ea94cb11ea05640ae84b701ee023439781170236018c0b887dc8817060c0bc840aa7c308049f04d3b827234ea9f0c6f502721f0c2ec88e927bf204c438891b06ca05641a1871286b70474364835aa7b31e7c3d68724a79f1ef43638712a17f44a413690bea78f0f041be53bf8f864ec610085d8a75f134c97a53ad872a2f0a9d0c1a301693b2e01b8ecaa71f04e49e647e9908a225c3f4537d86da096a9bbc4c100be117a9b8d13326363d0a99ccc95074631ea995d4912992108298ec3c7055d4c6e2359118a58b1f0c96252f583fe4bd298ad3430bb14c4621f8544a613081c97a52fba65e242444652f58f8e4dfc44652e78b521df2653c71124c1329662a8ca70d8e3292765c1af1d9604a296fc1b501754b760858516a493160c23f9248a5af313c3658c7ea59b1e7c3d6871ea58b249c2ec52b7848e0dea95acc4f073a2bca958c11d16ed4ab637a8716a5134c942ec51fda3fa31e694483f107b231e2944cc6f07ca3222940cc8702d60e5457e5247812a02e2920d2b7024548ee36586c9196902f61e9946d02fe02f28fecc5f29f631328f9c02f0171447609d93cca22f445c16782cd1fc1445e7ea82d12221445648c8712a20b02741564e7b85e20aaa393c30f0e4d03fe21580fe925b147c4964e6d9cda39ea746c2011d19214e1808852a1fb1e9ca354251819e0942877c1fd278d43a610193ac9ebf080c7af4ee986aa3ba2861c3412a1d061e3de8186808b182402250bd8af6520a12ac02d04a942d626d9438a167016c87450b1a91a521a853c7bf286942860fe93fea13f080c9d7509b89c64f3a49dd4cf12751fe62be87f8845718341154ec180563b02026c4170099031e10780c68fc300a43f050998586538a84bc0c927ed05be0b793bea12b080c9be45d58b7e1752126c52d29c105160a2824c8353009c0d44fcb84e63f2a0c5c687031542460fc93dea1030824a0f507f83f64caa485c20f121522363e3888ca0f7044c355507989d2504a832c5c92501416682c8301060a260a82cc98b05fe2682828c405202710347e8c17707a93f1e30f92f08c57147c3154fbf9ece09d41418f409f7b15942494fb38e1650c27cac5a51f290d9637a83649f5716842554fa9812a024417c4f9b8bae50dc25c4f958a063e3a7c8c019001e06b405b4f8f82f215ba7c6c7ad0f4e1afc9934f8780ba11727c2c1e103b206e27c1c63108bd3e0602c81f0849b09341bd4f7b85020a1c7c14f639ec641f419c90549ec70d4419d90f29ebf0c2420e92c512513d76147807e9eb73d6c19f835723e93d6e854834120f53d667ac8341067e426a7acd07906ae47ca7aacf5523fa0d5c83f4f5586820cfc8584f538d760cba779c1ff02b12e660fc820303fe282a593cb991de6343408b8b269de7047c08c8b0e97332b1c5c4811d17313b4633380a10b4e124a752c68504b91a2e3458604926f1f1c49b4e6b812a0aba700c79f0f4e1df2482c7c90e3d1fe60b387f8918b07ec0cc47f983f6066a3f9c38b07122d22393c1f9015a03149d093e08e1f1f0ca3f45118fe61442315c02d06ae24b22f4d29b106212041df45578f8608049bb9498846308c470e81df1dca1274762862b094e3bca118c03b0c3610eca798ee50e1e3b143938ed90aae00ec30d8e6b19ee146429d8e4501f6530424a84651da223cc6f88025118a17a4304860d09fe3bcc73088c7269208c43fc825f1c023a92462c61b29e63b943878ec5092a3b444798df12982119446289051cd2011474448c58e4e3b6429d8e4501f61464a798ee50e1e3b1430d8cf7118a3d4c2f68f551eaf12547684f558076109c4798df1009200943f2808301713d4e07d92d69e9f1acc3714f478c1a191a118c61d051208c248bc20f12164b9448b4f3d877e3cee44b883c9e7310043c04e27869e389a115c27f04553cdea6c822a824300b409045b3836216ca79acc5918b615f45b54f2b851a4c5a794c5ff0bea19e2792c09505593c8e13c827f1bbd3c863fc88989e3b4a347224f198f661e843504f178c2e4aba78ac60d04f2191a419c8330c8d3c2e1218e1c9bdb084c3048dec9e130e5477fc1591d3b4d9421046ab9ba2090ca748e1c81ff03fc35594d09cd318a43138cf69bfb00640944243848618ac6e84dd580561834164827923cd37463d987a10d352b4630f931a8487090c7798ad111f23912121c7a10f6619a434d40478c52011c1398242835318340d445b58366171c2e485390b69373e32e82ae9273081c3e3931d0849077e2e385c90a6a24e40ef455b89b60314a2645598ab6156496f4cf78b96173473593331d712d2e01f9336968f155ca844ad19dca12747624acd8d662b2e082832e938f00cc943470f8b92173496641dfa9e6171c0ef81e70b924a3438749398ef216c2497c04b0c5e1122496c6a710c64afa493d3250e2d248e09d82010f7e4d0c9a547f38bea1fca393c52f0e4d24762f88e6891f3185c9a648f388f253ba367c5310d9d16d63bc85b4911f1e342eb44418882) (ReplayFast.packedGroup 6 0xe543d3879f0f8a3a745b485ad2a861e0c40983d7110a1082abacac1110a204c3e083950d120c243cf86170d3a13b461d806b1d3a550c5b452d78d1210c4aaf954d0d121e7c3d69575190e55e463d806b12264b5ca359560a5af1e7c3d692d706fe1c9296bd2d72ae631faabcc4ed259a185434e55758d121a1c63e8c390f3e185c34e84ed18f655d4ab0881118fe55de36f8170902301ac1ce84d5018a07f408e86c902b6203c4088815115a232440093f50a521274075557580d60e743a486c72ae631fc42080bb081a2dc405783fd204555ce08e859502b620ce29488c9102110c63448833086255cc529830114d555ce4198431150147965088a0ea14f08040c386c50f22429a218c8330d0e1a248f2956b086255c4180955aaae3134c54944318d1255ac5088431072a0fb497a556d94f651ac53e443184021a1c34487a70f3e1eb45498a6d08622a7cab695512adf51ac54e556d91ca239c456881f27ea425c23e8a99134628a405983f9022e16440ce44318f3e1eb41fd87bf0ce2163c2eb88e711fa554c2188a9d0d821c7aab5ca9b2ad30c0453c4a1194220c0450a49138f3e1eb448951e58d0e1a243cf87ad14b2283c52e8a5114ca55648f28a6726da51ac534536d8f8e07fc2c7936d158147961ca81ff2aa24bd447283d707e20fbc4568a691446425c33b91e514c520ce34488332ad20c3c1818cb8aad320ccaa6556782320672aa6c6891ce520ce34386890f3e1eb44199567061e0c0c5818cd1199e331caa6946b19a5553626d80c503fa1e9c33d83fb0f7e5534338858f170642f42eb8ccd11ca239c0bc88ad11fa12dc3b0847d0d9615c42d28cc8aacf20cc34386890f4e1e7c3d6955d2abe13844cf95612ace0c24a358c86aacf1e7c3d6952ba8d6311a4cfc2050f7e55342c785d711d2239447888cb115a222c5608c3918fa2dc484b93f5190611f40bc85710ae616942788c7f25ae047429248338d0e1a244198ce106061384aae48338d0e1a243d3867b10660c3c1818b03199e331c0fe92e72aa21f0c85a8b8311ce11f423f88fd199a554c4d18cd29067395c12f86870d12181c3d3867b2aba557c10287c3073a554447488e511ce23c448d88ad11fa222cab4869d09de11944199561133e0c240618c7d096e425c23e8c8313462dc4057952a9347169c9c8499f840a1a1c344879f0cf630e461e842107de42d41eb8b6908fe479462148338f861b1ca6695670e261c644cf89a30cd61bbc3788832aad319a433b95612acf1f0c363858f0e261e443ab556598fa0c2461e556380d654daab0cc4906123222aafcaed06122bcaaaecc8506123112aadca7109a629e2aacca5d09a6299271ece3d0e25555605981172aa9555e1e082aaaa571644a954ce189c2135467055558ce2166c0ce89310ec13d6608b8f58aaa71f0c1fd86710d8e163c3b052e7873a1f0c97355518f861762aa7c0af16e54f769ee80eaa6874d0c2e94b198b1a07f41ce87c32a56038458c552b822e0e743e1952b262955360fe8117015e3d6272bc68917a32f4472b954d06160bfc536554d94b20c145284e5797a228d451b8301147d2f465e8830d06220c1c61c4bd19cae0c3c1818bd0aa97185c8c7554982920df2aa3c0af1e19551652f811d0d961654294554382b604744208c3eaa83127c7d348c5822e0ff483f859311d2239c409881f02ae072c462546b8db21c7a7acc3fd28d53456269947c8fd33454218440b8fd23d64235840a9f6f04fc2a14fb1881603847d88fc906823eda958d54125622daaaa0c11702323152a9fc069021d4b9e1fc904ea1af0184149504f84021764473881f022e4c5474681cb01c206527f1c24705213d6e86b82b71fc53d5610081fd14951fa67aa904f0fd244d2790cf5b224a414c1a190f080e30124a6e8f2100e1102e20592e6aa7b1b1c3de8811102e23f448f8feb8eb21e443894fd3aa7a3f4c1598feaaa7b0b2415b90c8a1ef045c0ac47e986860d5c87b40a78fd2029aa9dc7bf0b164d2aa9cc1d70add4f4e9e984b8859b0b1c1668fdaaa6f04ec82b831386260572a9ac59307ee4beaa99c81f033954c61d68290aa5f050c28a552d887a3eca82bc13b20ad54ae0e58196aa5307841be552782720d929b5c1fb07ce4daaa92c7c726da2232a90c7c310ed547e9b28ef2a0af10fc379854490ef080443b4d818afe3602827cf5520ad3d667ac904eaa3b167c2b855198526091ca87c3ad053154260e884b8a9f7045c0ce54e38b2a1d829edd3db02b14aa63e393cc9d3b07fc08b83ef1d3a056a7d6d2a902b93e66149824707593c467d68f99093e3c42a70c3ef25f55346317844ca99f0d741d6504382ba4aa4389502da87e52427f7c14906f53c0e7818fef08d63fd2789d0431e2611ac81654c98f4e1e7c2008782a92708142ec948da50a03aa053c62f014d521e45a84b89efb06d47004f2d83f20fdc49249138dba1c7a205c21f12263cb419f8f7c8387102c2b8419d833a070c0cf41c5805a479a0afc5032961056e0af81c502b5520e0e58198a8d7164c83f9141033d4ffe22f80cf05e90a0e586800084d30a0c13490c0a77b1f14876532b873a28e288dd32b27fd43b60ff93bca08b0d0c822504fa236413c1a190eca743024c9d0544d812e02e2a1cc03500f544667eb82d1223150d6147822ea86311ac7eb541f8306))))) (q (q (q (ReplayFast.packedGroup 6 0x804aa888e910261f0c4ca8c35264e21dcac990a1014d1a3e1bf868906b739cc344955d0f8619ec3439565216a11f426d87a70d1e573c1ad8c3707ae4bd461c87152ac2268ca7d4c378d121a1cab284db08622c6479d830926120f6461b4f3b86b61a2421887a70f3e268499387152ac216bcace471588622684344932704021a1cab284db2aa223a448d87c30d8e51fcac38c8086b71a24343956509b610c433d835b0e2a0f5c58c47158d121a1c3e182010f4e19ecaa888e911ca232c48d88ad06b631e438a8309018631fc63e811d0d92565c85a84b9190211f421e9485134613c463985248e2b30dc1ec8c3886b70804aa888e5115a23a448d886b0f864bd461c8c7f18fa030c08e86c92b2e0d6c25c8e8d0e2a06a479d94dc96331e9c0bb946d07a2086c19293268d1f1a1c3e182010862045c58c904f07de268463e93272b0e136c3478c80ab9f2dc41848b6896331f0c82783ef18fe31f426d8b1881b30f8c06c55cd80c20552544c7c315111416282854ea09f551482755cb81c22312844c12b211108563de8214ab6f097414b421583f656da07fc21501fd57260f083d4ab8f1e9c3cf85af2b8b1b5c3be556d823238f2489c9132ada317aae1c5932b71570610c821d06ed56fe3308f24ab7b4c9438a55b787fa56daaddd265257556e60fa934b11d2239c409881f2907520c0ac55b78b261b1caa6d54d26951a3e09d93148d171a3c345556383fa558aa43d48711114d063de86c50e25055e9a08156ab6b0e5477f55b387e256c61fe8b70ab5f14247c74fc9823e02bc7e455ad827e4c4277fc1ff1dfd564e48d95930d8251faad5c9970c0956a608e86c91c79569e12383a71fdd3bfe08b83ef1dfd56964d08604ab4714140a3c54f0a96051c22f4e9598f60e246314c6b9d2a31aa9c1c1d927052a2643b8a89021d56864b08604ab3f0e2c95655938df204fc3d387ad11a621c4ac9559d8dae1e02acdc355225956661a190f2ab2f04ec2ab947f0a3e4c52acac6b10e3d564636a871ea17f564485f4af9a5622bbc57c811f1589564613c9590ab27150ca1484f1062e1afaac8c26122c11c6635886e68e2b1c643c58714ab1f1de4372558d9292181238bc6f30e2d562e282854aab131814ac3c50525753efe7df82811ecd561666283031521560e5338309188d560661d830914b55576aae8a64aaff002c12e4ccd88fe3332abed56b0606333aabdc0e1207955be3df956eaaf30c24529557581aa07c2aaac6c70f865552aa2c5cf2a8955ce662830f14dd55be2c785d0aadb1b246525555aa9a174226bca5d09ae296aaa6c8e911ce246c47e87132a971e44980554589c25562aa1c39502d554be2788572aa571544a97854aaa3f026415654fb990a31f464182012aa250dc84b53af87da4eba0b7c16f27db4fb484b5413823a2d729b8d3712825538e100813926852f4e064813f17a551ae49881988d971b2c0b553f787ea0e8c49253ef8c2a1c7a7f5c91b11fa3faa3acc6c70eb14bd61d192f4a7a702cca7d4feb8d8e3faa5e9c43f0df24f4a419c595023a1b2c419815885ff2f4c18582ff19892f4e5e9830117e14e2e9f7937185660b2c8c752b5aa3e2b028f2c3f125f53d3613c82611e9944663df93cca1831c449274f43a56a0e8c1cb8aee92271b1c3628c548fd309dc89442578f7a163c100942f0f22095a3acc7bd0b5b163c10087e889a30a141358277218110c6344879f0f5a16b43ac84d10862244c180956c92271e7c3d6956f153d10c626887590d1216b48f28431060229ec4898a6b14e62b04365811d0b2a2214464c8cb0a5110c626885ad08622a74abc89131522185c46444d18eb216b4218868909a23d0c1808a7d0cee1a74abb84ed119229ba7a1c4d10b5a10c454f86770d3a55dc2768a911193187c2188e570d3a13b43ac86890be63d0c16588c928f24fdc95048c98d3a1a242f985f100c20a4c9bb93ef1e4a42c4235911889a31d6434485ad23ca10c4343879f0f7a23249b881ff06020e8c1fa8a7114de108433884d1110623f488d8a73108202ec51280b320621a5481d5371886216b43ac88c9152219c430b861f1e87395c3ac86890be64dc47a187ed055a3d868f98c769e874a847a18f2505663d829b8c0610d3a1a242f985f105264ddc9b882b30592552c7928f12a2371ef436294e2919313b430b869c8eb316b43cf87ad0eb229a4464946b14cd232621885ad0eb229a433b957714a616b42188e570eb229a433b869d09da1a248f28a5907461f1438681ff0be2297c08e86c91c92298430f947905320a4c1d693771f651d662d6868923ca29642188a530f821a24528868714ba0e5456083f1110a222444188cb123622d447e875914ce244caa247598d8e232426793f50e261e44980849b0eb1232634e86690ec215d42cd84ab144516b621886890b5a0c3c1818b03119232e263bcc7722354b5e2ca84ae91931a240588687198e135406281fd0f4e1e7c33d88c919a619dc34e84ed198a01ac07587fb115a12dc23e847f199a167c4d1857127161e0a464c68901621a1c66384d5018a07f43cf92d719a255e44898cc5199201ac08e86cb0b2a03ac29488c90ff94b5e1fd839d0f7a1b1caaa8b83263233140359573108233222d6c4310d12557c96b954d061207f4344879f0f5a55d4ab086770d3a13b461d806b2a56) (ReplayFast.packedGroup 6 0x1a1c1878cc709b6334c2c78671016212ba0b8c689010210c453d850d0baa0c3c0b8957d19721f0c33d8687061e331c85a847d09b61e9c9738b83134633320b8ccb9136a4c9c0b88175170505c6058818507f2045c05d8171025633247dd86c91f92165c3bc8fc482e31e7c0b845d58a1a02043448a7b0d0e10c45388a6d0baa55ac5358a6d07464eba2eac3a303fe1f144a6932714d60fb42108889104a17540ba8a248bab045c05993d3032a15d42c2859702c229dc74f8a728a1b02043448a7b08620c0c180850d15362a044a993270baa05d451445d58f3e17540b8c6d70b5205c22eac117030a04ac0c280bb01663f0a286c43101020c041818953264e2a043438a930f5a1ed43d988490f4e4f7c514850d152a249c2d795c7091a2a6434a94a48a1b08043e186c9023a310454b850d153215dc2ea88c911d14f7e1ce87c307f2045caaf4a7ba7be29ec1878cd0a7bf0c0c1808a9ca6ef04cc1be49318e5e161c0b38930a687134c9cf52b58d8e1f0caa64fb98cc20aaa72bc0bb2075310609d86f3073a56a261ac3fb15012f8608c8be097a702e463b499fa91652220cbc591032d249e2d295ae911b0e4410087c30d1e0fb4442888c8d1f04e437a93de85db5544379892681031a3c040879f0f5a5644176468f933e10c434480811cae1a14343879f0cf61eb461b891305da5574749811d26863c7ca7d8c4117a604ec39086d30d1e30d41ca92b4986b30e463e8a5909b201ac9bb4bd398820dfc1d38bd318ca07fc61a81590df2203c46793112aca3ee2a7dc79f0f5a56540a353438d0613b496694fb0d39267e34480810d0e1e9c3cf87ad186e244c10082ed26861c8474986d30d1e1efc2c5934b11e2222c5608c7d14b2136c4cf53439cae020434483a7268604e461a8c60a6871a24749811d06fe080434395450b124d0a176c6850d0610c417695a4934b269430254fb8da619e2a70d09728a722d44445377887e4eec458889b08dd4bae3189376a3cb138c26b4c41990229841848c40a20b4fac14c5087820a04ba5e9cc7d14b213645e94fb994ba56b45304fb183f20fbc2104bd3987231f46408bd318c13c7eac08c7a9ce71dd433c4c35986a0c2452a4e3d840a136c2ec4e338b164792408c39729c102060408689186d029e08b816a81031a2458c80a70f3e02044208811073a0e8c62748118d12029c0408687041205d474989130d1e20441e88a58902355941e88c391022179463d4c6789da1a721e8c1ff0f8a53342ca83f106b6220c3c888fd2601020605380811e860f4238ac11707de1c521e8c6892ac210c43cf83d10b5238cc63382ec9c6716a43cf89a1264e319e36b817182e21a542ee43d18d1210c43478c6707a2045c1fb87bd0b361c52633c7bd03ea1a1434386830f5a26846279327022e1b1c7248c812b4613b4739471583ea520c21042ed8d0a1a0c34484312b1a0bb4184899485db10c499340818d120204ab040d998fa11fc641408185da0eb40fa92b102563d0c05386850d061a24218891301021f1406c83d10d920fbc97594fb1c7a42142ba85810d62100ca588c6687a355e461940d98dce56ac36494fa81031a244898bd1256204ac7a18e331c6a07d434384310f4e30e44d08c7d189e318452c80c9264e1b2409c8fb129f6056406c90870d66203c63780e709b203943f78f1f18f63ee40b0807701020f52176c1f5256204ac7a183d1014e1a2421887b50f4e1ecc3d68bd105da44143e28715210a1084201888510260564099837906f60c945e451058f5a029c1e88f43025610c43448bd105da570448992b10d0e1e7c61c8c7d189e296499386c91f6253ecad986b32b1e0de40ec85e285db07d495886890862244c17687c50e2a10844428889102620940ac81cb0b2e0662176c1f50d0e1a0c34484310f3e30e44d08c7d189e296406493272b66100c176929f1f6313b44088c7a85db0c943d38689220a30e433d87ad03ae07641ea837d05363c9415680a1046a0a3414482ed1f62217c35888250ae6514c64155b38f4e1a24341843113424c9c882908e87a31a14341868908621e9c1e85561ab9e288a489cc7f187e0c2452f468faac229a21e8cf43081a04ac95886e51226424c84591fd075a0f44ad595b30d1d4bae0ff83ef1dfe10840e58889104a4baaae4c11903fe0fdc2cc8925290722144448813104a520a498c19912624c0271ec1390dea38f2ae1c1d90a9d56762d18e9eab2706640ca84a3093a4fd2286c50d20c9560e26990968e2b1c545b7cb6f16d60f74626471587ae1a0c3d383d10f6a1e9c3d987ad264e2f2410d821d0e292dbe1f783d916dd557e2c895b8a20b0f5c1f18c6f07a30c941e7910507a1544e1eb946ca9f704ac958908aa09f05fc1564f3b8f7e045cae14e738cf21a72544c4d318a51c56ae4837c8d1f26c430240a78d1210c45e8955d163230dc34780a714b21a1c38a8a552ab22a221adc3a315821b1ca8940a78d122c6461b868f2aba08045e8825f086219ec3439565018a136caa888e5115a12e41ad8c6b014e2a241848c6086b73d0c344835b186f557c5074b19ab06321a347c6892aba10c43478a590e2a0eb243bd53514d106263e182010b7e5544984931511ca06243f747158d0e294c58c8a230e2a21da58cc68707de21deaa292f48e2b0f5c1ec8b1914ad1a3e34783ac814f)) (q (ReplayFast.packedGroup 6 0x411682290c6a1c71b4c4824e9d8dfe1542138c3951d39099e13390e304fa09c485b54c78c6a1ee26aeccfd1ab93ec611d82fb0d263ec28a9d4c7003e4cc402982fa84eb098413a9152abbb004400b807cabb7080c2114d5d9ade0f646ae55278d024fd4a9382eaabb34dec07751a7a34e314463d83f1192d469e8d38d0907ea34928d3c3ed07f635ba02cc5fb00b1099e8d3826721b5575e01f8436abab1e9c3cd869aab7756ec96355af8f361e9438f537f840e4dfaad3c7a70f361a7aac5c85127ea549e45a885e846308c4776551d8fa24a7aa45c7cf0d413ad60248609050a189c2358eb4a8b3063c0c9906a8c57184c3154ee98c1e3ba2859c10921654eee0fe948a8a0b1c0c28253a58e7254728c5c7012b4d45161c89526a27b1c0cac54e7b8d024eea330c6611cf508ae013822a9d83184476049278e7a249a4d1c73913453fbe3858fee9e8318e47a05123880251622acc5c10ab1438e8a2826321c513062608f8284cf099c89e41578402055a813c2c3204d40d606480b310a53f369d2918b206a0af489142c3858656ba16cc65f09190b0e16c82c305aa3f32ad7d5af1faa0afc7f655af85ae56baae9c0551f05574687091d304ce450aae5c61729dd571e02995aaab4707842b7518fa36a4374133913e9aab35548c7518ba74a462a797cf2f2b4557162958ad0a74b571415f93a4ab8b3f6416290ceab8331ec49b8c92ab732fc449b8c06ab672f0c56983a3179d56be16282d9219535566aa90d1058a3f6aad6cbc3126e2f328c7d18f20760af4895502f894a125c817432183fe0c827a6d023221a0af48c04f2f89a23d3479755ab8c660962ad4d16b057e47527bacf7504fa3ccaad2c6a70da1568e7b89595a28609948705591a37a3dc423591d284e73dc48e9827322854f260fd93c8ab1f3dc4870827f23a5355615f8d54a86f1844304912885e30bc45385267a2e250da638cc71172e31ec1f38d50a2e3499c8b882bb21c950de8b391b7057e4372888d43727e931c688883f307ba31c2888cb7307b62e52813d02723060af48884d4f853a214258dc7ad0c62051c7d84969840e07fc4b447f38fe6353c1d18b1aa6734ce457a558da0161c44807558187e610729bfd37f120155e68d291d30e22475a9c0c207261f1f1c9c0504fa652413c987546ba45e1c4491545418de615023aed46b0eb9353e3f98d4e9f9305f47e455778a1216ea7a7c6151e9d04f63e1813caa5f0584a9752898b1e175a1dec7c325121c3a1b2c36503960ef2ab9c5a30ef950be362858b285d0196032903caad716849b15301a6a24c02ab2c4db1ac5557e1f7908ea9a7534c9e7555180f60a4aa3fca9f07fa2a027acc4ed08f5046e1ce86f30276046a122c2011eb1012e02582449eb3572c7ac4fad82763eb4a3f53858b324e12aa6c4f12575552e2d093908faf2cac3eb8a1caa8b203448355099a260c2465f493187fa24c20cfc117033d53ee27685dca9a33ecc687549b85320db414954938b5255dc8fad1f5264d5236aa593cea1530d44854548b83fe07d451450c1a41a43049295489840a5542292c5890a491d5e47e8756a7ef52342eb53dfa6ae03aa176c7c305d93b3676683c29f773eec59153d38b3e1df29d7d3af27a62a741ce8a14a7a70e541cb8a1ea75f05ac54083a314252c261ce8b08a6d7012ca6852e7805e01ea7cdc7bf1f354b5e96b83f107ee289a96bca3307de2a2a924c1d70bc52c263e1806b09c6426c0e894928faf0c2458440738fae01ca919c011003602da7ddc39d1a113e767ce8fbb241947d63d3879f2b893626ab78d88a3d70f8c6a8519186f20a341be4865851a21928afc7c50841446e8fa83392249429e88591eb06824892851c117211d118e31884629f9315cc2b8850b0b751f7e01387de9f27016c7524215873a0852233cfc9214611b42338f92a1473e9423492389f933e74919846b249d347e6928d210af6347a7e2c3ad04813eee0a990a29f6318c422d4effa46e49642358fa29caf18a48af4d5982763bfa666c3a3072e2c420cfc3ef1f6234140cf4ccb8f82371a663c6df1c01310632f8490986b1acc97c4b83812602440f84a7d89c2134c5214a77a07a0adc8c8405980b2117a53ac6f3087e54242a24a718cc20ab2536c6830cf129ae1ce8bdc944b086c10e89f3283e2772464c3a31191284608c85990f7e56e2464c59125f521f62c792fa82e31a2404081710a1917562c9949b0baa21f4168882526d514365088303061e2c0a0b8c68902e214322eac3ff29363564a61450d810210c453d850d06060c044648a9b12a64c9c54f86870d061e9c33c867118ce175451484351526249c2d58a99091a4922464c43101020c0c1808953264e1a0c34387a704022a7c54986792ae219c4aa888e511ce22b447e9097153217545148927186a446c54a45d58ce206140598e568a1b020434186850d0e29ec21887a70f5a1434536894d14fa4c9c1fa85d514f229b40ff8a7d27ee220c47e888511a60fd4538867918ce19c4ab9911b20ae29ccad18a748bab0e8ca9a90a725f62894539857b124e29da286c0810d061a143438a7b08621eb418789b5264e14346678cc7018a334c0fe867909aa19c40588c67198a01ac07587ff0ffa234c453905725ae332cad18cc88a1b020453d80810d0e0c3c6638cd30f7a38f447388a70102) (q (ReplayFast.packedGroup 6 0x6040be448b8b7e14142e2926d1b1911a62a985c50b7e141424584691b19122e282824d0aa6008426785c50b7e17046d785c31b5627f42458da71f6635245d686c10f2e07240e9878f167e370454b956d1b65122e217848a9b8316fc2e285c31b5617046d786ff28f6379a54bc3891ae911162ff86e8849b154c28285c50b8216fc6d784450b4a10ec0068021157253cc4fe84cf152e1cf455f8433049a0cc255fd6251de12a5e2e285bf0b8636ac22a8de6888b154c2e285bf0a0a27f42e18dab0b8236bc22292af007610ec7ca848b08aa1cf2222c021251a17142df85050b8236bc2a989fd0b8636ac7c2945b152e4c8439e8f9508892a5e709817913fa2a5c2fc8abe97674c9ca454abf837e1ddc33c4a978e7a20e42b84643a7e61d6a282ca970f962a5c2a985050f9e1b8c01045538c360082282ca970fa616fc28285c1099e2a5c3ce879f00421ac42e18dbf0aa6113c6ce84df157d141601086b1152e1e6c32194b10ade3e3c0eb81e11ba6133c2ef80210dae170c2df85051b822ecc699859b07fa101c7564643804214d454b80210eda1f3c37245538aa6132a244c73d0c0a12242b844e58c861392709c6af0d623e3a6ffc0211c9a1294a798dfe888b11147128efa9c1f0ff42cc419f872a067a6fec3f70b31379ea6b847a9ba7008477184a31c362af630d92688b3316649ca93849573186c21a48398c2a20e255ac79f0f3a4b3a54bc4cf254528be34384c4921f00fc21d417d82fa007a45fcdd31dc522ee0068dfc8917140c89e947b0a9a1e9438381e125061814245857288d353bc75b84691bdd22e6a5b854e9127547437f95c289eb13d421047db8f9a57a2010c0211dd5154e0f485528e831f342cf924927491cf639e87410c091d76343929c8e97184c28d875306a65692272c06f074a139234fc09f092513963cb81c903a61e3c955446d8f961a7a222c4a1094a10ec01d8e1e8043008422284a11dc511162228021274e3bdc24b8ed71d864d34721851f09f222f44878ee9094a3aa470d81b500764da2222c021274e12842528ee31c3614ac93440b7888a379a010c46d1de2008405b8d371c3502de77b93a7016e4d342958519145e386c7218ed7255e13e423a88c71bde20fcb1194e91cbd02de28c93a71dee133c05b803529de11d47718e1b1d6e111444a8893252a228c27c8ed709ca519ca2f8e772c5e3b0c75180970a16140c45d44e5892a38e476144538fa2177205bd3a71dee170c2df84cf1dc6386c6f7803b255e11ec27284951d863a8c04b84330a16140c229801f13fe51c405b44e58a32170c29e8ed709f2231c41f94e91cbe1d2c1158e9906a604143ed8ea8804311b454b80210eba2b4428c8ef70a563b5c27c88bf117213947434a97a74e3bdc01a94ef087611d428c84a31dc614ac517ceb71c1e3b5a010d3a700424d343aec4a31dc5008677b84a3004214646f78ee31cbe390c29596231c263b5a010c46d1de2008425193a708764e7400684990eba28bc0718dee945f170c517844f15691d7624c800d1bde038c3ae8a2f88663b0a3aecee30b8616fc227875d1575286e5d980b319511d762e085c3152e2ae42e185a10b3e28bc55e8793039e07243c785c307ee286c08c875c9ba7148472148398cb61812010d3a71dee133c23d8439086a202400680210a32374c72384a31071391e00484f9118e397c6eec83f2c4520e605188389ba7170c6e98e291c6e09fc071807090733ac475d8499088a20e444c883f1bba391c71f96211c753776b118ddc9d77380c72d8e630932588472c4eb19d76384475984992c423ac2709ce1309f1383e2228e0f09f138962518e2489cb17142df80e509c958be2e285c1011e1954243446da74e119423694ef1bdd58b634387cf0d3158ae3e795e6ac531f44af353a78c2e4e9ab13c4451d6d58962528e1a907317142df8dd501ca20e2b11c35704550c763548341063913e62e085c30d4e13e2b10c65b1f7922ee2e185bf099e02dc25589ff1175587e30f8438ac3b024404b929c888b17142e1844489f717042e180fb09f5586e3e985dcac33012422348bba0f2007a41cc4e5117620e20b4c00301160a940b487d4a51f010494755278192549aa92c2072a49585e20c87010f715856344948a85630284158560980be5822b09c7d30d0e178c0ed84ca9ff310c43504f5b9eb60b241598ff8aa23003ca8856118022006c05c526ba4d60972b07c6170c7d553eaa78a530166289aaa7c0af01622daa80ac0b12a9d3f767ee83412029583651c806b15ad582e58880691505582631c845ea5cb4b9411655d180de01b450950bfa17e5742b03cc9718a21b1c64a56058d124a94afdd5fb05ed2b265ac806915911b2e36286caa38b47648e2849f2011580e35c86b50f71580694c92d2abff185c21c55fd8a564e72afdc0cb055d57e635786ad0f7157de39d83d4abeb0fd421155f3824a049c998535981924d62af8c681046e24a2486c8851112234c47694b31c7a4b4c94c890cabdf1bf437d8604abdb10940e88885102651129b2c39f26c957ae3e793350df61b4c390537b84064deaaf4c5a90bb9579e37f871ea59f113c96781e909955796101806906224dee9bd80f0abc713ac3439408aa8b5514091536580d20c44a409365120151160fe9444abc31b6c48255df8f921df2863c3a31201) (ReplayFast.packedGroup 6 0x503c33c427584f209d2495c79d0f5a1a8248acdcf0556026417d431382760c4ca5944638d0e118a41dc6ff0e4920e63d28904900f01ec0198290800b10dc00284348e970934af346d187ae1b4416391168da324ac87282d320191b36040869a8c5718ac3668a3500de283a366c06d00d62b4a315cbc514b601a457a45bd8e16552227bd19d067e41d2222c04908564a6c3ea84f729b90ede41c93328637201ca6e42a9a02a296a150c0230b7908fe29b95d6844b545c25d843900160034112845e847b0d041a9835720ed089e113833f06a247c2113d0930672420a108c24705f506f62f98444825f0e24a0040f38f461ed434d80f3251e3972079c0f31d4e105ca6a80f31d4e105c0978ee10ef61012097cef5025e184ca768e7503da084420b87a303ba10642ba85e1037a370462d8c4d1332312c2bc82a1047e08dc62c8227287620d49f28e96837b07743d185750bc253b473a87ab03ca106c6198cbf057a15e470c8cbd007651342b8412f882e10646d940f383ba07941eb80f31c8204bc11e81bd031a064470c94f31dc108f60dd94f3036d06f60de8417170e2e241ed9500837b04bc0798e4106761b3474b412f81e639041eb84170832106c77a8355251e39740168613037a04bc7368835107620fc47d82a91dde1d447748d0713aa33e46618ed529e23a5c07c86a9076e08f2154c0f31c823bd41aa83d7251e39740168613037a04bc736883d1016105c69b82a90ea63b842958ed5257e0fdc1f58cfa8553379473a81ed083653f466141bda51e39740798e411dea0d541eb87ab0f461d243c0877f0c2e06f493486d10a563b520dec7ab07ae1e8c3bf87810e924a3c72e80f31c823bd41aa841703ba079470c81b7031a2e1c3158ed529e214ac74b94f5076e39d2097c0f31c820f5c20b81dd03ca537c70c40f381e6397430f934d082e1064a198e97251a3bd419e83d70f561e8c0ee81e51dc21e043a98d071a2e0edc1ee8e7517260aa40de40f3a51a105c20c94331d2e0ce41eb87ab0f46077477a874b1daa14c407985e11dc21e043a98d310b1234f2079c74b1daa14c40838ef50c26105c20c94331d2e1aa419c83d70f561e8c20d88f9025e3bbc3bf8e190ea2341c01580f31b6a275467c8cc3063620d441f823d847a39d23a5cef5082e1064a198e9706720f5c0f687ab0f46106c3a58ee111f23bbc3bf875105aa317a3a5c61307ae15d43a9874b0f02345c67c8cc3122a341c11b883f07b6089a368c6a70a3e184c01686d129b239b26e0d4ed1cea0acc742404785c2011a6dad0990672000c41a92e2845300dc04b82289b670d5c1a08e4128663a5a6d8c5cb27f135ce5968d73143d36963e9933e9ae70c3c57e4d718166502a6a4c689175b1f2c34d4bab8fa64e5a5d4c61905312cfe0a4870b258e0df412383b28feb14d40e3c61b087503ce30987f481db03b40e380f29677104c09c881a957f1f040b3858728152abe1d9837a952f0c0c06180ee943b0d0c87342dd816619c416e49198be217ec374436587ca0d92486c65b0925234630085f70cf122e67f082bb1fed21e643c902f247a127c8184879a4a240ec24c924490db17c42304839a57649f23cbc41b0fa61a243dc4359872e0fc436383588f271f3c1d387248edb4c9c34d46918c52191a324c1ff04062872321c88911da528c442891b11a6204c1d187c3296604ec38b870f26ca520430580491219177ea2c8fb503223ffa2edc0412c3d16f60708eb48b33184c79b95a48ac31ecc3d095ff0d35154e3e08397124a22147f5888289ff03ec28f86a709fd150e306827f03524f9c3244365870a0c6437a873106ca24649e7436590da21e41b245058dfe152a245c78b0f1213cc2a1856108d3236c468424d8dba1b5430241cf88361a443dc4021849a00842678599039e154c30d85df0bba075c3e8846908af1ac429786e0839f133c12685991f56154c01085050f2617140e781c90f1e170c2ce84571ae2122c5d444578042186c12685990b3a10ec0068505099e16f494f84570f3a1e6c2ff86b1092222e22dec0210c3609342cc859d087600440068ab929e614142de81d703b207742ed9321157e1cf421985730d6238c430286ff0cae1ee22ccc0210b3253cc3218775157d190e01085990a6a1e3c0e481cf0b8217143c98505049a2ae46b986c11b6217941048bab155e15d41fb80af0c851666267961b0499122e6d68da50d82122a2a9c7cd0b3e1772245cdfd167511a62b7879b0bb9115e94f85df2a3a1db42ce86e0849b154c28285c50b8216fc6d789fd0b8636ac234848b08aa1cf41268bad0042115c37f85990a061b54a258d2703c22cfc08b85730ade20e429c8dfe8b33170c2df85c50a0a36ac22b86ff049a2eb401086c10f26073c0e4878f1b4e16648718db51a4e383c59f45998b8a16fc2828da70916170c6d584570dfe11a422a824d175a154c4fe80210d821e4c2de81cf03921e3c3028b3f023204ac6e48599109236d22ccc59907fe327a22bc5c30b7e17142828dab0aa6008422b879703c21b9c35886ad0a9d1e5e2a985050b8a17042df8daf13fa170c6d584690916115439e8a970ae61e5c00684570042506c2484a978042115c2a987188f2f154c21d84578aa614142e285c10b7e36bc4fe85c31b5611a424584550e7a115c01085030a6a10bc0c0c56f02fb)))) (q (q (ReplayFast.packedGroup 6 0x50040bb8a0302c2276c4c085c103f2274c1c0826311121072504c9f9043a086410d913922ee45e41af89db07ca28241d1896c8b0f543420e43878b0e510a1b0c7290e5e1cc45124263929a105410e821904360e048f1914f22f20d8417181d484c3087410d89a11362098497283f7079a05dc4b9426184c226844d8914d04c6180c2fb89970dc644fc1c3426386fe085c10c83a71336265c4b0813907e22b040ff82632176221419f88132b9a0a4a8a6c24104c142ee4a682170432086c85d90dc870f253410c821b070d44fe131894d043a085c10c821b24de0d0485dd0cb05c242ea68dc7d310810f9610e8219074e0dda1c3d1b922ba0b848c24263929a087410c821b22ee465c170914c84c30e1c13189f913ba09841f289be84c3262c10b82191a36098485d827922b509864a6821704360b8413090ca9a37085c8c7898a84c725344c18305070e180c10b85f70c0208642fe89b1133a4b943e0913f1cfa4374131841f1112220468d81ff2b41463e10c918e92d325a44fa820112c94b969dc89a09a37253420a821d0432086c89f9167232e08dc17282e30772266ca6581d50fc71bb49bb4387870e264ca0089db043a086c1e681771302253411b89f9060a086489f83ef13a50e1e10e821b079a05dc1c387e312f60fc44bb47e3870e0fdc4d04387929a1f8c1c3823713051f8ea00899a870f086410b90bb043a453410d9139079a05dc1e7872926ca0ed44a690591342260c4d58973070e161c0fc8abf0fc60a8c01583410c264b9468d5401843a086410d83cf079a1e94a9453f9802e004403c53f3816a3fb29f2c3ed13750f8e9f283e3133a0fe44bc43e387c20f8c4b953e5932e26ec1f389769fd7085c00d821b00223faa9efc16d130526ce13a82a313654f76062937aa79f254c4a883dd12853f4610e821b1fa14ee61ef899ca76b4ed44b983dd13394ed61ed83f312f148c64d089f907d227724dbc955015e25f24dad4ad076526ce4ac936512a126561cf95e4929b2534499c219043649fa234c469126520a62e0816703ee20a24a6c9b3136a48c49dc894d0406265498789b6932b26544a680b12772584491893b5200a004427695fea76b2654b0893b4a77326544da830f129948c6b0893cf246226dc270894ca46348c4468877b0f964ee29e7c995276b085c10d8d54832b0cfc0ca5231936626548f7d6111fdb085c10d91ef1fda3f5415b90ca9fdb0acc1648feca3df085c10d9464936726544da83ed1365056e08b806902b5443e918910f068247ba9d3c219227d4e560fe806902a94e264688d54a6cb060c9b242fd8d1a0bf23b0c7c526f51d7e3b087890ebd4c4621f88ad119e12e43ca9310a4a34944a51432386460f52956c7c3255920e636d8838a70b1994792537f83fa4e2407450718d2a1a5cafc407d806a01f23f1c7c10fc6107a2efc5df20e14dc68109223031e42329b4c1fb03f207dc54d5365843a086c3a283d4a6af07e40fb8952a6a307ec2c884e1015e4fda9a7c1531ee14d2e5cc841ca65f030c18180f0a62b1f3c38f52e38f8e4dfa279c6f909e54b3e3e78720a57f031426d934f1c794aae056829d1fd14a8e73d935f11bd49b63d38780a4a34a1446f52498f7e4d2a922c6f507161c4a907c7a50f0135c60b3858507e635c28f8c27526a24cba8cec2070f860e8cacb5165818a05b2279c4f31f6d08f6269823ca27b080498a511788fe48f2881c1710d3543ce1ce8813123605641aa87129fa73f4c87950f987320e940b550f3a2ca436c15e8ffca1cb08d49ac50998ff603aa841c3a31e5924b6012860b12591d5e3ab88e6a0fb1f049bd491188fe24420ccc1f902ce06623adc72f0f821d6a414c0af105141de18780ad2815412681790e0a0834dc4ad490e0a0774dc4933502fa05e3fcc164916aa05f0acc15e900683cf079c3dc43778e020dda80ac177079918460ce81f727bd08b610786110ca2525c1164ff789c208149ee479386a60d4485742698e021e4a025c62f0095099e1348266847b15e40b74227847a089a7f5c0b51aa93f863d682f69fbb4d5c3fc48a99fba4102452d3b520fd223e45288a9115a23ac44784b69f931c040544f3783c207640dd4f158fa653ea77dd4a1278621423c3c0d30f0d3bd61a990f29ddf17c42fd876c9dd313b47d54ee1a796575c0dc4ed5859a443272ece5d14953aee5b8831114453ad619d8b6a9d63483c892834524493ab67568353044d3ab6756905b067a4122756c33b06aa43e2138c7c104e13a9e3b887670f713a8e30a8e309d331f4c9b14e97872e4c224eac769123909d61ef94c284d309d413489d48e8f159c3a34e858b1e162460e4e778d0e574a1c1c39507062f9a73ac6570cb21ee2736c1390722520272ec30f17f526164c5894506122612726cb832ae9391e35886e89c8342bc82a834120f938c66ab86050cba0be2712ca9d149a0c2c5334e21a21a0b248114e1fa45609e488643b789920eda70cc5f31c41044608892ba9c1f1f449cb4dff8d6214526fec6d30db21812653cca724b937963ce854e9bab3c549f38dd49ba708cc3914dc988624a1a54acdc9060e0c1454a4dc999920c445394dc18f9e36d696686a09b673f242db49158cba24526bac4d51ae933e622a958899c33ea405c4cbf89aa304265ecce12ab5275613a90b904da440a4ccc69d02e2) (ReplayFast.packedGroup 6 0x253420a894912e626ac061835e832b26340ca435f86be20a24c2c1950036004405a8985131b13b44c4c017042e08640089550930b253410b821b13a2260e4688948832b253416f8195138626141828952832b25346da80c327f209841eb821d042e006c10d8011016a3e044b7898d130607dc05680ef0ff61ff442c881f10a20a744c495f702c2261c7e781951ff53e0610b82191e5d36d69fc821704323cbc4a2458784ea161a4e1c94d05be0c1c4c245878b0e253c6da89c3129e25dc00b801100f6258c03592332a8d36d64bb89d30fa613b47c08db502d626fc3de826107ae2534057909e9b6b13b43e98db49f03274c4a686030bee1ba42ee859d137e02bc4e4830913d1161e3e986030bee161c3748f8109da14d42ee50e39e420a4a7c0c0110bee10e2790c017002201ea2c3c21d042e17dc00885871e4213b421c49b1a7da244213ac2170436584413a8175271109d64a489a7134209d40ba89b084eb2534184826107ae1f0484f95db1112220c45a88fd212e4fd44d5849f093a4d9413a899c80bb01747c050cf815e481a865c0ad061e43a2333c173037102860508667055942ee062830f040602c40b6847f139f03bc3c689cf0ff5426636c90618da61db282ec23504624c4a1a1d113068643aa80ac0d1003d40460e8815c9fdb0fcc9b74fe78cee19d4af793149fb30814a174f3b861e2902769c54b1f661c0c1964ecf812e3ab601d80b89d433a842244e818f5a1e7c390464d818a04ec03593112131192e2ce85e103b2512a083c03f020e14c409645e78c9a179c32546318c62531a234c46909e539c61cb94d32999274673882b313a139c686782b71fb1383609d92a8943b287486c4d59842e086485f44078262101a55fc6ff0151079e0f281e694131f048f843cd84060f32488c583122109d63e0827494070f5c75649e987ee2afa4f3c7392ae5278618395f08fc71f143f1432382f60c8a108c6890421192610386488f2f171c3cb49db89d6584a4ddc6fb21c508962398224935f008474049a580423b4a4c0c0211d9d25e616f894d2661062620781888d1f08149fb4385870a1a3a462c1fb118916b63df85ac8fc70e8c6ac419f83fe067a3eec46523c90d6e3e0835a87a30e741e84715872a1c523ccc3fd1e7517563df85d480e311ac03844d187464ef21f1c4e321dd0eee268959487130e4485042e587121f72132c7c52b3d098e1ce93e08443163c4fc40bf84c20874891826306320f5c4a68603042e17dc30082190bfa08844d0894904060e4c061841d11122204401885905ca0eec46f806100da099405f89a526b213a44d343bb899e4e6427089ac85cb098410e912313420f5c4a6899d042e086485b90d905ca08dc1dc83bb13361f8c3cc4221929a0874891826306320a7411089512c22085c0588fce863325344dd829d132d098e12f8017042e086410d8011218a44dc13280791ea109864a6821b07c625e4130829d22ce2534131826187c60c64130894d1302214c4d68949040a13844d08309261d260613083190c02006c24889a307c6253410c821b134e26ac23f917f22ae0b848d64979843a086c1309329133a47bc1f1c3e312f20f6c1ec899692f30f8c4d083e1137d214e27593988f3305d44d643e3843a086c130932913ba4f944ce42bb9fd20aec7e743cd8612109218cc319043a25dc10d8261265225e41f18587079a253414e8972879b087410b821b22ee0f348654587803a004409443198632087410d82612652006c0088949279e4fca1afc21d0432161c4cd85bd13cd0c6618c8799003600444c080b5135e214c1af899b0b0f04e44b0435f8632276c0b28981129a0c243cc81f70186105410e801b0432004405a899b015e40447f38e0d06be161a4edc01b002202d4429498186321e640fb821d04360984994894d0036086400885bd016a276c4f489810b8639c44f0829d135127a64d7885313cf26a409d896090a707dc4a680c3042e086c05682c310a526be130821d04364ca44d749db84c2087410d932902ca26be7f6899c9303253418480c3082a087410c87ef03aa220442f95db083a1e343e2837f05d20ddc4f3829d135d21763e693d68633087410d82612652277400d8011016a0c644d047998f320f741f389a08f33087410d826126524ed44ee436390be21740ea83630f310f8e10e821b04c24ca41f147e38b7e253420a821d04321f1c42b8889110207543f188f491a30c244d043cd867e418218cc3e71fd90b8e4a6826386020c0c4a94261929a0984171829d04c6086c468831923050b8e1718261129a085c10d89dd0602234493343198436085c1308263129a0a7486582cb0cd2499a171c2e3043a086c1e6817724650b8e1318fed04c1098e1318261043a086c1fa83ff246240544bd426384c2087410d89f904c60f6c1f989e9202a2602131c261129a27e4180821b04c6264c171823713b650049fe89e885c709844a689f906024e9a131c261129a180c10e82170bee086c4e9826313d20a748bb90cb06320d044ed918507ca1b8a131c261129a27e4180821b22ce098c1bf89f904c22534180821d04360f340bb898103f21074444936514061704a0089db02c227e44c081f913a6253420a801d043200444b681290272045c0ea82e320b9098e130894d13f20c0410e821b14120a744f49365079a)) (q (ReplayFast.packedGroup 6 0x4a44a78021129a0c1c00d8129017e25da00dc021129a04a44a78307127a0614130821d042e006c10682190436004405a89971fd6515405692ab0eee088c7f48fe51ff6403c14f823704721aa4434831c804304a44a7814f0252008413a89d3137e098400d860105c21f143e3816b13961a1c42984eb080605949b2849285c3265c4a680c304c20f5c10e821b2bb6222441282e112ee100c05690cb26ca57dc26789c902c2075c3fc9077139615d43e685e285c3265c4a680c304c20f5c42989cb09c205b213ac94d061226fa0a7c2750252253c0a7802102520b84343894d0186085c10c86a1052609043dd87d300c20dfc171937b137d0b8e09484e113950b8601082c509d604a413083d713960eec4df42c58252253a137c0ad289d053e4c3812986260b84010814f04c2087400e8017042e17dc10c821b002201e41c3835f04de25144af899102520e741d990da84df0b8c13783b305890e1e17083868627008434387cf09560c4a1c3d05912990c4e17095dd0f9e0084343821704323cbc35084cf09d6263c170821704323cbc4a2826107ae270c9c0898a85c3008410b821906261f3c2be90e2858b253410e821704320b141c382e1217245541a0914a86273f141f280210d0e09841eb821d042e08642de898909d215f434e82930f761e743e587d30cd201848c88969026607a4265843d062627dc876896a8627161c4f8831312c9161e13083d721da154c4b6457d8d0e12ae27486a087cb0dfc12043bb89c20d8a1dcc13b1e110e1e10e8217043645d4864834122f90d860b3838685c7087410b821905c504a625891d700ce01ac1a083570c26458c89d9067025206bc7fd80e3057a466c8f38835253624bc945919886bf087410b835e858b087410b91ab21b60d048ca414f80421a1c1308603029e0b1497785f706c21b8a162c0210d0e0b14a4584e91e41053e6ac8021029e25144c583b913261f044a6826107ae030c9ef43b98d0e09843bb83618ede1a6a110c20501dd05963e894ba829f133c01086872916098430185f725de11b4371402182ca00840a7822086bf3ccca1e8f6485c744ec85b83412291088626a89ee829f053c0108165099e17dc00882e328e210ea0a7c021129a0c24110814f02ca0074008923309aa26dc4b38129022e3ed2110c02104420592171c4d509c227f20a7c021029e0592110c4d512f9053e26a89c4804300844a9836112ba25540b284cf029e081c5d5895a829f25244a987c1044225449b28fd112b21e6c3d3814f0aea15ec255895a829f254c3e0894905c609841eb8423110623f4a5c89b28043250c9ab89530772250c1b0895d0f8225344aa80c902ca008413083d7082a134c4ad894106be255c2ce89591222059c46e88e11166209c445881b2b26053c21043b992aa059426784d32c36256a1b0c95502ca133c1af89570fb6134c4ad435f8bee004428c843a844309841eb894d05c60a74426842283e7140c2a64195a0ea419c1a0904682cb253411080c302ca07cc0ca826107ae0ee41af897312f61f1c0b6435f840a09841eb894d06be0d8418180ad152e2004475888720fe215c4fc89dd0e7628921afc26107ae25342be835f13420c249b743b984c20f5c4fe89ad13ca27d49b290bb14010d864ce936513550d7e102826107ae25340568fdd152d08860b281f3032a250c4ad895126ca25642be894904c20f5c171936f12a505960f9819504c2253410e801d042e006c10d8011016a0594110894312b625242ea8c77053a25743bb8f5b129e04a4822835720c508864a6830311a1059611081f3032a09841eb894d128625544ad894903f6059414e885110be216c476887b27aa1e242ec422183e606544a6822113fa26b44bf829d03ee02b442893c3152d088600d81f3002202d41da894d06be08844bb8319132e02b477d435f929a086c4be92ab134d08861108973003a00440948961022e41ba110c94d053a02c477d41f384ea065413083d703e6256c9c0895283e709844a681f304420d7c50389fd080227944d6829d2b16214423e885b134621eca308a0086bf09841eb9380844309841eb894d13de27e420089dd13420a74ac5885108fa216c4d1887b274627ca0f9c94d04420d7c2df82050f7e0ee44f7836113ae1a040f9898b257e085c10c83ba877309841eb83638b1e4dba1afc26107ae253410b821913ea27f43e0909f2bb622244408803116a216446f8e7b26b2008c1dd8219043a27642de89ff087e2534340893f082a08344c7804b07ca211450287f71c5a046c4e5422184c20f5c4a6822113ea27f43e095db11122204401885911be2784030898f058b085c10c8292844309841eb9381040a09841eb894d13de08844ee9365134227cca5390bd11ca23ac42c880110a20b14a504221929a1a041b087bf040a16fc0618415043a086410d8221131608dc4f0913722760ee41b142218f7e08143a4835f0442175a1afc217043223ac40090d7257909d64a682e3130507ce4a68415043a08642de83e513e227dc37992f72911065613a85870436085c0ca801b002202d40f98fcd12e625244c2940283e7065400d8011016a26143e98261043a180410d86690ed21dec24885e30e8207cc0eb83d506be2534414894312aa254481a8952905309841eb894d043602c47f8829d13be277485d89e286bf) (q (ReplayFast.packedGroup 6 0x17242e3867892a32544810495786d616ca4aace8127e1254e2d78ad092a303940708f88929f1f2c34d843102e24c9c3698e8092934fc458642b5a51e0ad24a2c1532159250e11a81ed07ca0dcc4a0c5c90c0924fe0a9908e859b00548a941bb83c6076c0dd42b5859a0ad449ec03b0d12338249dc1ad034a07c23d4c7a906160c3454849098c2a39ca483c615105219e2470d20306ae4212414c6770f9617343b1882890cf185c33c47a99e762fc218cc7a924490b3eaf78318858f1dac2b042b590ce0b3c15a82c72255234601d924690f70594a2e486984ba14e40bb9474909b1fb4a2e42b590ce0ad4163884d28be4342433c2c72219213676a82c7859a2134a2f82cb058e48b2426c2c7109921861b4950490b7138c6894857869e444a180d585061e0c045374853a1fa0f4a428c7cf27b21a82426c2b3230121267dd8d6c908f1f3c97e8269108b0d7c12e48318b6602e2414c35f0c09209e05487230c2a57ba40dc6150cf10b361668e208eab1d3c3aa91b889ef13dc50e48078c3614bc72347f98ff2201c509811f1415201e08c811d144d1fe650c8a85022e28b23eec34b069e439a336c6812169135e33684d68f73027c0f847b78e7a15aa025c84700950c1653c8305153519b63db866d19151ede3ee84d9193d135e26b8a6489ef0d5c27b466d89b6324a309c613005a19b23d9c427085646ea3d7d3b30146274486f82bd22d11ea61ab908c8f430d5c917474d87ca0cb23a0d56515211b3e39e85708d770d441a9907482ff39041ab833f23f105ee0bf817b003d1aae94885e68d4714bc55c4655a22241fa326c4e325c50f3e1ed93808687404c1e74277a77e24248634227844e0d0c826405d843e017413b82791f5d18c63e693c08c030b8c00184c08bef016c02b81f08bd31da433c45e3813a07c202ed0e723be09fc7bc4003800601722eac0030c61173600190708b97000c72645c9800639d22e3c0031d4d073e00181ce8b6b000c7a945b380062e0a2c3c0032c05158600195f88a73000c93544ab8006585a026c00300990f9600186ba8217000c08543c3800634a21ddc0031a5d0ee600192e885e7000c17943b5800621221c3c00317910d7e0019312863b000c49d431980064b82189c00310c10406001810085c7000c3dc41f1800607c2170c37f1ef63efc7ba42c58006580c96e42a58006068435142438006017422f41df81424e1a023c1b10175000e78c8003006a11e42b040038e9a37c49478e611dda000c734827f045618346f44003a51e011c74d81df1c8a041412180031dca06cc1e18f0a83bf077c77c83571cc1090e152928f00063b9412185391d560b147304243808e000c77282e105c6090c7228e9b210e3872171c3511d550b869478e60858b0d4472242a59df23aac94783531cc1011e023833d06760ce41528e4f20f6399a152c0031dca171c2e486ab1c8a090c29c85b31c09011e1528317251e011a0efc00303be3b92152ceab054a391215fc00b284d0a960018ee50b6a0a941a08ef8854b41ec730429f853e0e641c98b22853f2b741ca8bf084ab009c2cc423183fe0ee2111c2070de639c20f7c8eb1002088205ec13b2279011e74d833f1cc1000e00185cd0b92011c2468ec48007000c24e84950f661e8434d85c70b9a3c5c2778e168007374424e8f57017a11e47768e1d29d2000c7918e53050a375a001ceed1cd211943db87b30f521e843d780031bbe394c01d8473041e183401392470c7639fc3238e6f20ba07bc47f8907011e3a44222883f2c460954741400388ca1ecc3d7800319ee08d4239863a800717ec7768e6908521edc3d987a90f421ebc21e863b20ba08c432388ff120e000c41f82231bae37ec01d820f248e376c32a808f056620c4152890b0d520ed47228acb1bc5088e7768e690462191c483883f1dda00ec9238e61044606a212ac6cf1c8902f624e80bd1c3907be214820f0c1a191c2f488fe817b3d5c23c8f57017a11cc75c40bd9dda005c02385750f5207bc3d08617007634dc30292470a324d7433c80bb0dae1e041eb81af1c8a14f4a748867017a088e7448e790566398205ec5c90b9a03647448e611be23be474d8bd104f2009c2a180f904aa088c8614047808e3d5c05e427d985e1b1c61640bd84fa196c762408380164aca023c27d0cb63b1424e8e1d04fa197473c8e8904fa3c5c2f988f31a6e11cc01d8eb90bfe09f432e8df10b92172ca88851708ca3b647768285009202e404185c90b96544428b8519085215d43d480471c8a3c743558ecb017a0cbc11892d311fe22f45a38e9a8463182c3068e66808f084c7768113004a03ec29e87e504622114023429d99b2163c66e427d8f4217cc30085ff0ed909ee21b8435001617c422f427583fa193211cc58f126d08de13e827b1e21088e1728139046a435c26842178f7e426a106c6f91f6d067e1ef92fa82cb003496c414f8f82166c057819e8287163ca92412986120c445ec40ff900e01fa05fc61f27d502d62988b4a80433b4c0a1854c8037163c2c18d34802f086c10c86010bee085c4a681290042006c1628307132e005c4dc8237226e42dc15f8679228d005e10e82190b7a04a44cb8021129a0b14183825f0c06087400e8017042e086410d801100f2258c0348f651e663d447a4822306320a7414f823901fe4d9428b8f6e8037) (ReplayFast.packedGroup 6 0xf5c1d98fd3275e0c3c18689c4870f1f3c39984aa8647092415c826724fe247498b42f384ce4d7406591f305730ae412487a904924c8c133927f1a7e0ae4b04893d12fe0b2415b897b079211ac79842b9870e099c69f8249056a0f5c344899106160ae438087cf09564cfc35087290ed2133c43f8405273e20ac1038205136d0ae612486891322099c18582f3267e1f2c43f869d0b1e19c43cd84cf26ba0e1c69f82b5111a0c8c1d9840d0bd225e44b68c7725f200f415c496d856a4bcc0da9193056644ba179c387056a0bcc4a4c68905be253420d89458cea1f2c33b876911531c1417142f384921a244c8826706164d740f481db03c60e1c93f82b5127a0ecc20288a906860dcc17986972726099c69f82490f5e3efc53e48a98f4a0f141bc430b9cba0c2c1868a9a911b0ad41eb8949137117a620283250685096e02b825a870f099c12482b524fe4d7402b825b0be217e41c387cf138617a499f438784ce092493f935d00ae096c31b85fb0be20ad41d8888d080a099c93f82df129a106c15a894f0ed20e1a446c249071e0ec4133927f26ba015c12d85f1111a4bb47e9488d84921a24133927f26ba015c12d8637009a21fc1c783b10bf617c44c892d11f7e39744e486e3111a25b43638bfc8517004c145445f83d22aba133c2492646099c22f8c7490ff2514185830d153d0b2e85882cb2541117e15a8267267e1f2c1e380950fa61f3c3ce8689049247cc22f92f301764b7c0d5887f0d6e0bec79789a103d24f1a43fc267267e1f2c3e9824908360bbc0f8836d1f7e251472e86710b1e496a22fc24904ce4cfc3e783b10f961f4c9798fbf128a397433889be8597117c2358f1305963f5a22fc2c905a24c8c858931b2541102e3e484aa84cf0ad4b0787690ee6197412482671b9e004c43f426784920ad4b0787730ed219dc97682df129a197420d868905c61c144e183b304ce50443bb877b078210044e182df129a106c34482e30e0a092497689c9115239744c884eb0f5201fc4cf82fb019e117c404840a933f49f44ce82bf081522a605d899f16ae02cc2c888a884cf099c18e8fbe93932f741878a38938b2ff45ee875915b5270e34482df129a106c3e795ef05c526fe15a83d7071e223451f8adb17fa2f745f3953d04c6039c736488d861e28e45068e25111a28ea43fc2df129a106c344867710fe58124dcc945056a0f5c72e89b9061e1924a3e8a3c937328fc5f6858f135b08149a9494986160c344a449a1856a0f5c4a28e5d14fa26841878a0d25ea38924d0ca3f17da26845f9499f856a0f5c1878e2514422324506499d86be096a4a2cbff061e293a43fc2e306be1c1412d4021838200821e4cfd7056e4332124c2b50792092499f87cb08090926124927f048e092c43f8f2b128a0f249ae80cb05be253415a84052bd647cc5868fd290ff0f24124927f048e092c9ae82b5080a100c33a877b059e21fca8749939af615e46be487f83b6078c43f497f9e060acc4bd94311e01252654f8a9b151a1cc44c943c9849249fc125935d03c61a2416f894d08360f243e595f7267e0f9499a43c984924d7406583c9129225147b049498792092493f82470d124fc41d6873fa51e0a621e4c24924fe091c12583c91e5625149ae805703c61a2416f894d08361cfc03d92e7001e3f4c58687cf0e661d341ea473f84920f244a2935d019601dc05c89768e671e949f783748793092493f824704964d740f1868905be253420d83c90532185c1ba83d5075a1f3c3a6951112ed0f26124927f048e092c9ae81e305be253430c837507aa4a1c007873306590dd632c82cd8e7e1812124c2490f964cfc33b899d11e65042145c00b05990a0e6d887070c0909264ce868905be253415a824900660a2c14783c9285a4a940f4840506ea00cc943828f050505fe720817f2b3244b2124c9ad133a092495280cf2871092615a8405054e26b44ce86890496091c1248f2b25ce25fc4a4899e92ff4b9c16f894d104e2c344bf49ad933a01dc4d6924718e926b64d68291048e197433c86150e460a0a4d6c99d0d120ad420283c1051a4a940f489ac936f2a7c54c8a9b0e5e264a4d9c0e5203126b64d588658f3a1f3c43249ab88f21a824d3c2051fb21e440c349a1840a34521e4c68905be253420d93f10f9e186432e95ef05c60f24202499da51e267249fcd43127e36124cec293048e092c14c899d0f964cfc32e82cf0759267615a84050526091c3448299054e0eb443393f0859f1a2416f894d083619dc16749939326265e1008a1493272a4c54d9343153d26463e984ed0d412516019828b1b920bda15cc409128a0b4415c8ff2931b106c2ea92d4928b1c8c6538d73128a3e9a4c5d01d202e126c80d40398072491a204d01905a2485a1e3c3c703461022384d17b056e406222fc5d508bd1c1638487050c09262612692cc839f1f2416f894d0e36073c6fe414baa2202e40a585b28cc7198c171415782ae4ec24c3c71b0e3a0b8a4c2c91505ed260e32e860492ff4404164901892fb00640a5497ba1a60adc7ef4977a05e3f6c15b90d092db441c159917c92d71da43b982e2927f0e445954863927e3e2a038c02500e1048e43181228e6b1cd433c4969abde1c824b3c0b3016228aa4b2c0ad172d258e9ec93f092bf51ac900495d951a0fa454f495b8f021e9431d8f6c92b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52d47778955076a37f24b4c23503da1f2c33b8675105225a24f8c6851d0257ac3bb826093df4c9c17149e58746550a4f1cf29275527861489417052d277e1d686d18f9608d40f682190da10a0e14182e292f725fc4bd49dd8cee275e3e589d693b31f3c77749b998be26e462744f7822613da1efc3df15e525fe4bf95b11911154e1f88552937726ec1e349d781e627424e9d5ef2bc125ee4bd8c5a8f071f2c3c149d1abde0a3c3b182e293972a2462d4279850a09e479f49c98b1e32224e2d393217d270e1fb930887d70fac63749bfa6463cba1eec3dd27d126e61fb8b6a936f4b8c65849ab8f4e1e0a4d0cc6502b10f7e57f83df15e1267e3e287c11969262609d815d2622203a4bfc3f107de2e024bec4410845107e3e2841e92f7313c62f953516d525de4bb8c87073e2bf24bbc3a1074a2bca4b6ccc723e90d7e0f6835e92af4c24649422d885208b24a6c24d157125262688b8907ea2e4a498c5790b222d82426c58f109923be30a86e09173340468194a519fd22a61ed83f3170d1a7e0be869e90ff3ca443f44098c2a542c204487f8f9e21fa446c32d20a11026204898690ff24ac9f78bb290d316442c48b5c90cb309c2c28b6285c30b847b3486180265172426c59b16c520ae01991a4873743e4415839307362cb2415c82b02d5211e383863a90570e941d08b0e90371a24ae347afa1ce0af48b94495a392470c24a91d08f5309846fe877e8f4718a494b8fca8ccb409c45c82c105a64352155c66505550b568cf90db05aa46a23a2d2cd0d35099e13382ac8b7b16f4b048fb28e132b5c56d839715d10f9e1f983ff07ce356a368c24f086117363e5877e8b5b187c9574539a0d60d5c8dc450da3aa0b5487044d3a916195c3428e812bd6206a268c3ed07f20fec5cd42bb80663d3415d82d30582431215dc03305751306abc816a886319d433b8f6d11510b5e01986d121ba3ffc16b91b688131da432c8678879337f496643c78f9619dc9d54387846a07b412e89d510890c4e0199048861b0e941c88a3a813b027498e42d1944201ac5ac42cd949a01ac60442a7854e0f04382837c856f55dc2db42b581e60b8a117d1410339044608892c683d70c4c16641738f6207ac2a84033845e05cc03f8173045e0ad401982d11bc20ada168c03302e63c5a15bc02f27421fb41e392e68067005c01987cb056e1a6c218838702e10ade0198173045e19dca77428fabde1c7a119c7cb05920b8a03ec29100a60f22019c22f00fa0adc63a828f006608cc186840905a229ea15bc173045e01f415b884d12ed0ade1178033061a1864119828f00fa29ec31f8a77056e1c221e4c29101521ec4423430d851e374a168cca705a20c32098c5a302610f1e47783b8861f1d14a0f42b78e22463415b903882e705cc11782cb88f21a720b9c2cb056a05cc3bb82ff802e3f9a179c0f311510b2e0b882b502e61dcc4d5822e856718542e686e882e705cc3e783c908f208ba0a5c1ab029505ce0b984cf02e2264403e8a7b05fe0c3a0b9c171132219a4117807d056a43f435087a317a229ec18780770a1a05cca0b82910596583c15942cb880a1034a2f80b903560bcc1a142b3856a0f5c1598fd30f5e1b041d184e10b5a2a7a0b9c07d02e229ec4c8830f045e2f44286807500ee1a843d190fd002e0ad4a1a840d080a0eb40b982cb09c2134c1e3897700c20f5c050865d2aae547c432929d0266134454943c7a8be06ac05c895707a909262b09448845f08bc12483038f961a6c180c1710862005c1c3422fa51e08ba17fc50d05970ad41eb92f5277e239c47e82cb0606334caa98cb885972a04aa98a9e845f092434e807d078e1ea43e7869b0d0608bc17f82cb271614e426042cb80fa0bfc124869d2b7e29c41658013098108be12487cf0d361a0c3d380171dde1a7403e8293045e4bac0098301055a4e2a3d4c2490f52234463a47a980fa09240b88bd105260a641e383010d361e6c15a938b10c24142381c683131108be1498299045e097229cc00b00260ab45e943c78492410403e824917a21a742748de1056a31d41498f2501760f1c2fc81ab0bee20ac29c45e9802625f2124c07d04922f42159cf5b05661c447e94323834616cc2e5800b01710b262ea84610e064cd215cc117126109269478293046a07b414c82b900fa0ad419187cb0ed209241af825d002617a2159c97b05660b247fa432385320a4c00b807d056a101448e86172c1e19e41ba85ff0686548c1b48df2857301f415a94e905260a6411a81ed05721f2c3b4824906460d7c0d581a30a710ae6a748293046a07b403e82b5081a10140d581a305723c5ca748293046a07b43d484e9123a21a4415d49b0b951ea611a81ed28be43f41a190b30b663ab2187d57d061e55a233fcd6f1a121b1c6b645e9a8ba25da1e4c6a11ff229b21c3c9bb264d0c8ea3a807d056a53a41498299046a07b420687cb0ed20924422431da7d617d4565430da0721c4481e430b8ac24be2179d0b30b650ae600593a10bed092612482b484cf17cc21c42498ed21dcc117c23503da0dbc1d3817105c501f612482b9045e1a24145807c845f092415c8267056a49fc11782f30f9625243b4831c845f099c9ae80cb057209248f9822f18ed0bce12486891322099c185927f05720b7c4a682b50cfe0bcc1918253080a0e1c15a866910fe) (ReplayFast.packedGroup 6 0x2f6e2d992ca92cf4b0480c42a992ce0aa21d0c3a117b5216e42d8a809a5f2fec1f88c2e829702e4009814a92cb2594548497d8f8225f2666ccb31b0e0f6c6b047578f7e1d5c9244a0b9d2a2bd23a7d1b9236e1d3c8d9484990923334505816a9a5328fc9848a4a974f4b5ca3f8a2893e32e9c4f84cbf852e08aa5eaca5925c629925aac4df09ba292a597cb6507222d5258fc1db2be606e254fcb1f165e2a7c5954b2f873a0e546c24b218e76100a547cb71015e29624aec95d07ea2a3a58fc16b1a260e8c58a4a9f872e2d22547ca9f07b62a3a56ac3e907ea354a569cb21165e0fa458f4a9d8dae1b7c3024a7d8ba64a1411094a101862f5225fca7d14190e861d0839f15390e8650a83a1143d035625f80d494fb2b6c1848ad4870329f465f8a4a853f185c404422b853e0e0499182e115a608ac69484ed1322586c04088f908b534a669493d904561f4434d4d29870234a4633822a9a2b02048d243bb9a8a0eec9814cc18c2e34521bdd60906f527960628cc0931b49c469789e5237118d6267847a85fb4ccc4c682fc88b746949a7906e86f73fbc22d8f870c6a0dea6b9c0b3016228826b8ca4109c2301a5edca0d265629325e6caa9015a2e8a590c3f507b62c8256bcf4108f525de0199578870700ccafa422b84560e044bb8383043e3d9c115838112ee0e0c7bf829f08ca2f3451a92150352183441b929125a6481423984e124191f761a991fe8d5700cc8e4438380024bb488043818fba08ae14f84650e1a2b5c391941904560e4c90a8f7f220206a4355883684571c8ca0c8ad70e1a0a7c23280a90e020e045ed92151efe44042f393e704550e06054870115ae20ac1c183809abb2bbc0348a5295af2b5c3914d438c36345629a8434853f0a7c68a8d2992ee34a268ac29f0fbb0e6c415429f8fba0a7c69447dd90560a7e3ee829f15af5064170429f853e34545e08ad7147200cc6a14d15a7b24bf468a87cf09560e0268ad2fd27b234541c147dd8fba3566391839a9a8701ac7b8410d821a0f4a470c8e121f527961a690dc8fbb20ac69443938fba0e4c4f242d580660b52697d271233d07063a681c1020a14f2694c62b1efd34563e784aa9a0b1a2c2624ba7974e35bc1fe8b969a030ef46404ba787e20fbc5d34cff9ade35ac2bd8d6899fb33f46ae8d2494070d4c85443198632442a332c66509c255c2332cd7515350b0e1618664844f280c1134b938ed61d8c179455f82ce157a535c1e1172513060d581a303e10ede1db8f4086a30d442604a0194d6411a084c10914010f0e07983c299ef0ecc1d487d115b31c0438f438195b20e0456d438387320e0a670c65f0919040609680f3020133767de85ff25851f766278aef073e2f021a8c7dd21b641a41ab91aa867f0d4419f4cd39f0a0de21c9c39907262bca19fc33f232d198e37291d68cbf197c3314327864e0df2546c0350fe929b669689391a191f763ee9047069a41d2535c35521cd27969d68ad28e130cf41a990f0853f29b414f8a8d1a110e6e1cd870913ca29ac5fe499d8956267229cc53921b90ffe1ff83f31a2d2e6e25583a88e3b106438085c889ef1c745cd419589ee0652645ccd319ba322c8064cdd894a125c8014cd3a00a470424f91cc991712648e34c77a06248f424e924c98cb40148e0849d23952fb62c88ba697cf1f4438f4bd383b613320c6d223206606348524bc99a7e4c0c3c34bb381423552284c5090f6d27463e489d0975f355c17d4bab8f4a1e9c31d42d38066438480382d323612e6e38d85c9049901e603f847900f12e4e0ec81b6970f0fcc8654b8389aa42ea13ac4d904e92dbe4998e30968f24cc751497f806645ba454c8a916dd1346268897e91530fb445442cf8cea0b3a381c6850e050f3e01983ce965b1f149224b1d806635c2366c0330d990b761ff82dc94f300cc8b849bb92662c7216dc03305b521fe0fd92928bdb11e4ae545158aca14ac2f98493003217d428a444580ee01d400b801e886719dc33a80170c090d7e11a835e842717b42224169842605a20c4c3a303110e3e1f9907685bb00cc16e42a3854632ca0b2d04720be0af47da407982ca47cc03c40818066020203cc079002e1a744dd8079002e21fc34e4079876624ac34e816500fe00d4428807900a2013c83c805306f610cc952838f17a229e2594c31125c527f64fe859517752bc65d889fd175d29e653c91a2953b0e9454e4aaf86a20d4c845450d806614348d84a9781aa07c24bbc9772b652a5654a8a969533138c9284a9797ea29141848bd6857307d415c4a9386a60cf487a4a8d873e2c423f4c7e91f492a265918117172d2a16009825894f72fec61683a315cd29e68d084991ff929de1cd8a6d853e2f7a032c06524c128b68e89007093a470a367c5730a561b3a512cb29163e2cac581823d1649287665c8cfb1a22344c11e8d0a94170e5459b4a079a164fd465c4a058bb60a6249fc61b11e51fce3f9893e940304340f8456181e615824ffc49f241127f62cb859b1b7913d61f887c109e927e6682819c93ef3d8c847910d067e47b2220c7c10882249235fc73d0d7d27d668b89111a2127ce941854e87931f2c777869b0d060f224f8cb8b1a120fdc69249699e864a024aac6770f964cd47b68db0848327c4120895512d227824aac2410f9637844aa49f18f961a844f8869c92ab)) (q (ReplayFast.packedGroup 6 0x476a1f5c3eb191112f6313862f22c1124e3cf87a70efd0f662ea846083cf13441f783d8813f12f404f849303cd26e6365923b18bd0d3e130834e8ad3027c24844938ad2124a158c0cf056113468f58b9687ff13441ff47e98fd22dcc1f78c7a8fd30fb41fc8b9687ff0ffc4dc4407a962101a13cd58f04f21fa2109c2131bd9265e01991d28c9319244cb4a7d8c9229f40fe8a9a9397272c6264b2b8b4a06fa53ec649132e2caa4f9c20514f9141e64183091885006600c850713e500867d98020963300cc58c4d358fe60aea699c0bb035a20c219cc33920cd252612386b687ff0ffc4a44d318af232ba578c58f15e1265e102899693bb19d44ee4c79aa2231e2195c4d106551d36835833f21b9105e20b874c9a5f3cd4626423d94ae294452e8a63047a2992626cc53186631640b78c4c9a5b3584547814314d134ae0198e92965f2cbc6de85831b6d244e01989128b9702ec01b85ca9a4f313c49c8c5a9a072a0449c8a8684b74d7412d82f6971f185479486e288c7118c3504b8d971a2e3c26d8a269733030c0648a5c899b376c2664ac797322b1a67ac7050759006e00d8d8699e716fc2e185c51b5533be3d682f8998713542708d2698f300dc0964c4baafe10ea5dec35f04b92eee0fe80ea976f17b414c4bb58d2a37a2159c0f305652ec68e991430c523d1a578c5791b05006e00d85791a7121366978be28c7718ec68942b7909a0adc5b345e38bc62edc5dd85831769065e9a881cd032d26ce4d991d093fb2bc45d889fc97732ee45de85911b8d26ce7d180e1206d0d36860834d02d50d06814849d06811afe4d991a4856f164461740e78b6e0adc35f40e39bc6039c0714c4599860c2468b4baf975e34b42ca8d3c975f16242c78d30965f15e42c78db8905316242bf85951b89059601981648863106421842a58cea20a20f2c1e5054909be019826e8bc716442f14b0192662eba0c8c19118f12abe3838e248d73196435c43838f820e0a4ecc5fd13b1260e10e92da8437086c4c142c98f3a0b22483c219120d1cf62138ea08d9f1cf436744318f9610c2399c79b0e650a9e10d82a6905308644144943843a250a152c1d70549264e01993748f531f243d443c7878e1a72375cd811325156637a8558866b0d14375833494db0dd4a36497b965e2b0a1fdcc3925c631121f0d2b703d251a2195c97b14da25220c8c3ed07c20fec6ad4127824e049400f410d865a0434195418d83220632536c3ff12f5039e07380e51e1d25e60578a5e8fe71974827915088d32bcc9718afa87170f3c1c587dc879f35f46958d2c871700cc4bc8e1d07164b8c6818d351a6611a467a438b82d61fcc1c583cf19dd25e66798a6c91c30ecc1154857867a43623eecc4d18ae315462c8db518951e865778c5b04ee313a1aac9791aae0be21a3cb0102d50d161aa8345068e215c826434786920d1c82d435591c22abc8838355209518ee1028a80869b18ec7588349069a442a31dceb10fba43fa228c7050c0a1a2c12784510c750d3e1ba83d286970d3c3d0434586960d141a690929c83467c8d5833d23290d3e1a79075068e46e21a7c349069e41aa580cb0307462c023d0d19f23560d5483447938f421e4cacd90549c6317b414945e38b36178a712c4550a950d068f4921f068244223d0d08f0f4244321b6c4c91e820db2066c0cd0d164a72710d023243a1274914419183224dc248bd23f2242462492a89172149387667d8d1119e211a468740e39ee6038c8044e1788e63eca4ddd609099226ea702c0af0c2137ee06684ca9bef1bd409c9042882f105c194417d82fa15ca6f9c28d00f137c602c95048b9340b41c4445d81e6172202ccd3f00b1033e7d880cf01a6117202cc0592c1217c49ff495185e60ec22e3c0f30b8d178e2c28dc4832725442f141918322064c7e04de985e60eb2280c0f312d5017602e91350a023d120f7c1ef0ba1378e8e5903301c23e7a389c7c30e25377e9c1929e856334fc15887869bb7034412e4a9786d237da19dc33b067e43624ddc23b25765412263c5790b222e821b6c4c7098a0344ad542f58bee0db454b40599a7e58244dd805905e9375e12382929ba709741d382589ba3078c0ed81b6864f3f841934b9585260eca0a0c747025a0504082837c864f26ec17a81e9064e25e2066c0cd20290f661ec8b94908f1a2c4234709864a4ca218cc31915961c22486c4cb019a24326e7c79f24d9219649888649b931e74907484788b2211a384c709214d150e915910d1f16150c90d4747801a539235cc7670d721d1a6c0c5891b0136d62bf84689b63165c2ca8b669a5715e46954b339666300c0348aa29b0b1e746c24d87803634f22b6c1790ad936163d287ad050535f62c4857f1a692a4e549910e99a302bc07647098e12446a549ca9322620ce48fd4a039406334419e8ef499a347e419c912c940748bc8f6834122190c6618c8a03224a0d548294b1382d62c4c1d18d0a960732e4668839d1605172e0d38830834b06b40d285ca9af735ec34e4b5186122d422b9c73d0ae535ee9fd84ee9aeb2d5c0578a3e9ac329940578b7c84df08141374bcd92ca4dbc5e646559a26345c5c48d0b0caa32e2679c16b1a1a0e2c6794243800607c412180cd003d25464a880e501ce3c1a6a9c0331e3d178e7ff91af01c63da204cc0990bc5351626e84df14c9) (ReplayFast.packedGroup 6 0x25d44b8878b0f2a1bdc37c83cd110a2224440881303aa216449482e9011607fc09d8ef3273603dc031806900ce210ca2344cb827651121e5c4df11bd0e260ff86f3074653aa17dc1732ac107760b98b6900b22de409d838916e6288c0fe80c300d607745bf85412b9e03c43ff8813288a0dfc39141dd944605cc5b481dd06122dc20eec05916f20c845b8417385b226445b8852700b22de45b98a2302760b64a22880f119e033c0b9948b28ce2dfc82b8b7482e72dc4511805916f201ac0ff84cf09d62dd40a3c0c51311016602c8b7f0dfe1f4416c897314460f2c5b9806b03ba133c2758b7502e6051c2f08b7103b2076c74e843d2c12132c3fd88ad1cf60bea265c2d911be0bee17d8b6882e7288c16c82e30f2e05cc5b48b71087a4a8a0a3c1dd09d625cc16c83cb0dfe1f443d584cb028e17c42fd89590ed9132e3d587290aea288c0ee84eb16ea031426786ff0fa20b6427885870ace2dec23f855d11ba22cc25a843d2a5614b4af341dd85b21bfc3e8951d0bba224c0ee858705c6569c38f852d2a0d0f2e37f87d1015213b42f2962b1e2a1a6444981d903ba261c35c93210e65016602c8b7307130b644c8433d89ce113c55a94050995016616c8465071203cc3e98a2316e22c5c1848b690aa2034c19e8b6d0e1616f47d9824705c601641e589150d990cf61d187c5144607f403581390dea34f48769043067a2daa2a8ca2305b2084417d8b6d046a17222a7c04d2c090e261c4854189be288a1c4ca2316e20c360fe806b0f8a0e8caf6937a85b3020416c8b73061a2dfc2a086870d12288c5ba8b69158a01ac0fe92bd0ffe1fec40988d3115a0e2482b8e7b16da54b45bc454185b22dcc2a0868716e9150626c8a228a53031495e93110ff50c361868b7d05b21eb44b986830d0a25345f3430d8b9e0c3456242d98a522b14186868716ea1a242768a2316d20b645bb87db1e2a2e042ce8b7109aa1ef45bd83a329c20f3216cca23158a0c3427686830a521a1c5ba87ad0a8202ec26a82d90b3e2e04362855116f2179492981d91212153c2b288788aa31a245b48415144619ec4ba897102362daa16ccac5061a1a1c5ba8a2309aa13b45bd82d9222d1506562830d0f3e1772294cac5061a1a1c5ba87ad12e62dfc34186850e0613b498a8a231bfa4ac409583ff081a1354846430d861a2df2292c4e7089e1492186c30d01022dc49718527872a2daa292c79f1bbd148e5b984e3144512a61868b7c874301e4115430d89c2288a131c7c30f7e32d2096c011003a04b20b7c399290105863cf89aa819301fc115407180e205bc526407182c21a74267870d00e21a6c3e583a1149e28fc69483f1147101c60b08a4b0d3a133c50693bf11ca22b47aa8263148a1504a5a867b0d0e1a245218a371cf6105406493f5087a1f0c52385511f6651ec0998a3b00e21564524426382c2292c3e18541148e1a742678a0d276223a44658a390d92098c08e8a3b257613c429240718f861744474891b14760c3408792ad00e2538a0b7c1610a82291c00b87cf13b21a6c341874b10760f241bf8a39149e29145258e33147d05862a08a47002e1f4c633869b0d0a1a0c0b08a4d129a58a20b0c7d30d361a1433d94b52baa1e5c51b869d09d6290c6338541148e133c6f0816f149e05842548a4882c31ef420a85c5099e11fc2c190970e5e22bc45a88f711b61bd49c689110aba28ec0b08a2109e2521410486008953192c52284a9144205e410485a11dc112a62ca86c5095214a429144a9919a222c5069083147d05be3cb8a371486005ca498a4502de4fd484b847d14924e94aa5885d0a4e28340b08a2107ae23340fa81190b2e4cb20b7c017292629143428797146e290c45888af1196229c46d8527149215fc23f816f095228f405193051442157c294c4f1028d149e00b9493148a167c2f586c11472283408e85290a4e165c27890651441150634e84cf296a575400b8d83149a20443e98c6709d61e5c34d8a41148628dc53a843f292639ec45888d3000a1502408cd83149a1a742678a4b1b0e293c3e5869b267e28fc3438a370cfa290c47288ad27ea11f423f8a49134628842c888111471361e6c18a4d149628fc1118a389b071a742678d81149e360c5258a39147e4db45064d839b02293c3e7933f146e1a6c3438a430d3a133c6338a41087e39ec45b888b147228fc5608a0c9b03005c1e44a758d1228dc20a879f0cf6293c34e8a751b0636045104a75949a1a1c521867b099e23b446a88b514ea2904276956f1495360e52686f30f7a170c47b872f149228fc51c82232ad6292a6c0ca4d147e1a2451b8687148636041cb8a389b031a742678f2d111223b445a907f1cf6292c21f8c67148133be95d854f19de54126bec59d0a06192c2f087a52a71358636295bd2a75356e01591e680e7009c039478789921e1c27480ce9aaf1a544aa4d3d871250fc8a244bd897a395c91c4d39a17a322258bc033162d347e5628b7d16da54845bf4d1d80d611a258bcebb169d2c567e78f0504fe402a54dcf0f207e11ac8154923962234846928d1f124634723a9c753162a07fc68949b785c60dbc422486d90da10e23d0c095162d1dfe64992fb18f51d56295843a8ea708041038b0e8ea3316c627823918bd0c3e3d0816a83bf077c187462f936e321a2eac7530eaa4782268d1d90ea2))) (q (q (ReplayFast.packedGroup 6 0x5f42178677250e19d43e5801700424eaca0882552b0e5412010c7cb0afa052c33b8675002e017c6c2817d085e4a1c04a84cf08e61a544838d571c2e13b4010896b00b234d40e0405f82fa052c2178677250e025433a87cb0cd2005c02f857d04aa133c34a890709da1b441558033038210cc2c383e50a7a15d43bd85af0b46089c5b58c5918a6294c62d81f708fe031444780af095d07061af824b0ece1da439c873b037e07041138d2e8557274c162860506be092c3b387690e760aac0df82ec858b161c1f2853d032a1dec16980dc84ab005c4e987cb133211ec9d5828d0dae0b6202fc7cb00be11cc231417d8cee10bc94382930cea005c33b89d3085e4a1c23287cb04be11e44cc93ab0dae43848eb906f17624f9c309414b885e19dc94387cb0f6a07b411a814a812b03cc04a414b9c621a8204ac0bb0b5e025434a8687010238e424a40959e2e02ec01d817d106202542d786770cea005c4aa8d85155e25ac2988f36812b00ec0be88311d5a024404a935d01764dcc76789a30cea005c33b89d302ea16bc05187cb0e921464334825f02960b142f483cb1e6e1b445c985fb251e256c2288acb08ea11cc501816b143a037445c87530f8a0f6c4c98f8b245e0954913417d9d5a024404a935d01763b3c4d18675002e19dc4e985af010654443e581d9034e06ac1e585fb2642145c29e8b930ec62114a749530829702ec00b89450295025e006809702f914960c680248797005c54e83ca8a4706fc01240d1802e03cc0ed81e9012203440938bda89a31d3c2ea84d087bf2574534434995a60f7a19bd19723720cdc8cf43339c820ccc1a491f88337014c0cd43e983220fa468b8c5f07b6341a1f4c74923fa0fa41fa8cfa8953556426a84e1193d106e6618d02880f15e42c18c2e819f033ca3343bb83ea07e45794371868a05aa00fc21902120dc43dc801e81bb05ac62d80dd18ad0ac6158941316a50ac608b8be08307106c33a8677002e1a5402c8d85019e1a5c69f86b705621e1c5e4824b03060eec20084330ef61ad42034493954613846c943f78106069405d43d5921a17ba1e6cd850a950f2e1d287810cf10e9632c8734871b516c8e4427f80aa11d403d41a98c1a09fc6ec81a8838b18346fc81c483cb0afc027800b03ca069c1dc437586ea0ff41fb8bdc86eb2d4c1f88b5686a314e435d8a00868f0dd410d894307a90cf6249869a86570d1c5818397072a2c2a17dc49317590886077822114f90276735809c85c330fc2bf8c42813b02740dc419b852201e20c4c25f00f20b8206ec70d12d206245298aef01ba313a0c4c4e114a503760cd813b1c1a03740c480bd0795066e32190c681b7073406d819a85db0aec2ef802485d3166c2c88cb285c70ffc4af42d98e460d42132c08325cd077614c822a83ab149419e417382ce4d820b7c08127e105663e985e08247346c2774025804a2b1202cc41b0f960b8c0268f6d04965812012c12316fe01645bc86ff0f9e009416c897327e23ca448e962b0c2a03cc4a0405980b212a45118b7d004a2e043df820102761764474881302b22d3c034816f16d5056602c8b7d004a2e043df84a902462dfc5118159223a018405d8967074e2dc41748b6c82b32dac1ca8b70817b04ec0ac87bf0402176447488d32966246c40985570de6132c88e82ed017a1c3c0c3813d00ce182c96980fb2a89056603483a52231048e02c84a916e20e8c02c8b7d004a0cac97a402580b22df40128b4f0246148c51181dd16e1048e0b9805916fa048c5bf87c304021764475880103aa09945bc81590e6e1e6c0128b4f074a25cc51180692a7e4f345b681d11f6633e407886770d9909960128b4f074a01645be87c302e644740348a2282b3009403c815901e6048c012822b02e608d402c82d91a3e0dbc3e582e282b300945a789bf004a01e2091c025169e075402c8b7d05b21f2436d8839095603cc5b682e302720e3437686ff16f2048c43a8367046a0b643e48025169e12ac5b6838d0272075436d805916fa09942ba815911d2204ca408061137d09964e295de82b301645be820102e6174a091c139040223b446a8817041a4edc0ac948109e210f408980610a7a15d431a85d2804b2dc40b982fb16fe149c02c8b7d0f8e075428c8749040219f498488e910e2246c1e58b79079a2db409c8265021e0e145969145227a009430586a901f2048a1e6c2d90e16013445443cb8cfa23a498487c7040204ec3798557077a0bb470680bd21e624b217dc52703aa1f2436d95e716f205cc1748b6d0e020e9c39042e980b22df43e3867d261202f447488711d6a50a20eac05916fa288c0b98b7103ba07545a741dd873e2ca20eac17300b22df45b8867d11e2222c3e38a2305b225cc0ea8b7f03ba2da429383cc83bb106c9f886750cee27420eac17300b22df45bb8b710cfa23c444588e912361f1c51182d912e60e8c863919d079a2de45b4841b060619d433b89551b0a092c2a7417380b212a2045c4eb254d01660b98b6900b22de409d8b711446149c0458b7300d6511440a88010795022e5b8852700b22de40ee86c105f60e245bf8a230fa205cc5b482d901160f343e08f1509da1a643ba8b80811701645bc8b710116149c0ff813b110a204c469939b0a8a018421e8f588117149c0b98b6900b22de417d8a23018607fc20a813b0b86) (ReplayFast.packedGroup 6 0x76c2ba80db0fde059c673859f09aa337c20c84630eb9172e6748b0714e6193466b87c703fa16d420e888911da0e2471e8cdf0b931f3c2be455388f63d041354389999217242a98ceb14e6080c3e285d519d22c1c1c48a9517ae109403488851026172c9cd8ce503aa135466f45cb94e6080c67587c50b920e2454a8425110a204c5838bd700d240449bd438994e6172c539820319d61f142e485d519d21f4c2a984ed0bbe1094442891b11a6204c12f8b0708ca337c0ea8ce5071252cc38b939b0c1658041df45cb818a13542a985d519d230fc27687d319d61f145398b870b95177e0b886a08bab17542e4891325c517562708a728ba300cc7f645c9999217246754553960e335c53985d119be13646758cc912260c322a8c5510aa51746af18ce919ae33ac66485d10b6b16d461f45d194e633242718e971975172e9cb8b848b930e5c65d42e59686352c1728dba8b6b0fb465d45b38f0a2c843be44438496110a2d1c3bb004903ce07985ca821303cc084401f81e6007a02cc0f300b10fde07983f6864703cc19143cd81e60f322c9c0f31aad0f6607983d88b1b03cc4db458781e634ca2bbc0f31289069607981a48a7f03cc49d424381e6090a260c0f30981147e079865e8a2b03cc670451381e6267227ec0f312a913de07984f6850703cc141424981e60922185c0f3061508ce0798232858f03cc16342a581e60a92266c0f3120d129607985f6800703cc001449781e616d2242c0f30b6511860798586877303cc1dc43b581e60ed20f8c0f303e1112ea2585032b450f6e56a8d5f07b635e2224d04720da41cc0d48f1a888f07f49e84443abf62c02214d49d10ea235440b93b708d64e6a097c1ff025d0fae18f885d210200941eec3dd07d50daea848a8686bb56e4605858f180d07ae3d281ea86af0bdc3e5804d122a4cfa19bc43d1d3909161d1915e845f045c2c983fd048a21fc072822e86671f1cada432d86fe02a2142cc5518b616342bb802520ca3162139c82d112e112a10cc61504321acc7a786050ec61dac1af426d81e620c2135c25f00f209cc136828504d64582136cfa504e609b47a54329aa0a4aec99943118fd2314468483f3171502660798098845b06141ca811713f24d2a10fc333066d054614983a8829b13349dd8ac6824303cc4c3410b8a5e1c6207cc53b0dc903d61888b50811f07e4a39408d948213546004089959228aa023cca32a4e3122021d039094a001c9278225247100b628a852b087600340078cdc800f490c24f90392486125c9278329000e011c85540078b920ca44cb94f324be03cc01d821f041e490c214802d121620d441e929b10161fdc02192570a561d549e594790fd617c423284731f4a48e4024800701121f540478483231a24bc22391610a7e144c5f58279002a3e4408591f721860bbc1ae825c81133e9491c802d043e045413c8e2c800f172491c804924ae4a6c1ab802d1dce3bac10792430852001c3ea80f501f2144c8fb8fb30659001e02480070112120c0468121088e11240a8814d0dee4d543f840438b92490c2d1851f090a1a9c07d8357005a083c214890b045a20d431088bd0faa13f4021853f088648e423984608653490c24d9258821307840ec81e902120dac98383288b9711e402c45c9a486127c81c8fc72251079623c81e52571168e1ab860f0d4e147ca8d84fe8b0300fc75741e581e607920b9c58102e515fe07985ca8033003c00c45098bf614222acc7cd0ab115062c5854081171f4c045441989d258b21ccc68913210bd653e85cf0c9107b600b823503da1f2c4f742c988320bd20a0c7b1059104b6096814086ab24cc1aa415b8732056a284c5f50a110cee1eb833a8abb1cbc2bd855c8acf2a2468445658db6577a2afc5752919156639c93d28aaf018434745518cd20aaa2a7cf95154d15061009248813302641564539abaa005c3e5877d0dae1db2296c68310cd149e6b98025015e28d2266c1f503ee07e450a44af82e20b621bac37517fe2f941f78b6688c7185ca7f44518dba1c8a1f2cd1d17a90f2e1e587c30f8a35aa1e5cd9f0f8e35b21c6c205278a088207fc0ff052d09fe01a827e85db00bca2642d38092372ca6e42cfa46a3e842359256858b127c84e42ab8fa6440a12ac2550b36163c5d1425597da36820c1cc8918922a64534414b923a3ca433c821b0cb637c469f84cc812b3114545405b996e0c2453f4059a5ce3bf402780511275015e11a81ed28ea015c02d893a804300842ed867729de0a4c02c814b0d2a1b4433a823503da241c14c8439001e00340058809012a1f2c20b81830496070616783ac830708d40f687cb28ba26dc1c3950505761ce40df8227004a314462c8a530b0a02bc54d414b8f961a8434380810bba0e3202cc0210bb619dca778293053210e4006800b0f9657f43ba877b0ece16a41af843302961a84a08805905e21c24752414b846a07b43e5869509de060c4db40598f96005c3509411152e3e32010d28f0296008447c8675002e19dc4e981c1176e3c5400b89d30a7601620e0c6770cea2edc4cc414b804219d400b867713a618b40a5869513be38c20bed1df201e46fc8738f790f5e06a20a5c0210c5a23e478a8675002e19dc4e980b50a7602544cc940f0d121a1c7c68dcf2aae472402fc313095101663e5857d2af22acc8e4402180be)) (q (ReplayFast.packedGroup 6 0x464c08045001217142e085c30b7e186c04380110aea042c0e480f31b3a36346cc89fb1c2605e4244868b037211645e940f38aea3e14004847301e507260438f850b8a17042e18209037205e40e4847309ce4d8ca5e8da88393002430d85c10b86365c21a86a31bca2102085c0870aea3e1400485c10b860894085820903724b240bc84e71b2e1a8c2a6410b844a021c2ba8f850012186c2e085c30b7e042c21a8d9d03e63662085c2250aea3e1400480f38c3607642a68e9d021500460228981010e002430d8ee30a6a350c56887f508e6003400881c901e6074c11481d909ce16842474229879a141498641d989d233ca0e9c0090e921dd43bc8ed102ea0b0c11940f3801217042e185bf01e61de44d1817514d615346df40f3801217142e085c303a61b8498686af079a10b419880f283a717142e085c30a0a074c07985b083a700240bc89190ae5072600487f5001e14d46ff85a7100d02de150889509f63b5a043ce1b010e02da079c4e71b5102de004861b1a8610d421c86a3002202dc721818f1dc502de0048d430c3617142e085c30b7e2e745d18b9f17420c1c22c82250f6d021e0438e1a808b4a34004c1c91c36260477b803b016e002428c8044801302dc4c0803b1dee0024022d479086e2b4423985c51c863bac6f78e5f03b23ada004c00901e614ac7758ef11dc6126c761804505da37ba022c981044a3adc31380091de217141df846b253623fc0228e8681e703cc77580b713023bdc2e085c31c863b5c35384f90636231c75b883f08e6588c2d68e5e81e702dc29e898101e637ba05bceeb1302079405b8def1dee1a9c94780090b8a17042e1860b03a63bc472f8eb7041e0124313846b06361cf428d86511dc608a476141d3930200242398225047e3b0c771849b1de102de4c081e505064a6c14f81d308ca11cc18f80b71be90c7e4c0828325360a7c0e9847308ca0a84b138ebc854317142e19618853f26040f280090b8637ac76f8edd29ba3acc2398225047e3afc24d8eda8507260441a928f03ca002477b8def1de2397c3398ecb1d5108ce2e085bf195a169c65941d99e7a588a0e4c981053e07241ed8ee3094e0a7a0e9c5312bad072627f831f053e08cc77b81c91d7e13e4463883f094e3b1c11f85db1c76031c72c41c989fe0c7c14f82331dee08940e981c90542076414184a71dc6170c2df85a514350a0e2ed8ed70a9a152c14181e10f4a15bc11f8e4283b3089418381d88543170c5c880051dba0a846f54307a8f61e746be41d98012156414f85c50b8613ac6d68671193507262e285c10b8616fc0e48dbf09d636a20e4c2250b8a17040e481d9167a089427581c883b33b5c2ed86a709f2231c41f854d0a9607643ce87070bc208fc1418e291c6e00ac4618ec1060e38d412f937d1c550a0e27c88c7107e031c72f41d38bb6226444a883f252a13e425382831db6031c11f8e3e839352142ed85c10b7e36746a685051b862d142728eb70392226444a883f252a3b0427c8e5a83930e440e481d30f1e170c183893529225374a2044ff893e0a7a18fc2331dee146418f95d7117d0c7e14f8233063e0f6e016849f1d850c7e28c80051dad0c1e2e285c326d50a86a6e8eb2846700241198ef0853f0024778423388e611e475b82331dd50a0e72c8e63005a396a119cdef05423a1a004c3071c3600244c080878b8a16fc28884e909da02c455840098012269477b830700120c7c1198e230bb63994043890b00663a3a043c6170b8a170441a88a11d1e3b2414180870c9e121a119c6171012392a004c29f1c863bdc183831f130257fc008800d0016176c30b88f30d2a00241198ec3093a3b8a119c5c51c2a380c6e69623106a4a6c45083bf2c5e3844704865d055e19e439d823280130c1c18f89810bb657fc30b88f32bfa386c30b8ef70b82002476b84ff07b6231c6ee8e5887b7170427f88c71182203441f88a30fc2588cb178e550b72394218fc9811d0e196c30b8283810200cc2e285c30b7e19e434b8017063e1ce41418c9b09d632a218fc5c50b8216fc64e84eb195900260048dea860f0c1c18f84ed1e2d0c7e18385d511a23bdc05d85211cfa17bc2e285c10b7e38e464f8daf13460c7c1ed4521817617142e085bf25be06bc7458e2f0a4217bc71c8cf31b5e369c281856c8bdf13a478b45d5860e23442df80330a2217bc2ea84ee8bef33b41848d7e8bdf00cc18384eb1c721a5c77b85c50b82170c05d8c9d1936268c4209629194632643628ca0860f26bc18387d301021a82183c9af11a217ba094c12917f60c1c66745ef806617142df8c9f0bab34fcaae45118b8a16fc27684e9193d13ee94a84fa883701e41bf822a87170e2c3ee80330835143e288850e8b97080caec44f58e5e13d22dac7d30d3510662fd888c82cf0acc14740db81b600cc61f40db960e036c66483951975057603581fd11d223ac409880102ba074422340db999229cc58381fd0b6a107444488030b96036c66b806b02ce4af40768cdf015e2e14104940682cf137c53940db8b9629cc06d81d519be135453985cb01b6075466f80c50b6a2c1c0fe841d26322e144448803015e03ba06dc5cb14e62c1c0fe85b5083a22244128881081e036c0b383898aea3c520b3d319170a433c53940db960e339409d85c307121f4453981fd099e383c94f8453170a) (q (ReplayFast.packedGroup 6 0x5452028c58f184d013ea3a8051009d0be617c80170d061a14966824d15790c1e3e285ca80bf017c05d42f98f9e0be217fc0170e061a6a17cc0870d350bb67c1869a85cb10cc3be42e180423ca20caccd9032a2aa2114c22901fd05e60bc8a54830700440c142d78a6e14ec3be42c794ce29540bc8a6483d7005c20281eb20a10a7e0b58a13174e2a0454388c9144d013e02784c0850b3c34aa08f96850749cc5ca423f822e557a10ec7770d661dbc30d821d0ed908f604e80ba84670d7c12c41cf81860e320cac0c30b9503ce00b9326813b005c04e805f00f208ac1e483b280bf017c3bb87630ed61dd404e801701e606fc93d823307520ecc205871d0db6073c6fe8e0b032a56ac56694a8846702741d040f3813a01e41158233013b017c04e87750eee03cc427828281e702740798285047a069c01b8021020108f6079823d00be02740ba8087004218543bb86e712d21ac435982c7010208fa142c0f300be02743bb877503d215fc0dd40f380be02743bb877524ee0a1407987ad05f2017c04e87750eee06fc14f80f2855f0a4414c805317790a7e35687ad0c2a1d8c3b5829f00421b9c705829109562ef214fc6ad0c2a1c6c01086e681e7017c04e87770eea0a149b9823d0ec61dac0ba82b501020a7c35886d71c2603ca14fc05f013a1d8c3b582b5010211743bb8775037e0a149b98acd24f608f430a801702ea18143198291052652a41d685330db64194079428580be02743bb8775050a06fa11ec05f013a1ddc3ba823d037e0aec142c285020a1602142c09d0cba017c3bb87630ed6005c89187f3055e0a1415a94bf0e8d0a1632e86150f5a1ab4221821a847b0bfc04e400980124f6a0f9c0091675071e00488f482c31dbc3b282b482130c3464240f3a3a246c46398284813b2eb4343805f01e621cc079809d00be0a44a7994c90cc2410408440f3813a4a3c148829901e653243308d55021302043cf87ad0e4a25a48d240f3951a017a04ec0f300be027436f8538813b05d4079816107ae532404e837f010219ec02f81c715a22ae4006807718820a4c4d1823505e2355434491c5047a0b847af86ea81e702743cf87ad00be05d42d385af0a2a4a343bc8081002e1fd430d8ad1157201dc16b84a9191611cc1e490e10892515c19f830e813b020402f809d0aea169c3bc94e70d1256fc1fb93730d3a21cc08484cf03e640ec626409d8f4e017c0b094c910e606bc0d580f30d1a02740e783ad2a32091c017861b064d03ce0b081ab0346017c439869d01e60eb414f83b908f24b9a14fc29329361214164423f83e60a1469381f38e9a0cec19c9046836716bca0e405f83e6017c0d988f905f506569b9874728b9017e0f985af15a2017c0ca823f068a34ac16c423f80be07cc00b877b129e0b620f9c19500be08fc00b81f3251e0a7c3e5824105220a6402982e5070e12bc2bb42e585da06fa141c61925e206fa137c479053108a602a829683e7065402f823f02ea1f2c11481f30d3618b43e5869b00421a84120829105321b4402992b908ee09745de83870afa17ec31b8739066a54ac58683cf071507ce11f826f1c0106563448195053e065402f81f30f9608a411f86a1099e0904586801702ea19dc33a8021130a08d41258f6d0c0a1e0423083d720ca484490992190dd6146c98482e484531cec79c41f3832a017c11f935b048e4c7c6e4840113090656a0887cb047e017c0ca8953176d065619e877b1a91017e114840105da4a3c1508175032a1dec33b86750506140404086870d2a1a240f9915100be3192141c01719e90656a5a87cb04521004176928f050608fc0ba8bad0102380434386890aea169c2d785151f7235544e5819519162a5ca3c829284530bec1768283037e1dc43b38575251e0a841bf801702ea19dc33a83070d420f1ca0885df075a08a415d8d35064a3ee2183c01717690bb6176823f05ff008469b42ed8f960bec7be869a85430bfc6c040d581aa07c6252829281ab5464a4d81f101360352141c28305f60a0c0d9829f9c022eb2141c23f04df00845a5423f87420ea41d98701120908ce04383b284530d4469341f38d2a1e7c0e9846283b3124c26e84df156d074e32d80170cee1a843439327091a31042b4959d001a10ea0e4c79b0f9641420bcca0f0f8608040e48a5902f229a444288e9218e19f404084cf281d07261c28a5282f31bd41ad8a5282a3002409f841311d2239446987ef2a5e0832085d369021617446b78a9120fe09bc47381cd284504866d08aa9174635ac64987c1170e07341c7410b80662f32079c0870f9e1b6400b9060816f19d44134087810e02dc4284087810e03cc3e7871b08ba185400b86d3264e275a079c0f3010d02de04380b70d2a04843b180f38c2a1f3c38d845d0cf102de0798079010e32fc15280f326921a5430a80830cf2196405b40f3810e17b4a74869505260a642668659024102de3e782990a2632fa043cdc101061a543e780170bda185c49e88e30e460e9456c858d29d20542008cc9714d201ac57f40098012186c04380111d6e260423992ae810f002430d8087002249a42978ed6810f004400484f129e6186c4c08ee3251a4abc72188f308ca147405b8dee808b35f43ce80448023004470d89810012186c23284350a6a53bc6f78ee31dd612742358ec3044a3ada022c79b0895) (ReplayFast.packedGroup 6 0x43435f920c81cb20ac19e8f7f0fda3454072920d132212a2072c687021a48348d280e520325874756410d8d3a19a400091a50066020435090fd14b21f4c3e58a6508c604345348025068a15d450492fb0c7e544c52b4345a4264e442bd8a62867f4a3c0ee433d867a00040209286867b01840ee433b8dde1cac36187bd038e445219cc203018a273c87443338b523c52022c59d00890c7e10087c30bb223a446994b310261bcc9cd846b25890c763e489e686375744b06430b9ac6135454842fda8ba4544009873b046708cc13542e987d234ac00d91b285c71214a4d85e880a3101c0288c2a85b3001c93142a387ea0f7c2708ccc851f0ad41e2849684b73a14617859518310836a7785f129ed08265aa8d708387185c4c88f150bca13b4691808111f208240e180bb20de1dec2d4843b15a20034a2e82bb15f106f61a282e302d5059e05d8033004a118c1bf955d02b2038c08641598066020423a84c5095231da086c87714b1034e2c78d30800b1f3c3448017267e086c04382a3000a059c2fc865d0e3a49fc12d81bd0512103409583ff05762be4847400585b21a2400b948b0f9e4cfc00287230152158436e8b470e02076c06980cb041a04342778cc102b104363e7933f002e209c1518689043610341ff865b25fa021c1cc873f088a36cc710400585b20a8c344948b099e1f3c99f8087002e086c1bf861709ee1c7c56c95af2bce0a3c37d820d0cb619741ff840d16de1e1c93f82fd021a078c6f982890576009400283990d9e0c6c17485b715250b663e7933f002e1a2410d891c85471a2415180170f9e4cfc30b821b051e0c2c48e824c85470c2ca5686892916133c3e7933f010e19a400b821b0bf217cc2ff865b0cba1c745b7927f1a7e096c16c95f30aea16946e882f5005e0f5c151803306360c74a928d3919050c766568c8509ea32ca151c2f50aea133c15191a505120c4a151c2a326de03648e142a3995a0a8c642431b989e316c0a18c5e86171f3c99f80870d12005c10d81670bf217cc2ff865d0e3a2dbc5a5843b1ba2003c20b81ea837b06f43914167802e086ca4587cf0c2e059a16cc1e3163d0b3e0198c3684a7030c078935f27e9066e295947880f7176c01a819b00f5087e09590ae8297052c3e58bd1002e020434d86750cee087c21882530e0a0d5a10fc21f07560e82157c00b2bfd087e16c814a841b1f3c34d825b0cba0934147414b82961f3c5e880810d36219c48e865d0e3a096a0a5c07911c104fe2cd89f9212103fe20689f101fe00cc64b814b004903fe15493e2800b1c3409f8005081a0ffc07f414b98f62bd4628814f14b503fe2ed8542800b28141bf813f074e03fc10695910102176c149800508ce13bc9f88617029500163e8956b295a143c00282ce841b31ec6478af518a2469c63181ff299a083444287d12ad652b44698c9109e63232106cc930b1e0c6a09fca05074e0abc502809d004a087c106813f0616324c6288c7b06662bd2185d59105b3020400b821a843f266c10f8c62841b0834157c9a9043e323a106c20d12c22bd410fd5910102086e4ee83c8841b1be409f809d004a0eec1d3837f041a21d41b382350bb60a4a106c8d5102e08344d084f102264ac42d486db0a7903fe6558c97191231b457f81ff0bb60a4c11a842900223e9207cc35310ad01f610181fd15e500be04e807d01f200bc07f41c38fa6005c27689e318cd03fe1bf8969080a0fa401991b9236a389c388908f02d6087c18e898c805f070c07c807d08360dfc04e821b055e52d40a29379065625a40178033275e030c267837f052e03fc03084ed05ea2a7cabc932f016205ac40088eb1b1200cc3e383ed21d100be11a928f00fa0dfc0e182af12d200cc9d7841b296a4de4195821b099e027414c8061005e19ec494885f10060ce2157c21b02ee070c20d809d0d2e1a541bf89e1049e005c7948617068d0ab6ac6816a843705dc0e180f900fa106c1bf809d0d3a27841278f290436214c94789690d3a00cc1bf846305b23b2c18f421b8c2e086a10cc39d1aed070e03e8b0c81f303e403e841b06fe02745868e1903864be44398c350616213c30e92870d5a1abc1bc9421001a29ac156905083870dfc03e8b0d01f2106c04e829105323f8c11a832b043200be9d780c300c225a4019869d2baa1a6c2da84cf0f760bd454f80f10ff6200442c88eb110e0b9c2eb829b0aea355453c903b005e513421181c315e1086637282e1289103e603e809d01f21a241bf807d065602743728b0d275e25a41578683083605c433d87ad043221cc61a8cd28433030c1488299046a0184175885f100608642678339816203b210cc69d28e2086417a837901d2028c7c242af80fa027429a86e480fb005c19c807d0bfe0dfc413407d8672005c1bf807d0bf2209a03ec33906fe027439186170dd20dfc19c861701521c043d287cf083601f41579415138e002cadb407d86fe0ce4391807d010e2d1c0f181db0a6a06e203ec3390f9e106c00b837f067618b414c872508a21bf437d807d2be62dba19dc37f0e460dfc04e841b0672213c19d82b32c290cee03e829886730dfc4b143358b3a3c52192c13b03fa01ac19241f583ea0e7487b433180422eb46638538864f0084236432589b214a2182d5ef0b8d04a6094830514950c7e47c8a2c8637282c3bf430f8406))))) (q (q (q (ReplayFast.packedGroup 6 0x215444488ab104a02b401989e907e619c409f859b05ba27343af920702c6184c39684d5106a228424384ac807b00f45b28bcf031e29342708bcf007a2d942c880ad029607ec0cd80ef0ffa207c053819c833700f45b281cd2791063e1fc816a807b063c04e8c3117fa00f40178142807b2ff401e8c30831f1384526418d8f7e4a22053cae9014e2d920c5c06b180d05e618d960b17bd05be232827b2b21059e0e18c6680b3096402c415da0063c148059001201e2c5430592d3253212ca0acc59f13b5055e0198d4e829323e4048413d8f9e578c6bd41318b661032096c6890d0a1a1c5428c4081c7196c33c877303a50166135838080731efc01c874901c601ac2718d3b293e0f8c02c855b118a23ac051837f12d20e4c1ca8c7d004a200463084470e02074406181571872044c34992b7048e0f84535886f06ed038e0ac8a5907e221f202cc4e302ba527a01cc12d0d8e0e740a48257007200cc0968149042a0094100839d0d8e1ef4098846501c60f5c1f88a5909c6527ca578217161204f44728113023a04cc0e580a30dda1e4446c8c7f02ce2cac02c85070eae127c2b14039829204b43de803302f201ac2718d3b00720fc46304149825a0e7436387bd0262119401980e314ca07f40358df71f5a31a4654870b029255740b3c14b00664adc4a484d70061038e09880810e92119409686c701c60aac3e98e99049210341ff922e825b04c409640e380661d2436381670dca038c57c821e82cf1ef42ba85ab0b3a009415c8715190504c60988167295a0204232939d27e1059e0b3816f010200cc52c839507e24c24267948a82df1efc0a58017010200cc3a48d3b293e23c44458ac118c20e9c380816f29161f3c967871d13c20acc127824c82cf052c0198c85072a2b04442881314ca557426590a11952462c634413180660094098816700d608bc1388c8482cf04c4019802514ca1e640acc39514b104c60198025022e0ff43a487d1081a423c0958131022e0ff452c83951e5a1f04444882506c2298c6be823114c104c645d82bf0e921034019802508ca01ac96592b9015e3c1a096c03314ce01ac096802507fa045c09895e309be3284156859b018a1842098c033045e32c2096c03314ce1d240968cb104c6527c478888b1582321a096c46501c70aac68d939c812f00cc52d8c97192a314457a81fd18f615440198af5012e00bcb038c950066324c64b91a704ad025e0198a5b004a07dc64a8c970f7a581c6288af52672085408b82b91926392464882ab0fa6323c5c78d7d043d00f61f8816a806300c40198cb106fe05ac643930901c60fc465a4039821e4bd4630403186fe052c0408033075a091c10882f703d2038c0188cb318b6299457d8c850d8e0fc4560888510d600f418b886f06b200e408b8024807b0df4376830e807300cc0188c5b15f6052c1d680e319663214560888311fa2224401888512360fc453282110182020412382f705ea0dfc0ac855f24ed00c617a837f006604c4018891f124223b444593bf15de5334579403180660dfc098803d004a02040a583ad048e0bdc07182f5042207a404b886f006200e40dd8a5914a615d41f89524807b270c627821515e500e6040814b075a091c17b80e300660dfc17a821103d204c404b886f0f86076c0f180c1006200f405181bb007215d42ab8292812f2cfc1be80dd0dda04f201ec1b703720f5c20283c10aea2cfcaaa80dc8063052c1088247126600ccaf980970e261bb40968031007a0a4a098c7c302960eb407182110182020412382f705ea0dfc0198c8915fe29a497a93bf07ae0ffc47588010262056605180eb00c200e41494131806629a457f81db03c624cc0db81132be63a3437280972af50496499800d1f52199a082d3250e25038e0a580e31a9250449478e3081c7052c1258303048e0702063cc6b000102d65868000812f26e46524059822615d40c78522805702fc1658265005602fc914922d094e408a015d22b29de186c30385db01c602fc05a85190a6e066c847809700b201e412f828d245a408c88691590f2648bc913802b018e083c314842b0d4e1664703883481c71a7405fc0bf2b95034e0df818d0d560092068c68701a502fe05a8475038617b491080bf01a246c2069d079145e37ec231865b07aa1a7c285813081a34434915921b0c4e11940198e1f1baa12a40e290230316034484740bf8bda48840e18475016a4c8c8d88033010212a41938463145d02d65c88479006a4cdc34e409792be1c8c1b84091817e185c2318017016a247478a87b70122052c04b8475076e3cbc02891d0812f024403c847a8123005c30b8463123a02d43db8f150c7e025c2f1809108f637cc93f81670929024600b861708c6247405a87b71e2a025c2f18f29251a18fc04880bf007e11d4a318f151b82038c0668105081a2a4c14f40cd819a0d541944097802e185c79480b516964a3404880bf007e118c09280cd012e11d4a3183291b82546204bcf1508f6056424a4091807e185c00b8ecb1a6e491c75680bb0a6224740418091012e51c4536935d07d246c4914803301a65572156c0af01620092120c001055a090458642ad800202743bd82610ee21d9c3ba8677016e19d401080bb05e602049d78969025602c41a582ac821b2be484440e5813a469a000c001067a3dfc47980e51d5a) (ReplayFast.packedGroup 6 0xd3a048d42b28ed01462c1875a803b007404e801d0aea014474c825a80a315d400e80910b1e036c0288bfb0f82292c1018be3109a03b43c887291f1e3e54278811318422fec52581052bb62b9c442813b26a903b606d80910b1e21345fd87c1081e292c101812701ea04a408295db1112220440188b5038e1bb4080897d027e2f6484a88df093a4fd4076413f8d821f3c34495af056904063e0858f020104a604880db0b1e014409380f5109a2fec3e0840f1496080c01e8a7b124a22040e386f50de62fa49a28c20824f163c4268be317f6292c1018381041212842e4827d14f6110207ac79501b602442c7884d17c62fec525820301ea044e738803c81eb163c525810501e90406253909f02010416002812881eb2fec3e095db1112200c07a8101800a2f6207acbfb11be1a04076cc110b92062c57340db803a036ca56812681b752b41cd4091803a346c5278c2f09c22ffc06d8aeb01222ffa06dc2050f8e1764478888b02962402067c1d1005e426a048c39517c9007606d801d056e15d40488b670b06033c5b0409181b600742cd8585012230aa06dc01d1b622d742cd8c1c8123007415b85750122033e5ab8ac3019e114c06d839516a5036e5108203099e15540898a21066a13ac5ac82d1028e2d6a067c55502262884022803d07460cd45ac82d10642558c0d380cf01e9024600e82b70aea166c52780af17ca2bac5ff85550202293c3f1803d0122305413a8335181502462758452803b15d408281610b2e00744328c1917f6036c52580af0e7202ec07681cb0f062f8c2018091296103b60a58739131e19dc7ff80ed027e038c1c081c50d16509209fc14b0e724724076c6750cee1ddc3e5814b0d2a15dc15a95ef007a0eac07640db87de2f8a048cae70a06308409d803d0122235c40c81f4812313c42819499184100762ba81610b2e16141c4801d01222fd451f8bf11aea011456d8bf704ea2fcc275813e812300740488a45180602bc26f87cd0c62177457081d703b613ac0359367181a11f408180c517761fec45693f526ba036a048c1f9003a1f34022809115ba283457184df015e18c42ee81d703b613ac9b38adf08fa040c062843f096a22dc40280ef26ba12fa048c01d0e721f3431881d72b3a068436d80912bc1068601e83a3024d007660b8c051492137c05787db09d629246028ae500d6303c06282751776307c400888717f2068400e803d0db658aa0d0c3f3179505860828b630aea058478a8b5882c30584561846500fe0b44158812b1e4d05860828b6302c206820d3c1fd007a54dc2758b5a834300f41998b591442137c5618b5702960c320b0c10516c605845ac883903b105865108ac308ca01ac03f80bb0a4e3c32093c3b3000104162ba8591126221a439c8ac3024e159401e896f0bd61e0c4b68a210d8205845a984e10dda0e7408293be824f1ce44b786750f9619dc510814b0a4e02ec27091c90d2a274c17983af12f63ff2067c0cf16b5044e5af804516c104066158045184901361da873b009a1a143d440918dfa0b9201bc037034e06840d78261012207c494781e5051a129408081132936091c24282c9024e139c21b411383620404a5583ac8203069c0d081e5094a06bc1308231006e049ca6d8101130607c404e828d251e02440d8811306fe0be41d695190dca035495d82c9140615b427484c3175e3bfc491423183e207940d3828d251e1214117d49b05f20eb20f2c22f03ca0242110c2f517aa18bc1fd80c3044220044758887291251cc642422fa51e0a4c0f8c2f90765024663c8231251e31e40d782610342069c04881f1012208bc94781a729361212048c1af034e06c463c93a904c20684048422f98f208bc1d641f183e2049a118c22f076502461e187ed013a024434e422f8f9e021c42586990daa1b74079421f84d655e401e42178d96162c0c387910ead08566538000841b063c01982f50bb223a4473891b11fa4c2464489c9291906461eb946d032108066448a5918de27244d641fb87de0fb401241d98b52070c2b2419789c2065a07cc0f924dd074e1f383dc82c717f40b141cd88ea08320e5c6db063900760ff82448033007400c41c58c061422073c5fb01cd07060d58322836f1c8c1a6419d884e0b4a0cdccef0a99065e057819682831e940a0418f8066557204fc51f013d05ce1308a6c82c717c44234159882e0dcc14740edab1a3ff2056c0ad0b9e516c2ba84cf01da04fc2c481d8827f1ce43439425027e005c36b83c6827f1f2c0e9877c81db13842c784dd155902b626e84e10af22a9a053ca0d015e2b0a01ec03d185a029c5b2817518622ba45fe8a4d0406052c5e7867101620fd41c1946f111230a44018fab1dd2133c16680ec814f2f3c0c28a4d17fa00f4616803307e602b40538c31017604fc60d8597031e13b457495671042207440f88d311b2220caed87890f16058c26a8c1303aa308c09d81730a8a30a421e815882c700cc1f982030b2e02b4ab3881f1106576c4118801007a30b40b1903301de304c2cf81cd03a20754614848b1845063e5fe8033027e306c2cb80a71862293401e8c2d1812137c0b18c1309d647220b1c0ad07e600cc01e8c2d17060ce43938c2908fa2fbc2cf9386827f061401980bb014e30c452680ad007a30b4574833300fe0b3478240a7949a080c1c1888311fa)) (q (ReplayFast.packedGroup 6 0x6f4a3695ba81b7005c0688639047658246f886870cba13f443340d1802a2782007c0db01a211d4007405592560062007c0d100aa003c73b8141027608ec08084631375050600b81410a01048e7ce90c1169228941b18b4c81a3005439f400f802a003c06d80d1052e11cc11d40d18d2e11dca7b89d501a1003e06d86970d2a003c280812282770054114400f802a1a5400b87a50e0e164c433865d02760a64007905082771c1c00b859310ce197400a870b08ee37c44f040db80f2036a080d6090d0e151c28080150201049e34b812388ba219a090c291024d041600a89770951037606e80008043041430b801503ba17b423a892b015204846f382e100425122090c01500f20772082c0152b960772080c40d01f300bc00040f3826a04dc3f240b7952229041cf8a16812f354c01980170d12025c5d68015016e4ce400040979aa6001404b40e39a1235041b28d6c81bb0dfc6ac409f813e15a206dc0150455034e388803c819b14d42dd40bf800e4972059c4d518b9024e1cb8b40810f0864589400fa82a003ca0b869702b232fa041c0150c7e008411540759aba2f0202fcd01190d016625480e28057514c20e401580560274b07802b013a3ca448e80b3002e01649478617074a03cc00a808300be1a5c2c68e3080bf0164015809d1e52185c07980172756118c00a8f171a6e247475680930d9e2644a8880370076021c02f83a5251e02cc1d6807508ea0a347d985170a7a4b7c06d83e9017d01d61d68283293607241a18587044e0ba200ac02b013a3ca448e805f0c2e03cc00b83a5251e0054a4593ab28120334ae5828300e9033630b802b013a3ca400b801527561eec07994092916032c48e805f074a19e494780b306fe19a40a480cd239212a4080844f08ea0374141817e819b0b3c58c818f1a560644106875909c229a200ac0cb00560274794891d00be185c0798017074a19e4231928f016601641bf8669099e1a5c2f6845d05260dbca82858d002a0abca918991019a07ac1a1818f1a560fa410083412a4903361bf817d03d603e43a840cba51e0c4a01ccd5300660b3c01c81828167001494786170d1200ac04e805901660eb4a8c8211048e11e40ed81e90196261493f81491d5a0a9c99d40b38d120014128928f00b250e4a8c40778cba0284a8f875c80eb07241a182bb07d2064c52d8a531a8a0c6202fc017289213dca81402b8056016402f80212739017e02f802b00ea1a5c02c928f10ce17b4aff86590526002c5de8005075901d602f869700b24a3c43385ed08ba0dbc149405fa51e00ac78b861700b2572c31f8679101210e479482930d06003ca45952307fe1034371822703260aec529402b820a4a3c05d861706fe00ac267847309da11e431f83ff081a02cc15d8fd5203e3c1c0d490248057041494780bb0c2e016402f829300ea01dc31f928f081a0aec01280170056074c0bd885280bf04140a4928f0176005c02c828d02425024066813b1bae526c1ff820b0326017c15d802514a6283c0a38a68819b01640909409051a04140a490fd08c64a3c05d8617002e18fc7948123019a034c23d9505099205dc25440d3881a034a066c42f1b6614ac066847a8247041448e86170cf218fc090948b28120524231928f017610ec2dd89fd261a002c12e82df099205dc2548916824314b4082d28f0176185c02c837f00421f2c21d890f0afa003403b8293046a041435093470cf6020408982f1038632f4254866502ca0aec3fc83d71ebd041602c928f0c2e008421d80770526005c34a821b13bd02669c39391080502362fd824f02c5017e32e809880bb2f145f88a411816300404689e480b301643e9805f00ba24ac22e8617273a1f6c33c405d80b21f4c34a812101760174082412180b213ac02f812302ea0acc67b41058296048202fc1c300b301640a5805f2391038e0df852480bb01e49c9814b04d601741d4405f87524e4c03c8105028601640a5811301c601761b7836908ba219c152805f013a140402e8b1501f2553a0a1c26b020904862939006820b04140a5801d23a1044e34a91c8820b041402c814b01c60ecc1d4871d10cd041602c814b01c647243b386770cea005c34a814312a1038e34b91c881a301541ec405981a2016426783810d0e24ac04e948b08c61d741b6845f076103460828121099e01e42a94059820a048402c8617099e038c08980bb02964c8c23280d10f3e1a1c29684a907021dec13582fd1e82206c0b0815c81a3133c49585010819016609080bb020a185c99184cf002e01640c58475006a21ec6f380d1057612a202cc6870d0a12a402c88610575062e05d84cf0316052c350826b0f96149c1ba8ffe8317048408284cf15ad04162679411127a118c264810482ef0aec9ae81e303b606e420641058c2e12a431f810482c312642519187057a447a090d45b099e1a1c090414787fa428a0a1c6770cea0c12037c1d1132901b6599814300de01b450c4143948a01ac570413f94ee0002090d48b076502ce1568121016634b2090ca291462050c519410b93e2095409095c1021624dc5cb413b8aee1032094c03322da402416091b2824f052c10f41138eee19e432b877708122e3a082d393062502b66d083a3127202b413b40db82ee036a080c5f30bfe196c68240f5842a1c8c01e40ed90c6480206dc3d31756) (q (ReplayFast.packedGroup 6 0x14404b805514ee4b8a02ac701065a025c97140518bb6003e07f88490042025c028800f0d3a4cfc26787d302160084028933f0fa6003c07f8055015a0084028933f0fa61a7426780ff00aa212404b80590472367a02cc02100a24cfc3e9879b0f761a7426780ff00aa212404b8059040610944428871011603040e892a5042208d4a4782391a8d022e02a802100a24cfc3dd80ff1092025c10184251112200c34e84cf01e20184a8c40518246014202ccaa915061d243638223011a1f9c2a78aa480a303fc0728051020a3252028c0210162022c02a80a107ae02642e7817501c601643e2805102da2bd2028c0e501fe015442480a107ae050404c80b10fa6220c47e810518a20f4402840e58132046c05840518d8e0144ab588411b21038e07f805515562a0c50b8aad07a20442058c0a107ae03fc02a80b115562aa497a8a16816303fc02a80a107ae02c466d8cd925ea2c12058c0ff00aa212405080e307ae0504444880301624252071c3d712ad026605080c9099e03fc02a88490042025c206840305521f2c04c83cb01c624dc2ba8131043a077c263409980aa1034201873b055203fc42483d70282222445a80210116047c0778aab14de28ac55087c5163a4fd4553847d0b3e0262059c283053102860728021024e40ec07f8055109205044418855024e48ac05080a305364e1479280ed05b6182407480bb027602ca074c29b01fe015442481411102216444488032456028c12f80970406050c06180e902520b9a0a1cf25270a028c07f80551092008404b81430182016404587a119b2133c05d893702760a720a1c05501fe336c3e28849012e048c2e540ed81fe212407681268283025c20f841d04062aaa093c0a1014603fc02a8a5b192a30ec3e28123213d03968d3809d062102860a080e500aa008405082c314b6080c07f8849012e3254a39888110b230ec061825f2456443430681271ab620dc94886470d22188c17540a18142050618882a9024d04ee010878303661732050c09d234e028404b81270276127c8d6413b8042025c8db4129a99e1e8a093c0971ffd03be04b820300b2172c07787c510022e944439580823f025c52d8c9500b20c1a08dc0210fa64cfc04580ff00aa212404b8175155a325c6d18d8f00b21f1405884d50b9502b604b8da3015a2ce2071c097032901565488055010707f4591405581fe020c08d86e51aca0084071808b1ac619fc6848d6f1522025c2ca80551ad2049c5cb89f1015e047c06341278b42476a02ac0e300421f4c99f8cc501162a4402a80b118f5046e041802101c61f4c99f8cc5082a022c6b186811a1203fc6b68d6f0192133c08d8d691362346c5cb411b952227b44f580451646046c6b340e38106038c07f867f012e032433188491ad62a44102867f1ada133c1de8d671a1235bc09391a72aaa35b2093c57502be33fa071c0ff010619fc6848d6f1ada2a4442480211aa233f439880e31ad6269c1028d650192575426788a5077a2e5c6b38f9519fe4c0498540e3810600843e9933f198a022c6b1868101fe03242da8b23099e358c6b78d5101c610446848d6d152227b44f5811b1ace3ecc2de9265163502ce52d86711559020e07f8a91001e33143e5809718f602cc6b583cb0106049c0e740b395222c8c0fe800f0042022c63d817512ca358c5488cc50042025c02a80b31ad21fec42e859f0ab2216410e815703be3542093c09d12c903fe01087cf01fe35ea08fc7fd023e54ca091c4cf019103fe00b80210f9e03fc84c82a101fd04862d485b281ff03fc55c87cf00421d12089c021296903fea5680fe82232a8c68d8aa8820b19c4010809723a904060108bac81db008494782d481b713bc06440d1819213b403d40c980421a72063c0af016502365558a8315522ab455183f1040e162c95a400f801e3522041c00f099e4a9c3a040559ac6025c185909726be02ca010c083001e015400a81c3011a12a49478ab300660084abc408d80aa133c00b801509a5020e02a84cf0119003e02a84cf001e020c0638055099e586c49587d308ba0054064824110cd031ea2d8054811b003c041c687145e1a843e5846280ab005402a88510106185402a808d0cea26648e4408d971e020e00a872300aa430494791c9024200cc0a58b1915fa091c06340558bda015203bc0f90175016606180c519a9003e00781cd00ab005419f400f80ee070c0078017002a2afc22a844f00aa19dc33a84fd0b262664089809d095219948d883ed07e62e3202ac015157e003c794805511de01645688b4b0379016600a80f880ab01dc2278015157e070c00780550c5a2e3c02c81b7020a2aca02cc077002a185c23b91050741015613f808d00ee3ca430b808300b211cc0688055085e0d52068c00f002a01dc0e1844f0456115430b817308e6036c0768abf059e034422b8329251e0a5206dc3491f3a12a4151866481a3048c4af8ab280b3003c03b86170106113c04681c30b6e178c23980bb02520162046c07708aa005400b850304fe185c04186790cb615cc0f081e3033632fa03bc0150192005406d837b0d0e02347f7870b00ee1b44093408d8476034203bc01501b60dec4a48077001e005c04692bb258e044435e81010c0a196c3ae81e30e860cba080c0150d0e1a843e5892b028a252403b90fd04d2186430a8ba92572) (ReplayFast.packedGroup 6 0x2c46898a811a2e01bc34486871a16136c83f88a50caa239467d847d11b200f42dd938713e9041e08380b18162059c68440b19502578c68580c5161e07f403584d9021602c401789891a1e119407f96291a863a62058d5e31a162a0426c80b11a1a042c0848d170b2a2c3c03580c517122c9c1ff8e048217578c6858a8109b202c458780c50fa6111c3fd88ad01ca039c65c8a07212e11f4688954b171204ac59380af02163ed2058d5e31a162a0426c80c5161e02c422383250ff6343c46c8d1b008a2e244fa80a1020102c63e980ff0226022405b871f0d0602c2085c185017503ae04e8d1681572a0426d80191a15029642d8d1301c618ec4de89c115022c3c035949f11d223ac40988010186061406780eb014a02ac0179445026e04d49208e8c819f038c5408b0f00d6033c061ca8117124d44061819682130c04080410788ca12c406d40e38f861efc0b580691a2d00a601485cf014a13bc92087d909624d046b0846f1122189422640c38b9e2a045c4814d018a342c00c856710b616442e988eb1002334401fc033189d005e1da80c2802b0e540c280150212043200ac1850042005c206823f0a7606140108017072a07e43e8803f002a1c8a01fc117030a07ec2ba859d007e066440f888301de107201fccaf029e298a00ac185002a042400b87d1022e07ec2d1837f01de10744448825007e042c2c28198807f061400a8109002e103411f82bf020e00fcad780e282170614206801509a232ba00bc7d1002e0482084c7d1030a0054095823f081a005c2d9857501de06140fd822d12f2031e0128597029a0dfc08c81090f9603bc06394830839031e01281190b2e296454795671042208c4098801018e4dfc63e806b003231ea084c0250232165c0a6837f02122a3c6449567142220844118c85102620043e992ff190203bc52c80c726fe31f403581d518f504260128597029a0dfc0859567103e220c210841d0212267a085c02506fe0ab4ae48a688213020403740178da61b640108016818f07dc063409f8a3e027a056c021015900de01b8ecc820b00846a440ff80420aaa078c0210bd503be01086cc8143008405040eda842039a074c0210d35039e010933e81cb0084aea40b780422762059c14b13e5025e1eb83ea811717d4072403d8f9e008417f401989d20322001c0150006006417c82aa80330be41d9800301760be4064803d251e036c04b80152baa02740d181b5006e06ac1d680190166526c06a84c10ae2130c77f801b298205fa01ec04f251e07c406484e905f202ec1d6951929360702007c03d00a20eba001cfc70006003c027c4790191003e0f880bb035600ec136949b1d5a0a4c05d81ab04da491ca8881a3094a02740da8037002a003c09295d508320972007c6891f25000e00180bb013a0dfc2ed8019001e013c06484cf04f20d72027c0bb0356068c0da89b51dc1000e05d81b5006e00ec0d181ab08ca3b8495794c10a7a17c400195910033013c9734003800621b42a38549003202da00bc0170115039600b80e681c7005c0c040c3802e2a7205bc017048502c600b824c815b005c3b640a1802e524a04cc0172929021e5898395010d02464c584a713fd02364148b2e81171f3c3b64089804216d2041cf5d00f501fe7ff8779201d01be01093f080db008417d4069802e00841e4405da8f205ba02cc0212baa08ca02ac0211af5013617a804c8073008404080311a56063c5d68038809b18bc5ea846907ca0154084403d807a0134064805109d6358c5f88a91164601a40628097010603c43fd885904d6025c010823526b23694662404d80b200f4591803d009a2a440418d6b00a22fc404b8069013a35bc3df911d1ace0174078880111d6175c2a08cff268a359202ec0971522020c0288bf100d201546b680c3000a331202ad3bf11d62004048404d807a2e5c548805117e2025c591806919a200f45918b97152201445f887ff1026056c684403d80a2025c02a803d06fe01740a6804d180e2aa459a8ba300d2022c4008887083a0fbc690404d80ba053401e837f00a2025c06484eb00da01340378801110e27c420e406f812e01fc04492bd1739013603680c909d601740a6803d06fe014404b806f0e020234026841d1112200c03fc07f012e3342026c02107ae0134638408d829a014404b802101122e745c592bd1002221c20e83d7009a079a037c051076600f2036c0c909d61f4c02e814d007a28ac550837f012e2a0c1f7841d1102216404c405d80a2015402e8c0715522cd4034803d06fe025c1d9809d1b4241f4061800519b1017601e8051076600f41bf80a1019205d4275805d16722c443e083f101190176a56820302ea03242758051012e01743c687c11816363c6928d9500d2031408e92bd0ffe1fec40988ad02aa4bfc25c8133066e366a02ec20302ea03242758051012e1094442881300da02b408e805d00de4e52056c09702f24f7468c406d812e01b49ee8d8a814305d455687c1007a0dfc04b8a1703fe10944408859019213ac55087d301330144520809700424cfc13590e514dd022e04b8cd1174501fe04b80c7166201a4600403d807a0144386813e807b014401e80b7000100f6028809700fe022c01e8099166d022e04580a881330e7c99e408d9662459457a408b80a21c0409f405980a20dfc7e48a7680ab)))) (q (q (ReplayFast.packedGroup 6 0x1400194f30aea0dfc010928f06a2234481d8d26801702ec002c00d001603b4002803880230c5481b400da51e002c0028f9900161a24064828b08f250e2005c021002a475400a90070016005424f91c280170054010800b001a571480391d5094e4742006c015019208943d9800d00160a24008959100a20064081800904be00848038f71237a47548b584bd239e008c30480850c8e084c47f400b8192004400a82252b22014400c8293001a002c08980e5004e03a404f835f1882004c6e9803d013a007a013c0c900220054112959100a200643e5801f88fa00341bf80150022002c06484cf00420a4c5d98235008e0feca938c7d0472327a00bc9fd27220232006c01700321194006801105320a5c00a800b02260394004825f004202a430f8ad10a32007cabc85e7120623ec01a802f004e1d243e581ed01e201b416b86a507ae116c93c8acf00fe02bc50f4035a3523ff424f91a0804f2ee48e2934d08b6287c5a48acf169a338ca28401f80220a645688041001a005400580e500424a3429787f508b647142b5833101fa00bc013401780222812006c0110532176c0088299052e044c0728019001a1f2c1af851515a21f2c010801713cd0036005800d0f9e1eec00c847d006a0002006c01100160a5c14c80e5003203a46208013177a032400c80e91882026c009800d0226027c28a861f15a202b44938e9f0fea022c105801e807b0eb410580d4806b0cac9d78a9f0cda00d200ad28f002900967e182c521590056064801508e600f47d9802502e20404267801100160a641bf82f500662c640c782cf1a5601249b6804514d1012664486c700bd0116019830926da312201ec015004a00e61d680b4804f15d4048898b093a482a012c269004d00560088a05001600b2008c00b019211e403d802d019211e403d837f2872014c041827f0016401c02880c9099e002412f802118ea475487084bd0c12356c41b92910c8a1c34026400b804a1f4c077816700a20324af184cf0042176c00580631aaa0dfc5cc8015007229a4651801115fe07f422382531002322423f8887195e025c20e403982ce014406495e30112028402e4015abc6009406481670bb600840058d551732018c3e980ef00a2022433d84cf001200e452e8a0f14b2251c4a5837f082a097c0ff87c1002a109453388851112220431e86410676204c45a88591cf612dc175846b090204bc025882e80731d24af180250192059c2ed8021001635545cc806306fe1f4c0778051011219ec07284cf001201f401e804515e600e483e842508d6521a022c37f173200f403e806b064a094c83e8c8108fa036404b954b008a031c63f403d98fa2bdc035803c804b1f4c077816700a20324af184cf004200942ed800b00c635541bf8c3d14a22bb4062806b20fa30e2012c7d301de059c02880c92bc6133c01085db00c60dfc0058d55187a29445768c49018a111c04e80691002009461c8c47110e023a005c1672bc61f4c077805101120084538800b0fda0bb4ac84043899e028c11e82f9060e332c2e5400b8016004c133401583fe0dfc1d38a5514a604e400a802502ea52b4534883314bd00f683e8761194601a465040398f822bfa01ac0871626024c592402d8192133c040806f0071009e05b803d000a01bc064847915a24b34149861b1895002600480a300cd002601a80190042002401980ab0206001c8ee4009a07200d400c80210012040c05f40098162129c92c80b1008602c40648007006a1194052837f04be109c23c928f005a495c77391291f4a4634a1b820f004e3b040248653010a20d441e87df00e61f540b480f301be035c07d8008806b014401a80c90162001c1129591014a0324267808100de022401c40358162014405280c9022602f406d80550f760a3435b84cf06fe474c00384bb006a01843f682f5013211c444f889d103223ac2ec87d7273617dc55d40bda3a6032407f8089127e4b3201fcd43298200fa058c02124b9029694780a5053102ae010897e814b013c03d4067804240e492e8ecf000d018e0688298807f001c81c82d9093a492a014c9bd13822a040108b0f03fa02c4689803f030a531406480631a16006468480e3014a01aca4f80cf0b123fdc47488eb1136246c4008447021204f40178d1702d652bc84d831f022a04dc01440638162531401f8d1315022c3c0fe8021137a12c406280630f9e02ac68b858f031a239447888ad005e039407480e70cf632e45038f9b2b0611f42418d11017a030c033826919e207cc0a894e301ee067405f40c38162344ca6280ab1a2e163c5408b0f03fa031403187cf01d219ec7cd843d007e00bc3df938f223a534467840bd95022c3c0fe80b1298a344c0558d17031a23ac40080c517ba052ca0640ab813a00fa031c03f01d62a0458780b11a2653140b593bf11ca236401f818500c600bc07280bd1a1e3e54688800108fe1574aa683ac80c72a0458780ab00c602c468994c502d6041c01f8185137a2704686802f0b1e03140fe80bd030e085c3ca86f10dde19ac33782731f3502ae0588d13161e53140b584b101b62a04064803f030a043c678809d005e345c05e8e171a1d00fe0588d13161e2a04085816b0f8600fc684806b018500fe0588d13021605ac5c48b0f150200640558d0b277e23ac0578801007e5282085c0691712) (ReplayFast.packedGroup 4 0x1a24096801504d606440388bbf178e2f0c03e8b99005612da009c0030042040c0a5800f08fa0ecc1d487cf0e02147c248801301364d7400a80c900b2133c0388bc70a4e006c5e1401780060ecc3e78016803707ec19c401797360eca00acaef1866314c529807503fa1354129400f8192003c00580ca801f040c00694f9000608ac0068019099e00cc010813d2b22003a006c00300f1002e03b82f90009002600d9258800b0ecc001c00b01f24a3c0018005001a4f2a001c00501760324002847309da00540108003001a08f40728009003e00eca26850d002e006a00fc005002a0a4c02b857500060324276801906fe0be405184cf0042007c29f81a501820bbc073824720761eec01882c703de010c642401f800a0054117400d800a003401b8005001a03e47664015809e0052006c0c9001a11e4006801584ca0012006c00505f2003407f8015005a281200ac005007603240898473251e02ec00a852b035a152c17180b8802b001401d928f289a02ec00680e52722005200dd2371f4606a48934015800a0a64001837f05f205c407480ff047a546414189f724ea02541b580290036067c02d400d81920034502928f04dd003600280bb001a4a3c00280031d3206ec064800500060dfc17c80a3099e0084468903b26ba0882006c00b0b56)) (q (ReplayFast.packedGroup 3 0x127c782400180020324007800d000a001c004828700264a340018021001600940a98a0d09da2b9c00e8019099e26cc01780a7019a041405940078012001400580030042001c81c91dd05020384038400f8012001400782870006007400580210026350c00840138016000c01080650e46034a007c5db001a00140058003004200fc0039133046e03d2004c005001a002c0108284800b004c00c800d001e000c2ed8017003a032425d80090026006400180051a86037200bc0130032176c0c4800580261a1c0378004802b052c00e95ac8027000c1d080c9099e0394009809d00060084081814b06fe003c23e80170cf6) (q (ReplayFast.packedGroup 1 0x3242678003264600140b3800704f2000c000837f0029001e00193230042002c63a400580064c8c005802118ea000c0a58005001600843158f771ed6) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32147 : (runProg 6 (evenMask 217) (s32147,get4 s32147 0) p32147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h44 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h120
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R Z6950 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z4694,(R (R Z7638 u44 44) u108 108),(R u15 Z765 15)⟩,⟨Z1536,Z5269,Z1536,Z1536⟩,⟨(R u113 Z2536 113),Z6034,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3614,Z7105,(R (R Z193 u72 72) u76 76)⟩,⟨Z987,(R (R (R Z4815 u72 72) u90 90) u96 96),Z987,Z987⟩,⟨(R u38 Z1874 38),(R (R Z5367 u86 86) u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2826 63),(R Z6375 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R (R Z7233 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1184,(R (R Z4952 u76 76) u90 90),Z1184,Z1184⟩,⟨Z2109,(R Z5527 u90 90),Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z6714,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4186,(R (R Z7439 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1395,(R Z5087 u86 86),Z1395,Z1395⟩,⟨Z2355,(R Z5743 u96 96),Z2355,Z2355⟩,⟨Z3226,Z6825,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z6985,Z35⟩,⟨Z875,(R Z4751 u72 72),(R (R Z7713 u44 44) u108 108),Z875⟩,⟨Z1629,Z5299,Z1629,Z1629⟩,⟨Z2594,(R Z6090 u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3661,Z7151,(R u65 Z239 65)⟩,⟨Z1038,(R Z4860 u72 72),Z1038,Z1038⟩,⟨(R u38 Z1938 38),(R Z5395 u86 86),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R Z6474 u44 44) u108 108),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨Z483,Z3864,Z7274,Z483⟩,⟨Z1260,(R Z5001 u76 76),Z1260,Z1260⟩,⟨Z2155,(R Z5547 u90 90),Z2155,Z2155⟩,⟨(R Z3119 u116 116),Z6737,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z702,(R (R Z4270 u86 86) u96 96),(R Z7504 u88 88),Z702⟩,⟨Z1412,Z5152,Z1412,Z1412⟩,⟨Z2378,Z5785,Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3498,Z7033,(R u98 (R u65 Z71 65) 98)⟩,⟨Z936,(R Z4774 u72 72),(R (R Z7808 u44 44) u108 108),Z936⟩,⟨Z1772,(R Z5321 u86 86),Z1772,Z1772⟩,⟨Z2661,(R (R Z6150 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z300,Z3701,(R Z7185 u116 116),Z300⟩,⟨Z1084,(R Z4899 u72 72),Z1084,Z1084⟩,⟨Z2009,(R Z5429 u90 90),Z2009,Z2009⟩,⟨Z2965,(R (R Z6610 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3974 u72 72) u76 76),(R Z7313 u88 88),(R u79 Z550 79)⟩,⟨Z1297,(R Z5034 u76 76),Z1297,Z1297⟩,⟨(R Z2210 u44 44),(R Z5598 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3164 127),(R Z6761 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z723,(R (R Z4379 u90 90) u96 96),(R Z7539 u88 88),Z723⟩,⟨Z1478,(R (R Z5194 u86 86) u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5859,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z6894,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7071,Z141⟩,⟨Z971,(R (R Z4793 u72 72) u86 86),(R (R Z7848 u44 44) u108 108),Z971⟩,⟨(R Z1815 u97 97),(R (R Z5341 u86 86) u96 96),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2739 113),(R (R Z6216 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z365,Z3741,(R (R (R Z7210 u44 44) u88 88) u108 108),Z365⟩,⟨Z1130,(R Z4930 u76 76),Z1130,Z1130⟩,⟨(R u38 Z2045 38),Z5484,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3012,(R (R Z6674 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z618,(R (R Z4058 u76 76) u86 86),(R (R (R Z7389 u44 44) u108 108) u116 116),Z618⟩,⟨Z1355,Z5068,Z1355,Z1355⟩,⟨Z2318,Z5704,Z2318,Z2318⟩,⟨Z3203,Z6791,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z747 79),Z4490,(R Z7566 u88 88),(R u79 Z747 79)⟩,⟨Z1505,(R Z5228 u90 90),Z1505,Z1505⟩,⟨(R Z2503 u108 108),Z5978,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3323,Z6915,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z6955 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z4730,Z7663,(R u79 Z788 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5275,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),Z6043,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,(R (R Z7113 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z998,(R (R Z4824 u72 72) u90 90),Z998,Z998⟩,⟨Z1911,(R (R Z5372 u86 86) u96 96),Z1911,Z1911⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7240,(R u65 Z446 65)⟩,⟨Z1190,(R Z4962 u76 76),Z1190,Z1190⟩,⟨Z2115,(R (R Z5532 u90 90) u96 96),Z2115,Z2115⟩,⟨(R u127 Z3062 127),Z6722,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z677,Z4206,Z7470,Z677⟩,⟨Z1400,(R (R Z5104 u90 90) u96 96),Z1400,Z1400⟩,⟨(R u38 Z2359 38),(R Z5752 u96 96),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3232 63),Z6832,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z6991,(R u1 Z40 1)⟩,⟨Z887,(R (R Z4757 u72 72) u96 96),(R (R Z7723 u44 44) u108 108),Z887⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5305,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6103,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3675,Z7157,(R u38 Z256 38)⟩,⟨(R Z1070 u86 86),(R Z4864 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z5404 u86 86),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u49 Z2921 49),(R (R Z6515 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3874,(R (R (R Z7284 u44 44) u108 108) u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),(R (R Z5007 u76 76) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5564 u90 90),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3124,(R Z6745 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z709,(R Z4290 u86 86),(R Z7510 u88 88),Z709⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5166,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2386,Z5823,Z2386,Z2386⟩,⟨(R u127 Z3255 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3517,Z7040,(R u1 Z92 1)⟩,⟨Z949,(R Z4779 u72 72),Z7813,Z949⟩,⟨Z1788,(R Z5326 u86 86),Z1788,Z1788⟩,⟨Z2671,(R Z6158 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z320 15),Z3708,Z7190,(R u15 Z320 15)⟩,⟨Z1088,(R Z4911 u76 76),Z1088,Z1088⟩,⟨Z2027,(R Z5457 u96 96),Z2027,Z2027⟩,⟨Z2981,(R Z6619 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3986 u72 72) u86 86),(R Z7319 u88 88),(R u79 Z557 79)⟩,⟨Z1301,(R Z5052 u76 76),Z1301,Z1301⟩,⟨Z2230,Z5628,Z2230,Z2230⟩,⟨Z3177,(R Z6765 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R Z4402 u90 90),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u15 Z730 15)⟩,⟨Z1482,(R Z5201 u86 86),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5883,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z6900,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z158,Z3561,(R Z7083 u88 88),Z158⟩,⟨Z975,(R (R Z4798 u72 72) u86 86),Z975,Z975⟩,⟨Z1825,(R Z5348 u86 86),Z1825,Z1825⟩,⟨Z2753,(R (R Z6274 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z374,Z3760,Z7215,Z374⟩,⟨Z1153,(R Z4935 u76 76),Z1153,Z1153⟩,⟨(R u120 Z2062 120),Z5490,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3016 u90 90),(R (R (R Z6678 u44 44) u108 108) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4106 u76 76),(R Z7404 u88 88),(R u15 Z630 15)⟩,⟨Z1369,(R Z5073 u86 86),Z1369,Z1369⟩,⟨Z2341,(R Z5712 u96 96),Z2341,Z2341⟩,⟨Z3212,(R Z6795 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z751 79),Z4510,Z7580,(R u79 Z751 79)⟩,⟨Z1509,Z5243,Z1509,Z1509⟩,⟨(R u49 Z2511 49),Z5998,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z6932 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z6960,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4736 u72 72) u76 76),(R (R Z7673 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5288,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6067,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7126,(R u65 Z221 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4849 u72 72) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5377 u86 86),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2850 127),(R Z6400 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3847,Z7246,(R u65 Z452 65)⟩,⟨Z1199,(R (R Z4969 u76 76) u90 90),Z1199,Z1199⟩,⟨(R Z2131 u97 97),(R (R Z5537 u90 90) u96 96),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3086,(R Z6728 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z690,Z4246,(R (R Z7482 u44 44) u108 108),Z690⟩,⟨Z1404,(R Z5113 u90 90),Z1404,Z1404⟩,⟨(R u38 Z2363 38),Z5769,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3237 63),Z6848,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R (R Z7017 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z914 u90 90),(R Z4764 u72 72),Z7729,(R Z914 u90 90)⟩,⟨(R u98 Z1754 98),Z5312,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2632 113),Z6118,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3683,(R Z7171 u116 116),(R u38 Z263 38)⟩,⟨Z1075,(R Z4879 u72 72),Z1075,Z1075⟩,⟨Z1977,(R Z5413 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3879,Z7289,(R (R Z511 u76 76) u90 90)⟩,⟨Z1287,(R Z5013 u76 76),Z1287,Z1287⟩,⟨(R u98 Z2171 98),(R Z5571 u90 90),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u63 Z3128 63),Z6749,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,(R Z4310 u86 86),(R (R (R Z7517 u44 44) u88 88) u108 108),Z715⟩,⟨(R (R Z1445 u76 76) u96 96),Z5177,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2395 u102 102),Z5831,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3259 127),Z6884,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,Z7045,(R u65 Z116 65)⟩,⟨Z960,(R (R Z4784 u72 72) u86 86),(R (R Z7825 u44 44) u108 108),Z960⟩,⟨Z1797,(R (R Z5330 u86 86) u90 90),Z1797,Z1797⟩,⟨(R u49 Z2706 49),Z6175,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3718,(R (R Z7197 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1092,(R Z4920 u76 76),Z1092,Z1092⟩,⟨(R u38 Z2031 38),(R Z5462 u96 96),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2990,(R (R Z6636 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z576,(R Z4002 u72 72),(R (R Z7338 u44 44) u108 108),Z576⟩,⟨Z1305,Z5058,Z1305,Z1305⟩,⟨(R Z2240 u108 108),(R Z5653 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3195,(R Z6779 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z735 15),(R Z4415 u90 90),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u15 Z735 15)⟩,⟨Z1496,(R Z5211 u96 96),Z1496,Z1496⟩,⟨(R Z2475 u44 44),Z5958,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3296 127),Z6904,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z164,Z3575,(R Z7091 u88 88),Z164⟩,⟨Z979,(R Z4805 u72 72),Z979,Z979⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5353 u86 86),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u38 Z2773 38),Z6307,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z378,Z3764,Z7220,Z378⟩,⟨Z1168,(R (R Z4940 u76 76) u86 86),Z1168,Z1168⟩,⟨Z2083,(R (R Z5510 u90 90) u96 96),Z2083,Z2083⟩,⟨(R u63 Z3023 63),(R (R Z6683 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z643,(R Z4125 u86 86),(R Z7409 u88 88),Z643⟩,⟨Z1381,(R (R Z5077 u86 86) u96 96),Z1381,Z1381⟩,⟨Z2345,(R Z5726 u96 96),Z2345,Z2345⟩,⟨Z3217,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z757 79),(R Z4530 u96 96),Z7587,(R u79 Z757 79)⟩,⟨Z1513,(R Z5258 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2525 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3345,Z6939,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R (R Z6977 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4744 u72 72) u76 76),(R (R Z7681 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5294,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7143,(R u65 Z232 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z4854 u72 72) u96 96),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1928 38),(R Z5390 u86 86),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z6431 u44 44) u108 108),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z472,Z3858,Z7263,Z472⟩,⟨Z1236,(R (R Z4980 u76 76) u96 96),Z1236,Z1236⟩,⟨Z2136,(R Z5543 u90 90),Z2136,Z2136⟩,⟨(R Z3097 u44 44),Z6733,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z694,(R (R Z4259 u86 86) u90 90),(R Z7492 u88 88),Z694⟩,⟨Z1408,(R Z5141 u96 96),Z1408,Z1408⟩,⟨Z2367,Z5775,Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R Z6860 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R (R (R Z7028 u44 44) u108 108) u116 116),(R u65 Z67 65)⟩,⟨Z924,(R (R Z4770 u72 72) u90 90),(R (R (R Z7788 u44 44) u108 108) u116 116),Z924⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z5316 u86 86) u96 96),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u113 Z2636 113),Z6138,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3690,Z7176,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1080,(R Z4889 u72 72),Z1080,Z1080⟩,⟨Z2002,(R (R Z5420 u90 90) u96 96),Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3884,Z7296,(R u15 Z518 15)⟩,⟨Z1293,(R Z5020 u76 76),Z1293,Z1293⟩,⟨Z2181,(R Z5580 u90 90),Z2181,Z2181⟩,⟨(R u127 Z3153 127),Z6753,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,(R Z4370 u90 90),(R Z7521 u88 88),Z719⟩,⟨Z1464,Z5188,Z1464,Z1464⟩,⟨(R Z2399 u102 102),Z5846,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3263 127),Z6889,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7051,(R u65 Z127 65)⟩,⟨Z966,(R (R (R Z4788 u72 72) u86 86) u96 96),(R (R (R Z7843 u44 44) u108 108) u116 116),Z966⟩,⟨Z1808,(R (R Z5335 u86 86) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6203,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z356,Z3733,(R Z7202 u88 88),Z356⟩,⟨Z1096,(R Z4924 u76 76),Z1096,Z1096⟩,⟨Z2037,Z5469,Z2037,Z2037⟩,⟨Z3002,(R (R Z6656 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z588 u44 44),(R Z4030 u72 72),(R (R Z7348 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1311,Z5063,Z1311,Z1311⟩,⟨Z2303,(R Z5659 u96 96),Z2303,Z2303⟩,⟨Z3199,Z6785,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),Z4454,(R Z7562 u88 88),(R u79 Z743 79)⟩,⟨Z1501,Z5218,Z1501,Z1501⟩,⟨(R Z2479 u44 44),Z5970,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3319,Z6910,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3589,Z7098,(R (R Z188 u72 72) u76 76)⟩,⟨Z983,(R Z4809 u72 72),Z983,Z983⟩,⟨(R u98 Z1857 98),(R Z5362 u86 86),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6332 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3771,Z7226,(R u1 Z414 1)⟩,⟨(R Z1179 u88 88),(R (R Z4945 u76 76) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2104,(R Z5520 u90 90),Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R (R Z6688 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,Z7423,(R u79 Z648 79)⟩,⟨Z1390,(R Z5082 u86 86),Z1390,Z1390⟩,⟨(R u38 Z2350 38),(R Z5731 u96 96),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3222,(R Z6805 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z761 15),(R Z4550 u96 96),(R (R Z7626 u44 44) u108 108),(R u15 Z761 15)⟩,⟨Z1517,(R Z5263 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2530 113),Z6026,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6945,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3397,(R Z6951 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z766 15),Z4706,Z7642,(R u15 Z766 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5270,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6035,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z194,Z3615,Z7106,Z194⟩,⟨Z988,(R (R Z4816 u72 72) u90 90),Z988,Z988⟩,⟨(R u38 Z1875 38),(R (R Z5368 u86 86) u96 96),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6380 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3797,(R Z7235 u116 116),(R u65 Z437 65)⟩,⟨Z1185,(R (R Z4955 u76 76) u96 96),Z1185,Z1185⟩,⟨Z2110,(R Z5528 u90 90),Z2110,Z2110⟩,⟨(R u127 Z3056 127),Z6716,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4190 u86 86),Z7442,(R u79 Z660 79)⟩,⟨Z1397,(R Z5091 u96 96),Z1397,Z1397⟩,⟨(R u38 Z2356 38),(R Z5746 u96 96),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3227,(R Z6826 u116 116),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R (R Z6987 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z877,(R (R Z4752 u72 72) u86 86),Z7714,Z877⟩,⟨Z1630,Z5301,Z1630,Z1630⟩,⟨(R u49 Z2595 49),(R Z6091 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z247,Z3665,(R (R Z7153 u44 44) u108 108),Z247⟩,⟨Z1046,(R Z4861 u72 72),Z1046,Z1046⟩,⟨(R u38 Z1939 38),(R Z5396 u86 86),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R (R Z6475 u44 44) u108 108),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨Z484,Z3866,Z7276,Z484⟩,⟨Z1273,(R (R Z5002 u76 76) u96 96),Z1273,Z1273⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5549 u90 90),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6739,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z705,(R (R Z4271 u86 86) u96 96),(R Z7505 u88 88),Z705⟩,⟨Z1413,Z5153,Z1413,Z1413⟩,⟨Z2380,Z5788,Z2380,Z2380⟩,⟨(R u127 Z3252 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R Z7034 u116 116),Z88⟩,⟨Z940,(R Z4776 u72 72),(R (R (R Z7809 u44 44) u108 108) u116 116),Z940⟩,⟨Z1785,(R Z5322 u86 86),Z1785,Z1785⟩,⟨Z2667,(R (R Z6151 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u15 Z308 15),Z3703,Z7186,(R u15 Z308 15)⟩,⟨Z1085,(R Z4904 u76 76),Z1085,Z1085⟩,⟨Z2010,(R Z5430 u90 90),Z2010,Z2010⟩,⟨Z2966,(R (R Z6611 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),(R Z3978 u72 72),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1298,(R Z5038 u76 76),Z1298,Z1298⟩,⟨(R Z2212 u44 44),(R Z5604 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),Z6762,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4382 u90 90),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u15 Z726 15)⟩,⟨Z1479,(R (R Z5197 u86 86) u96 96),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5864,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z6896 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z146,Z3550,(R (R Z7077 u44 44) u108 108),Z146⟩,⟨Z972,(R (R Z4794 u72 72) u86 86),(R Z7849 u116 116),Z972⟩,⟨(R Z1817 u97 97),(R Z5342 u86 86),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2743 113),Z6219,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z366,Z3756,(R (R Z7212 u88 88) u116 116),Z366⟩,⟨Z1141,(R Z4931 u76 76),Z1141,Z1141⟩,⟨Z2048,Z5486,Z2048,Z2048⟩,⟨(R Z3013 u90 90),(R (R Z6675 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4066 u76 76) u90 90),(R Z7398 u88 88),(R u15 Z620 15)⟩,⟨Z1357,Z5069,Z1357,Z1357⟩,⟨Z2319,(R Z5709 u96 96),Z2319,Z2319⟩,⟨Z3208,Z6792,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z748 79),Z4494,Z7567,(R u79 Z748 79)⟩,⟨Z1506,(R Z5231 u90 90),Z1506,Z1506⟩,⟨Z2504,Z5980,Z2504,Z2504⟩,⟨Z3324,Z6916,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R (R Z6956 u88 88) u116 116),(R u65 Z19 65)⟩,⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z4733 u72 72) u76 76),Z7665,(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5276,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),Z6050,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3619,Z7117,(R u1 Z211 1)⟩,⟨Z999,(R (R Z4825 u72 72) u90 90),Z999,Z999⟩,⟨Z1917,(R Z5374 u86 86),Z1917,Z1917⟩,⟨(R u127 Z2846 127),(R Z6387 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,Z7241,(R u65 Z447 65)⟩,⟨Z1193,(R Z4964 u76 76),Z1193,Z1193⟩,⟨Z2116,(R (R Z5534 u90 90) u96 96),Z2116,Z2116⟩,⟨(R u127 Z3063 127),Z6723,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z682,(R Z4210 u96 96),Z7472,Z682⟩,⟨Z1401,(R Z5105 u90 90),Z1401,Z1401⟩,⟨Z2360,Z5761,Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R (R Z6834 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z7005,(R u1 Z41 1)⟩,⟨Z888,(R Z4758 u72 72),(R (R (R Z7724 u44 44) u108 108) u116 116),Z888⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5306,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),Z6107,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3677,(R (R (R Z7164 u44 44) u108 108) u116 116),(R u38 Z260 38)⟩,⟨(R Z1071 u86 86),(R Z4866 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1948 38),(R Z5407 u86 86),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2932 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3875,(R (R Z7285 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1283 u90 90),(R (R Z5008 u76 76) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u98 Z2167 98),(R Z5567 u90 90),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u63 Z3125 63),Z6746,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z711,(R Z4294 u86 86),(R Z7511 u88 88),Z711⟩,⟨(R (R Z1442 u90 90) u96 96),Z5167,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2387,Z5824,Z2387,Z2387⟩,⟨(R u127 Z3256 127),Z6879,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,Z7041,(R u1 Z104 1)⟩,⟨Z950,(R Z4780 u72 72),(R Z7815 u116 116),Z950⟩,⟨Z1789,(R (R Z5327 u86 86) u90 90),Z1789,Z1789⟩,⟨(R Z2672 u56 56),(R Z6159 u116 116),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u79 Z340 79),Z3710,Z7191,(R u79 Z340 79)⟩,⟨Z1089,(R Z4916 u76 76),Z1089,Z1089⟩,⟨Z2028,(R Z5458 u96 96),Z2028,Z2028⟩,⟨Z2984,Z6622,Z2984,Z2984⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3987 u72 72) u86 86),Z7320,(R Z562 u76 76)⟩,⟨Z1302,(R Z5053 u76 76),Z1302,Z1302⟩,⟨(R Z2236 u108 108),Z5634,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3182,(R (R Z6774 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),(R Z4406 u90 90),(R Z7548 u88 88),(R u15 Z731 15)⟩,⟨Z1491,(R Z5203 u86 86),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5954,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6901,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨Z159,Z3566,(R Z7084 u88 88),Z159⟩,⟨Z976,(R (R Z4799 u72 72) u90 90),Z976,Z976⟩,⟨Z1828,(R Z5350 u86 86),Z1828,Z1828⟩,⟨(R u38 Z2761 38),(R (R Z6276 u44 44) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z375,Z3761,Z7216,Z375⟩,⟨Z1154,(R Z4936 u76 76),Z1154,Z1154⟩,⟨(R u120 Z2064 120),Z5492,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3017 u90 90),(R (R (R Z6679 u44 44) u108 108) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4114 u76 76),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u15 Z631 15)⟩,⟨Z1370,(R (R Z5074 u86 86) u90 90),Z1370,Z1370⟩,⟨Z2342,(R Z5713 u96 96),Z2342,Z2342⟩,⟨Z3214,(R Z6798 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z752 79),(R Z4513 u96 96),Z7581,(R u79 Z752 79)⟩,⟨Z1510,Z5245,Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6007,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3331,Z6934,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R (R Z6966 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4737 u72 72) u76 76) u90 90),(R (R Z7678 u44 44) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5290,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6070,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3645,Z7127,(R u65 Z225 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4851 u72 72) u96 96),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5378 u86 86),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2852 127),Z6418,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3848,Z7247,Z459⟩,⟨(R Z1205 u56 56),(R (R Z4971 u76 76) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2133 u97 97),(R (R Z5538 u90 90) u96 96),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3094 u44 44),Z6729,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z691,Z4250,Z7484,Z691⟩,⟨Z1405,(R Z5114 u90 90),Z1405,Z1405⟩,⟨Z2364,Z5770,Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7018,(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4767 u72 72),(R (R Z7777 u44 44) u108 108),(R (R Z915 u86 86) u90 90)⟩,⟨(R u98 Z1758 98),(R (R Z5313 u86 86) u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2633 113),Z6121,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3684,Z7172,(R u38 Z267 38)⟩,⟨Z1077,(R Z4881 u72 72),Z1077,Z1077⟩,⟨Z1978,(R Z5414 u86 86),Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z6579,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3880,(R Z7290 u116 116),Z512⟩,⟨Z1289,(R Z5014 u76 76),Z1289,Z1289⟩,⟨Z2172,(R Z5573 u90 90),Z2172,Z2172⟩,⟨(R u63 Z3140 63),(R Z6750 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R Z4314 u90 90),(R Z7518 u88 88),Z716⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5179,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z5833,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3260 127),Z6886,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,Z7046,(R u65 Z117 65)⟩,⟨Z961,(R (R (R Z4785 u72 72) u86 86) u90 90),(R (R Z7826 u44 44) u108 108),Z961⟩,⟨Z1798,(R (R Z5332 u86 86) u90 90),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R Z6180 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3719,(R Z7199 u116 116),(R u79 Z346 79)⟩,⟨Z1093,(R (R Z4921 u76 76) u86 86),Z1093,Z1093⟩,⟨(R u38 Z2032 38),(R Z5463 u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2992,(R Z6643 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z579,(R (R Z4006 u72 72) u96 96),(R Z7340 u116 116),Z579⟩,⟨Z1306,(R Z5059 u90 90),Z1306,Z1306⟩,⟨Z2241,(R Z5655 u96 96),Z2241,Z2241⟩,⟨Z3196,Z6780,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z737 15),(R Z4418 u90 90),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u15 Z737 15)⟩,⟨Z1497,Z5212,Z1497,Z1497⟩,⟨(R Z2476 u44 44),Z5959,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z6905,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3577,(R (R Z7092 u88 88) u116 116),Z165⟩,⟨Z980,(R Z4806 u72 72),Z980,Z980⟩,⟨(R u98 Z1845 98),(R Z5356 u86 86),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2775 u56 56),Z6318,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z379,Z3765,(R (R Z7222 u44 44) u108 108),Z379⟩,⟨Z1174,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1174,Z1174⟩,⟨Z2084,(R Z5514 u90 90),Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R (R Z6684 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4126 u86 86),(R Z7410 u88 88),(R u79 Z645 79)⟩,⟨Z1382,(R Z5078 u86 86),Z1382,Z1382⟩,⟨Z2347,(R Z5727 u96 96),Z2347,Z2347⟩,⟨Z3218,(R Z6802 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z758,(R Z4534 u96 96),Z7604,Z758⟩,⟨Z1514,(R Z5260 u96 96),Z1514,Z1514⟩,⟨(R u113 Z2526 113),(R Z6018 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R Z6941 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3445,Z6978,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4745 u72 72) u76 76),(R (R Z7700 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5296,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R (R Z6083 u44 44) u108 108),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,Z7144,(R u65 Z233 65)⟩,⟨Z1023,(R (R Z4855 u72 72) u96 96),Z1023,Z1023⟩,⟨(R u38 Z1932 38),(R Z5391 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R (R Z6432 u44 44) u108 108),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨Z473,Z3860,Z7264,Z473⟩,⟨Z1247,(R Z4987 u76 76),Z1247,Z1247⟩,⟨Z2142,(R Z5544 u90 90),Z2142,Z2142⟩,⟨Z3101,(R Z6734 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z695,(R Z4262 u86 86),(R Z7494 u88 88),Z695⟩,⟨Z1409,(R Z5147 u96 96),Z1409,Z1409⟩,⟨(R u38 Z2368 38),Z5778,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),Z6861,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3493,(R (R Z7029 u44 44) u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z927,(R Z4771 u72 72),(R (R Z7790 u44 44) u108 108),Z927⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5317 u86 86),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2645 u116 116),Z6139,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3691,Z7177,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1081,(R Z4890 u72 72),Z1081,Z1081⟩,⟨Z2004,(R Z5424 u90 90),Z2004,Z2004⟩,⟨(R u113 Z2956 113),Z6587,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3885,(R Z7307 u88 88),(R u15 Z519 15)⟩,⟨Z1294,(R Z5030 u76 76),Z1294,Z1294⟩,⟨(R u98 Z2182 98),(R Z5582 u90 90),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u127 Z3154 127),Z6755,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z720,(R Z4374 u90 90),(R Z7533 u88 88),Z720⟩,⟨Z1465,Z5189,Z1465,Z1465⟩,⟨(R Z2400 u102 102),Z5848,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3264,Z6890,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,Z7052,(R u65 Z128 65)⟩,⟨Z967,(R (R Z4789 u72 72) u86 86),(R (R Z7844 u44 44) u108 108),Z967⟩,⟨(R Z1812 u97 97),(R (R Z5336 u86 86) u90 90),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2732 113),Z6211,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z357,Z3735,(R Z7203 u88 88),Z357⟩,⟨Z1100,(R (R Z4926 u76 76) u96 96),Z1100,Z1100⟩,⟨Z2039,Z5471,Z2039,Z2039⟩,⟨Z3003,Z6659,Z3003,Z3003⟩⟩,⟨⟨(R Z589 u44 44),(R Z4034 u72 72),(R Z7350 u116 116),(R Z589 u44 44)⟩,⟨Z1314,Z5065,Z1314,Z1314⟩,⟨Z2304,(R Z5662 u96 96),Z2304,Z2304⟩,⟨Z3200,(R (R Z6788 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),Z4466,(R Z7563 u88 88),(R u79 Z744 79)⟩,⟨Z1502,(R Z5222 u90 90),Z1502,Z1502⟩,⟨Z2496,Z5972,Z2496,Z2496⟩,⟨Z3320,(R (R Z6912 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3591,Z7100,(R (R Z189 u72 72) u76 76)⟩,⟨Z984,(R Z4811 u72 72),Z984,Z984⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5363 u86 86) u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2806,(R Z6358 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3773,Z7227,(R u1 Z415 1)⟩,⟨(R Z1180 u88 88),(R (R Z4948 u76 76) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2105,(R (R Z5521 u90 90) u96 96),Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z6695,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4146 u96 96),(R (R Z7429 u44 44) u108 108),(R u79 Z656 79)⟩,⟨Z1392,(R Z5083 u86 86),Z1392,Z1392⟩,⟨Z2351,(R Z5733 u96 96),Z2351,Z2351⟩,⟨Z3223,(R (R Z6813 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z762 15),Z4574,Z7629,(R u15 Z762 15)⟩,⟨Z1518,(R Z5264 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2531 113),Z6028,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z6946 u88 88),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R Z6952 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4714,(R (R Z7655 u44 44) u108 108),(R u15 Z767 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5272,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6036,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,Z7107,(R u1 Z200 1)⟩,⟨Z989,(R (R Z4819 u72 72) u90 90),Z989,Z989⟩,⟨(R u38 Z1880 38),(R (R Z5369 u86 86) u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3799,Z7236,(R u65 Z440 65)⟩,⟨Z1187,(R Z4956 u76 76),Z1187,Z1187⟩,⟨Z2112,(R Z5530 u90 90),Z2112,Z2112⟩,⟨(R u127 Z3057 127),(R Z6717 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,Z4194,Z7443,Z671⟩,⟨Z1398,Z5095,Z1398,Z1398⟩,⟨(R u38 Z2357 38),(R Z5748 u96 96),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3228,Z6827,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z6989 u116 116),(R u1 Z37 1)⟩,⟨Z885,(R Z4753 u72 72),Z7717,Z885⟩,⟨Z1631,Z5302,Z1631,Z1631⟩,⟨(R u49 Z2596 49),Z6095,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3671,Z7154,(R u38 Z251 38)⟩,⟨Z1048,(R Z4862 u72 72),Z1048,Z1048⟩,⟨(R u38 Z1940 38),(R Z5401 u86 86),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2912,(R (R Z6476 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z492,Z3868,Z7277,Z492⟩,⟨Z1274,(R (R Z5004 u76 76) u96 96),Z1274,Z1274⟩,⟨(R Z2159 u44 44),(R Z5550 u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6740,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z706,(R Z4274 u86 86),(R (R (R Z7507 u44 44) u88 88) u108 108),Z706⟩,⟨Z1414,Z5155,Z1414,Z1414⟩,⟨Z2381,Z5817,Z2381,Z2381⟩,⟨(R u127 Z3253 127),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3505,Z7038,(R u1 Z89 1)⟩,⟨Z941,(R Z4777 u72 72),(R (R Z7810 u44 44) u108 108),Z941⟩,⟨Z1786,(R Z5323 u86 86),Z1786,Z1786⟩,⟨(R Z2669 u56 56),(R (R Z6152 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u15 Z309 15),Z3704,(R Z7188 u88 88),(R u15 Z309 15)⟩,⟨Z1086,(R (R Z4905 u76 76) u86 86),Z1086,Z1086⟩,⟨Z2024,(R Z5454 u96 96),Z2024,Z2024⟩,⟨Z2977,(R (R Z6612 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z3982 u72 72),(R (R Z7317 u88 88) u116 116),(R u79 Z555 79)⟩,⟨Z1299,(R Z5047 u76 76),Z1299,Z1299⟩,⟨(R Z2214 u44 44),(R Z5606 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),Z6763,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4390 u90 90),(R Z7542 u88 88),(R u15 Z727 15)⟩,⟨Z1480,(R Z5198 u86 86),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5865,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z6897,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z150,Z3553,Z7080,Z150⟩,⟨Z973,(R (R Z4795 u72 72) u86 86),Z973,Z973⟩,⟨Z1818,(R Z5346 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2744 113),(R Z6223 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z369,Z3758,(R Z7213 u88 88),Z369⟩,⟨Z1142,(R Z4932 u76 76),Z1142,Z1142⟩,⟨(R Z2055 u56 56),Z5488,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3014 u90 90),(R (R Z6676 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4078 u76 76) u96 96),(R Z7399 u88 88),(R u15 Z621 15)⟩,⟨Z1364,Z5071,Z1364,Z1364⟩,⟨Z2326,(R Z5710 u96 96),Z2326,Z2326⟩,⟨Z3210,(R Z6793 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z749 79),Z4498,(R (R Z7573 u44 44) u108 108),(R u79 Z749 79)⟩,⟨Z1507,(R Z5234 u90 90),Z1507,Z1507⟩,⟨(R Z2505 u108 108),Z5994,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3325,(R Z6918 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R Z6957 u88 88),(R u65 Z20 65)⟩,⟨Z811,(R (R Z4734 u72 72) u76 76),(R (R Z7668 u44 44) u108 108),Z811⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5285,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),Z6059,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3620,Z7121,(R u1 Z212 1)⟩,⟨Z1004,(R (R Z4838 u72 72) u96 96),Z1004,Z1004⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5375 u86 86),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2847 127),(R Z6388 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R (R Z7243 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1194,(R (R Z4966 u76 76) u90 90),Z1194,Z1194⟩,⟨Z2121,(R (R Z5535 u90 90) u96 96),Z2121,Z2121⟩,⟨Z3071,(R (R Z6726 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z688,Z4222,(R (R (R Z7480 u44 44) u108 108) u116 116),Z688⟩,⟨Z1402,(R Z5107 u90 90),Z1402,Z1402⟩,⟨Z2361,Z5764,Z2361,Z2361⟩,⟨(R u63 Z3234 63),Z6837,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7007,(R u1 Z43 1)⟩,⟨Z889,(R Z4761 u72 72),(R (R Z7725 u44 44) u108 108),Z889⟩,⟨(R u98 Z1752 98),Z5308,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2607 49),Z6110,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z261,Z3680,(R (R Z7165 u44 44) u108 108),Z261⟩,⟨(R Z1072 u86 86),(R Z4867 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 (R Z1949 u34 34) 38),(R Z5408 u86 86),(R u38 (R Z1949 u34 34) 38),(R u38 (R Z1949 u34 34) 38)⟩,⟨(R u113 Z2940 113),Z6519,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3876,(R (R Z7286 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1285 u90 90),(R (R Z5010 u76 76) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2168,(R Z5568 u90 90),Z2168,Z2168⟩,⟨(R u63 Z3126 63),Z6747,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z712,(R Z4298 u86 86),(R Z7514 u88 88),Z712⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5168,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2390,Z5827,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z6881 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z113,Z3521,Z7042,Z113⟩,⟨Z951,(R Z4782 u72 72),(R (R Z7823 u44 44) u108 108),Z951⟩,⟨Z1791,(R (R Z5328 u86 86) u90 90),Z1791,Z1791⟩,⟨(R Z2673 u56 56),Z6163,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u79 Z341 79),Z3715,Z7193,(R u79 Z341 79)⟩,⟨Z1090,(R Z4917 u76 76),Z1090,Z1090⟩,⟨Z2029,(R Z5459 u96 96),Z2029,Z2029⟩,⟨Z2986,(R (R Z6634 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z567,(R Z3990 u72 72),Z7321,Z567⟩,⟨Z1303,(R Z5056 u76 76),Z1303,Z1303⟩,⟨(R Z2237 u108 108),Z5643,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3188,(R Z6776 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z732 15),(R Z4413 u90 90),(R Z7550 u88 88),(R u15 Z732 15)⟩,⟨Z1494,(R Z5204 u86 86),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5955,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z6902,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z160,Z3572,(R Z7086 u88 88),Z160⟩,⟨Z977,(R (R Z4802 u72 72) u96 96),Z977,Z977⟩,⟨Z1837,(R Z5351 u86 86),Z1837,Z1837⟩,⟨Z2762,(R Z6294 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z376,Z3762,Z7218,Z376⟩,⟨Z1155,(R (R Z4937 u76 76) u86 86),Z1155,Z1155⟩,⟨(R u120 Z2073 120),Z5495,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3018,(R (R (R Z6680 u44 44) u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z633 15),(R Z4118 u76 76),(R Z7407 u88 88),(R u15 Z633 15)⟩,⟨Z1375,(R Z5075 u86 86),Z1375,Z1375⟩,⟨Z2343,(R Z5715 u96 96),Z2343,Z2343⟩,⟨Z3215,(R Z6799 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),(R Z4515 u96 96),(R (R Z7583 u44 44) u108 108),(R u79 Z754 79)⟩,⟨Z1511,(R Z5247 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2522 49),(R (R Z6010 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3341,Z6935,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,Z6967,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4740 u72 72) u76 76) u96 96),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5291,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6071,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,Z7137,(R u65 Z226 65)⟩,⟨(R Z1020 u116 116),(R (R Z4852 u72 72) u96 96),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u38 Z1926 38),(R Z5380 u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u120 Z2888 120),Z6426,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z463,Z3849,Z7257,Z463⟩,⟨(R Z1208 u56 56),(R (R Z4975 u76 76) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2134 u97 97),(R (R Z5540 u90 90) u96 96),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3095 u44 44),Z6731,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z692,(R Z4254 u86 86),(R Z7489 u88 88),Z692⟩,⟨Z1406,Z5128,Z1406,Z1406⟩,⟨(R u38 Z2365 38),Z5773,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3241 63),Z6854,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3488,Z7020,(R u98 (R u65 Z65 65) 98)⟩,⟨Z917,(R (R Z4768 u72 72) u86 86),(R (R Z7782 u44 44) u108 108),Z917⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5314 u86 86),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u113 Z2634 113),Z6123,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3686,Z7173,(R (R Z294 u72 72) u86 86)⟩,⟨Z1078,(R Z4883 u72 72),Z1078,Z1078⟩,⟨Z1999,(R Z5417 u86 86),Z1999,Z1999⟩,⟨(R u113 Z2952 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3881,(R Z7291 u116 116),(R u15 Z513 15)⟩,⟨Z1290,(R Z5017 u76 76),Z1290,Z1290⟩,⟨(R u98 Z2179 98),(R Z5577 u90 90),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u127 Z3151 127),Z6751,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z717,(R Z4326 u96 96),(R (R Z7519 u88 88) u116 116),Z717⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2397,Z5834,Z2397,Z2397⟩,⟨(R u127 Z3261 127),(R Z6887 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R (R Z7048 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z964,(R (R Z4786 u72 72) u86 86),Z7829,Z964⟩,⟨Z1799,(R (R Z5333 u86 86) u90 90),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6191,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3722,Z7200,(R Z349 u72 72)⟩,⟨Z1094,(R Z4922 u76 76),Z1094,Z1094⟩,⟨(R u38 Z2034 38),Z5465,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2994,(R (R Z6654 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z586,(R Z4018 u72 72),Z7342,Z586⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨Z2295,(R Z5656 u96 96),Z2295,Z2295⟩,⟨Z3197,Z6781,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z741 15),(R Z4419 u90 90),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z741 15)⟩,⟨Z1499,Z5214,Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z5962,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,Z6906,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z177,Z3578,(R Z7094 u88 88),Z177⟩,⟨Z981,(R Z4807 u72 72),Z981,Z981⟩,⟨(R u98 Z1848 98),(R Z5358 u86 86),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 Z2781 120),(R (R Z6330 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z406,Z3767,Z7223,Z406⟩,⟨(R Z1176 u88 88),(R (R Z4942 u76 76) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2089,(R Z5517 u90 90),Z2089,Z2089⟩,⟨(R u63 Z3025 63),(R (R Z6686 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4127 u86 86),Z7411,(R u79 Z646 79)⟩,⟨Z1388,(R Z5080 u86 86),Z1388,Z1388⟩,⟨Z2348,(R Z5728 u96 96),Z2348,Z2348⟩,⟨Z3220,(R (R Z6803 u88 88) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z759 15),(R Z4538 u96 96),Z7617,(R u15 Z759 15)⟩,⟨Z1515,(R Z5261 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2527 113),(R Z6019 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z6943 u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,Z6980,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4747 u72 72) u76 76),(R (R Z7707 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1627,Z5297,Z1627,Z1627⟩,⟨(R u113 Z2576 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3656,(R (R Z7147 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1025,(R (R Z4857 u72 72) u96 96),Z1025,Z1025⟩,⟨(R u38 Z1933 38),(R Z5392 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R Z6438 u116 116),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨Z475,Z3861,(R (R Z7267 u44 44) u108 108),Z475⟩,⟨Z1257,(R Z4989 u76 76),Z1257,Z1257⟩,⟨Z2143,(R Z5545 u90 90),Z2143,Z2143⟩,⟨Z3110,Z6735,Z3110,Z3110⟩⟩,⟨⟨Z696,(R Z4266 u86 86),(R Z7500 u88 88),Z696⟩,⟨Z1410,Z5149,Z1410,Z1410⟩,⟨Z2375,Z5779,Z2375,Z2375⟩,⟨(R u127 Z3249 127),(R (R Z6864 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R (R Z7030 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z934,(R Z4772 u72 72),(R (R Z7798 u44 44) u108 108),Z934⟩,⟨Z1765,(R Z5319 u86 86),Z1765,Z1765⟩,⟨Z2655,Z6146,Z2655,Z2655⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3697,Z7180,(R (R Z298 u86 86) u102 102)⟩,⟨Z1082,(R Z4893 u72 72),Z1082,Z1082⟩,⟨Z2006,(R Z5426 u90 90),Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R Z6591 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),(R Z3919 u90 90),(R Z7308 u88 88),(R u15 Z530 15)⟩,⟨Z1295,(R Z5031 u76 76),Z1295,Z1295⟩,⟨(R Z2185 u108 108),(R Z5583 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3162 127),Z6756,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z721,(R (R Z4377 u90 90) u96 96),(R (R (R Z7534 u44 44) u88 88) u108 108),Z721⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨Z2401,Z5849,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z6892,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7057,(R u65 Z129 65)⟩,⟨Z969,(R (R Z4791 u72 72) u86 86),(R (R (R Z7846 u44 44) u108 108) u116 116),Z969⟩,⟨(R Z1813 u97 97),(R (R Z5338 u86 86) u90 90),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2733 113),(R (R Z6214 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z359,Z3738,(R Z7204 u88 88),Z359⟩,⟨Z1102,(R Z4927 u76 76),Z1102,Z1102⟩,⟨(R u38 Z2041 38),Z5472,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3005,(R Z6663 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z590 u44 44),(R Z4046 u72 72),Z7352,(R Z590 u44 44)⟩,⟨Z1341,Z5066,Z1341,Z1341⟩,⟨Z2316,Z5671,Z2316,Z2316⟩,⟨Z3201,Z6789,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),(R Z4470 u96 96),(R (R Z7564 u88 88) u116 116),(R u79 Z745 79)⟩,⟨Z1503,(R (R Z5224 u90 90) u96 96),Z1503,Z1503⟩,⟨(R Z2501 u108 108),(R Z5975 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3321,Z6913,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3595,(R (R Z7102 u44 44) u108 108),(R Z190 u72 72)⟩,⟨Z985,(R Z4812 u72 72),Z985,Z985⟩,⟨Z1871,(R (R Z5365 u86 86) u96 96),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6359 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3774,Z7230,(R u1 Z424 1)⟩,⟨Z1181,(R (R Z4950 u76 76) u86 86),Z1181,Z1181⟩,⟨Z2107,(R Z5522 u90 90),Z2107,Z2107⟩,⟨(R u127 Z3049 127),(R Z6706 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4158,Z7433,(R u79 Z657 79)⟩,⟨Z1393,(R Z5084 u86 86),Z1393,Z1393⟩,⟨Z2352,(R Z5734 u96 96),Z2352,Z2352⟩,⟨Z3224,Z6817,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z763 15),Z4634,(R Z7631 u116 116),(R u15 Z763 15)⟩,⟨Z1519,(R Z5266 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z6030,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z6947 u88 88),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4718,(R (R Z7662 u44 44) u108 108),(R u15 Z768 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5273,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2541,Z6042,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z201 1),Z3617,Z7111,(R u1 Z201 1)⟩,⟨Z990,(R (R Z4822 u72 72) u90 90),Z990,Z990⟩,⟨Z1897,(R (R Z5371 u86 86) u96 96),Z1897,Z1897⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3800,Z7237,(R u65 Z441 65)⟩,⟨Z1188,(R Z4959 u76 76),Z1188,Z1188⟩,⟨Z2113,(R Z5531 u90 90),Z2113,Z2113⟩,⟨(R u127 Z3061 127),Z6720,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z676,(R Z4198 u90 90),Z7464,Z676⟩,⟨Z1399,(R Z5103 u90 90),Z1399,Z1399⟩,⟨Z2358,(R Z5749 u96 96),Z2358,Z2358⟩,⟨Z3229,Z6828,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z6990,(R u1 Z38 1)⟩,⟨Z886,(R (R Z4754 u72 72) u90 90),(R (R Z7718 u44 44) u108 108),Z886⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6102,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z255,Z3672,Z7156,Z255⟩,⟨Z1064,(R Z4863 u72 72),Z1064,Z1064⟩,⟨(R u38 Z1944 38),(R Z5402 u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2920 49),(R (R Z6514 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z503,Z3873,(R (R Z7283 u44 44) u108 108),Z503⟩,⟨Z1277,(R (R Z5005 u76 76) u96 96),Z1277,Z1277⟩,⟨(R (R Z2160 u34 34) u44 44),(R Z5562 u90 90),(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6743 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z708,(R Z4282 u86 86),(R (R Z7509 u88 88) u116 116),Z708⟩,⟨Z1429,Z5156,Z1429,Z1429⟩,⟨Z2384,Z5819,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R Z7039 u88 88),(R u1 Z91 1)⟩,⟨Z948,(R Z4778 u72 72),(R (R Z7811 u44 44) u108 108),Z948⟩,⟨Z1787,(R Z5325 u86 86),Z1787,Z1787⟩,⟨(R Z2670 u56 56),Z6155,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u15 Z317 15),Z3706,Z7189,(R u15 Z317 15)⟩,⟨Z1087,(R (R Z4910 u76 76) u96 96),Z1087,Z1087⟩,⟨Z2025,(R Z5456 u96 96),Z2025,Z2025⟩,⟨Z2978,Z6615,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z3985 u72 72) u86 86),(R Z7318 u88 88),(R u79 Z556 79)⟩,⟨Z1300,(R Z5050 u76 76),Z1300,Z1300⟩,⟨Z2229,Z5613,Z2229,Z2229⟩,⟨Z3175,Z6764,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R Z4393 u90 90),(R Z7544 u88 88),(R u15 Z728 15)⟩,⟨Z1481,(R Z5200 u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5871,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6899,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z152,Z3560,(R Z7082 u88 88),Z152⟩,⟨Z974,(R (R Z4797 u72 72) u86 86),Z974,Z974⟩,⟨Z1824,(R Z5347 u86 86),Z1824,Z1824⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z372,Z3759,(R Z7214 u88 88),Z372⟩,⟨Z1150,(R Z4933 u76 76),Z1150,Z1150⟩,⟨Z2061,Z5489,Z2061,Z2061⟩,⟨(R Z3015 u90 90),(R (R (R Z6677 u44 44) u108 108) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4090 u76 76),(R Z7400 u88 88),(R u15 Z622 15)⟩,⟨Z1366,Z5072,Z1366,Z1366⟩,⟨Z2327,(R Z5711 u96 96),Z2327,Z2327⟩,⟨Z3211,(R Z6794 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z750 79),Z4506,Z7577,(R u79 Z750 79)⟩,⟨Z1508,(R Z5236 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2509 49),Z5995,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z6921,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R Z6958 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4735 u72 72) u76 76) u86 86),Z7672,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5287,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6066,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,(R (R Z7123 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1010,(R Z4848 u72 72),Z1010,Z1010⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5376 u86 86),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z6391 u88 88) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3842,Z7244,(R u65 Z450 65)⟩,⟨Z1196,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1196,Z1196⟩,⟨(R Z2130 u97 97),(R (R Z5536 u90 90) u96 96),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3073,Z6727,Z3073,Z3073⟩⟩,⟨⟨Z689,Z4238,(R (R Z7481 u44 44) u108 108),Z689⟩,⟨Z1403,(R Z5111 u90 90),Z1403,Z1403⟩,⟨(R u38 Z2362 38),Z5767,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3235 63),Z6838,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R (R Z7011 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4762 u72 72),(R (R Z7726 u44 44) u108 108),(R (R Z911 u86 86) u90 90)⟩,⟨(R u98 Z1753 98),Z5309,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2610 49),(R Z6115 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3682,(R (R Z7166 u44 44) u108 108),(R u38 Z262 38)⟩,⟨(R Z1074 u86 86),(R Z4878 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z5411 u86 86),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R u113 Z2943 113),Z6570,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3878,Z7288,(R Z510 u90 90)⟩,⟨(R Z1286 u90 90),(R (R Z5011 u76 76) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u98 Z2170 98),(R Z5570 u90 90),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u63 Z3127 63),Z6748,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,(R Z4306 u86 86),(R Z7515 u88 88),Z714⟩,⟨(R (R Z1444 u76 76) u90 90),Z5174,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2393,Z5828,Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R Z6882 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z7044,(R u65 Z115 65)⟩,⟨Z952,(R Z4783 u72 72),(R (R (R Z7824 u44 44) u108 108) u116 116),Z952⟩,⟨Z1796,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1796,Z1796⟩,⟨Z2700,Z6168,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3716,Z7195,(R u79 Z343 79)⟩,⟨Z1091,(R Z4919 u76 76),Z1091,Z1091⟩,⟨Z2030,(R Z5460 u96 96),Z2030,Z2030⟩,⟨Z2989,(R (R Z6635 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z568,(R (R Z3994 u72 72) u90 90),Z7332,Z568⟩,⟨Z1304,(R Z5057 u86 86),Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z5648,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3194,Z6778,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z734 15),(R Z4414 u90 90),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z734 15)⟩,⟨Z1495,(R Z5206 u86 86),Z1495,Z1495⟩,⟨Z2454,Z5957,Z2454,Z2454⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6903 u88 88),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3574,(R (R (R Z7090 u44 44) u88 88) u108 108),Z161⟩,⟨Z978,(R Z4803 u72 72),Z978,Z978⟩,⟨(R (R Z1840 u34 34) u44 44),(R (R Z5352 u86 86) u96 96),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u38 Z2770 38),(R Z6296 u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z377,Z3763,Z7219,Z377⟩,⟨Z1167,(R (R (R Z4938 u76 76) u86 86) u90 90),Z1167,Z1167⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5509 u90 90),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z3019 63),(R (R Z6682 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4122,(R (R Z7408 u88 88) u116 116),(R u15 Z634 15)⟩,⟨Z1376,(R Z5076 u86 86),Z1376,Z1376⟩,⟨Z2344,(R Z5716 u96 96),Z2344,Z2344⟩,⟨Z3216,(R Z6800 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z755 79),(R Z4522 u96 96),Z7584,(R u79 Z755 79)⟩,⟨Z1512,Z5256,Z1512,Z1512⟩,⟨(R u49 Z2524 49),(R (R Z6011 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3342,Z6937,Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,Z6974,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4741 u72 72) u76 76),(R (R Z7680 u44 44) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5293,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6076,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R (R Z7140 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4853 u72 72) u96 96),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1927 38),(R Z5381 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2899 120),(R (R Z6430 u44 44) u108 108),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z471,Z3854,(R (R Z7260 u44 44) u108 108),Z471⟩,⟨Z1235,(R (R Z4977 u76 76) u90 90),Z1235,Z1235⟩,⟨(R Z2135 u97 97),(R (R Z5541 u90 90) u96 96),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3096 u44 44),Z6732,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z693,(R (R Z4258 u86 86) u90 90),(R Z7490 u88 88),Z693⟩,⟨Z1407,(R Z5138 u96 96),Z1407,Z1407⟩,⟨(R u38 Z2366 38),Z5774,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3242 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R (R Z7027 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z922,(R Z4769 u72 72),(R (R Z7787 u44 44) u108 108),Z922⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5315 u86 86),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3688,(R Z7174 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1079,(R Z4885 u72 72),Z1079,Z1079⟩,⟨Z2001,(R Z5419 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3882,(R Z7293 u88 88),(R u15 Z517 15)⟩,⟨Z1292,(R Z5019 u76 76),Z1292,Z1292⟩,⟨(R u98 Z2180 98),(R Z5579 u90 90),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u127 Z3152 127),Z6752,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z718,Z4354,(R Z7520 u88 88),Z718⟩,⟨Z1452,Z5186,Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z5843,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3262 127),Z6888,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R Z7050 u116 116),(R u65 Z126 65)⟩,⟨Z965,(R (R Z4787 u72 72) u86 86),(R (R (R Z7834 u44 44) u108 108) u116 116),Z965⟩,⟨Z1800,(R (R Z5334 u86 86) u90 90),Z1800,Z1800⟩,⟨(R u113 Z2727 113),Z6202,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z354,Z3724,Z7201,Z354⟩,⟨Z1095,(R (R Z4923 u76 76) u90 90),Z1095,Z1095⟩,⟨Z2035,Z5466,Z2035,Z2035⟩,⟨Z2997,(R (R Z6655 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z587 u44 44),(R Z4022 u72 72),Z7345,(R Z587 u44 44)⟩,⟨Z1308,(R Z5062 u96 96),Z1308,Z1308⟩,⟨Z2300,(R Z5658 u96 96),Z2300,Z2300⟩,⟨Z3198,Z6782,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),(R Z4426 u96 96),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z742 79)⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨Z2478,Z5964,Z2478,Z2478⟩,⟨Z3318,Z6908,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z183,Z3579,Z7096,Z183⟩,⟨Z982,(R Z4808 u72 72),Z982,Z982⟩,⟨Z1851,(R Z5359 u86 86),Z1851,Z1851⟩,⟨(R u120 Z2790 120),(R (R Z6331 u44 44) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3769,(R Z7224 u116 116),(R u1 Z411 1)⟩,⟨(R Z1177 u88 88),(R (R Z4944 u76 76) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2099,(R Z5519 u90 90),Z2099,Z2099⟩,⟨(R u63 Z3035 63),(R (R Z6687 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4134 u90 90),Z7412,(R u79 Z647 79)⟩,⟨Z1389,(R Z5081 u86 86),Z1389,Z1389⟩,⟨Z2349,(R Z5730 u96 96),Z2349,Z2349⟩,⟨Z3221,(R Z6804 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z760 15),(R Z4546 u96 96),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u15 Z760 15)⟩,⟨Z1516,(R Z5262 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z6944,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3452,Z6983,(R (R u65 Z34 65) u97 97)⟩,⟨Z864,(R (R Z4749 u72 72) u76 76),Z7711,Z864⟩,⟨Z1628,Z5298,Z1628,Z1628⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6087,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3660,Z7150,(R u65 Z238 65)⟩,⟨Z1027,(R (R Z4858 u72 72) u96 96),Z1027,Z1027⟩,⟨(R u38 Z1934 38),(R Z5393 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z6473 u44 44) u108 108),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z478,Z3863,Z7268,Z478⟩,⟨Z1259,(R (R Z4991 u76 76) u96 96),Z1259,Z1259⟩,⟨Z2146,(R Z5546 u90 90),Z2146,Z2146⟩,⟨(R (R Z3118 u108 108) u116 116),Z6736,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z697,(R (R Z4269 u86 86) u96 96),(R Z7501 u88 88),Z697⟩,⟨Z1411,Z5151,Z1411,Z1411⟩,⟨Z2377,Z5784,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z6865,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3496,(R Z7031 u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨Z935,(R (R Z4773 u72 72) u96 96),Z7799,Z935⟩,⟨Z1770,(R Z5320 u86 86),Z1770,Z1770⟩,⟨Z2656,Z6147,Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3699,(R (R Z7183 u44 44) u108 108),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1083,(R Z4894 u72 72),Z1083,Z1083⟩,⟨Z2007,(R Z5427 u90 90),Z2007,Z2007⟩,⟨Z2961,Z6607,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z3959,(R Z7309 u88 88),(R u15 Z531 15)⟩,⟨Z1296,(R Z5032 u76 76),Z1296,Z1296⟩,⟨Z2189,(R Z5586 u90 90),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z6759 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z722,(R (R Z4378 u90 90) u96 96),(R Z7538 u88 88),Z722⟩,⟨Z1471,(R Z5193 u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z6893,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R Z7068 u88 88),(R u65 Z130 65)⟩,⟨Z970,(R (R Z4792 u72 72) u86 86),(R (R (R Z7847 u44 44) u108 108) u116 116),Z970⟩,⟨(R Z1814 u97 97),(R (R Z5339 u86 86) u90 90),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2738 113),(R (R Z6215 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z364,Z3739,(R Z7208 u88 88),Z364⟩,⟨Z1129,(R Z4929 u76 76),Z1129,Z1129⟩,⟨(R u38 Z2043 38),Z5481,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3008,Z6667,Z3008,Z3008⟩⟩,⟨⟨(R Z591 u44 44),(R Z4054 u76 76),(R (R Z7365 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1343,Z5067,Z1343,Z1343⟩,⟨Z2317,Z5686,Z2317,Z2317⟩,⟨Z3202,(R Z6790 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z746 79),Z4482,(R (R Z7565 u88 88) u116 116),(R u79 Z746 79)⟩,⟨Z1504,(R Z5225 u90 90),Z1504,Z1504⟩,⟨(R Z2502 u108 108),(R Z5976 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3322,(R Z6914 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3613,(R Z7104 u116 116),(R (R Z192 u72 72) u76 76)⟩,⟨Z986,(R (R Z4814 u72 72) u90 90),Z986,Z986⟩,⟨(R u38 Z1873 38),(R (R Z5366 u86 86) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2824 63),(R Z6368 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3793,Z7231,(R u1 Z426 1)⟩,⟨Z1183,(R (R Z4951 u76 76) u86 86),Z1183,Z1183⟩,⟨Z2108,(R Z5524 u90 90),Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z6713,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4174,Z7436,(R u79 Z658 79)⟩,⟨Z1394,(R Z5086 u86 86),Z1394,Z1394⟩,⟨(R u38 Z2353 38),(R Z5739 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3225,(R (R Z6824 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z764 15),Z4678,Z7636,(R u15 Z764 15)⟩,⟨Z1520,(R Z5267 u96 96),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6031,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R Z6948 u88 88),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32147 ok32147)
