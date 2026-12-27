import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s30123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 7674692312553558081592) (lf 57349)) (node (lf 319523) (lf 981870486713761816) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 13825065012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 120953527591004) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1135012667535654936) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 113262583201856) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 7453367388276404027404) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936836693155233928) (lf 100066497495094) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 105563585773596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 8053850188) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846250171) (lf 127554489745446) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 756683905725431824) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 11275272232) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 516144) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 127557308317776) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3359055) (lf 936849884811231288) (lf 1335435)) (node (lf 100617059360903) (lf 819750793317302296) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 119853210615860) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388457) (lf 111059801817096) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416622097) (lf 138546787221528) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 963875879816708160) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 107762072190996) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 1335372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 954848888547278876) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 981902372954128470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 14093533232) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 7084369458605781860368) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 100067235512366) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778327) (lf 14765514844) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 936839989206581286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3277145) (lf 936856481880997956) (lf 1105927)) (node (lf 57727649128457) (lf 5100699672) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 927841585239539766) (lf 59928820162629) (lf 59928820162629)) (node (lf 1126030764498567338) (lf 666609713886167052) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956875) (lf 954852740864573456) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 138546787385368) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206032956583854226) (lf 16912449612) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138554908754148) (lf 6789203541226405904404) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 116558702747780) (lf 981897979403911246) (lf 116558702747780) (lf 116558702747780)) (node (lf 12416630952) (lf 9298140883638609985564) (lf 12416630952) (lf 12416630952)) (node (lf 121510733439179) (lf 12818907144) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 107764488110136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 116557896908816) (lf 221207) (lf 221207)) (node (lf 106115557171361) (lf 927837185985052718) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990885) (lf 882803389875388466) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 1098979471933243440) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 10994736881380117200906) (lf 12482723864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 138550948364346) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 828739301008605196) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398541) (lf 10939531288) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716799950966136882) (lf 783712105122873372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5704818709) (lf 983136) (lf 5704818709) (lf 5704818709)) (node (lf 66528306077753) (lf 8560226080294565445652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 837748699420622864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393259) (lf 819747497601056808) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817037) (lf 76973062479884) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067553) (lf 114362363281476) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 981863891657768976) (lf 1318945) (lf 1318945)) (node (lf 11953940565911115702338) (lf 954863182198259764) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258181) (lf 945864779774967878) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 990906273405468720) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 9002857885863061717048) (lf 155655)) (node (lf 1400995) (lf 1134992876326060056) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 16107044916) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 6789032397843495747592) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3309941) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 14362001432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 131954281152576) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731804368) (lf 7674755338759085572108) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 8855301932278463594524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 954876377143345230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727732084845) (lf 97867943788586) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237020685) (lf 756683908678221840) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 92367030419496) (lf 68723570810909) (lf 68723570810909)) (node (lf 105181121531399715726983196) (lf 11946156082) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3260681) (lf 127558113624156) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3539279) (lf 990893080339775544) (lf 872488965)) (node (lf 8486285992611741450374) (lf 95662612267032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 837769592691966006) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957033582760) (lf 134149546344456) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446953) (lf 1135020364117164056) (lf 62126769446953) (lf 62126769446953)) (node (lf 102158438020455122562727954) (lf 1080969471202164800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 120956211920916) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801155093) (lf 1597536) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 1134992876326453276) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885273) (lf 1080981566367072342) (lf 8120885273) (lf 8120885273)) (node (lf 139104664395965) (lf 16375513136) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638221) (lf 819734305072136208) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 105564793733166) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 1564780) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 8117504234619358806058) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 9003002007648207601732) (lf 4764803079)) (node (lf 101716168335497) (lf 6442876952) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 1080963973644025910) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788193594314408036) (lf 9395634188) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222795) (lf 1080953530431176720) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376418857106) (lf 6420223628153316507676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 13825409102) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 7231952420594004721684) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 116559172075604) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 1134992876326813724) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 882780300131205128) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 115461069619256) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 131951059927056) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 927837188803641390) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990887) (lf 1098983324385181746) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 103361341259824) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061023700435124228) (lf 3260777) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550758539) (lf 102261024309272) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717199) (lf 927843784262795322) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 936825693676109836) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849072136) (lf 783718705078321192) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 10469408796) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 16912449656) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615731) (lf 990873289130475540) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107144219) (lf 927820693310210064) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 837761896110571560) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294557) (lf 801722103908155412) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 134153572876356) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 1080943083460100112) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115943859833552900) (lf 1135007169977434164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 945866978798223434) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1044956066809086000) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 8117450199120411656248) (lf 1106053)) (node (lf 56628003282983) (lf 864783491727163416) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 6443073588) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7674512142180183867400) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 983064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716465226540220432) (lf 954868679756578880) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663492304) (lf 936825695555420172) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10403094675) (lf 1080966176089964602) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 113260167282716) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667591) (lf 113257751511118) (lf 7986667591) (lf 7986667591)) (node (lf 68727329235005) (lf 134151828045866) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127537679366701088780) (lf 783705508053106704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 1134999473396383784) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053717661) (lf 13154115652) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326221) (lf 134155988795496) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 7674755365147364638780) (lf 4630683653)) (node (lf 31339370061863) (lf 95663954444312) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921869) (lf 8855301946572114755638) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742795) (lf 7231952413996934955016) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940485) (lf 89619861766160) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 117654187327512) (lf 1466419) (lf 1466419)) (node (lf 118211795902611) (lf 1135012667536113728) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 828743699055116308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 983107) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953443865) (lf 954848889352650780) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967193) (lf 131949449314400) (lf 8120967193) (lf 8120967193)) (node (lf 1139548161054572732) (lf 108863597101106) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121508719730837) (lf 837748703581650960) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 11677564974) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 860288695038050342) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 846777889042399280) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 8560280156475442823248) (lf 11208302727)) (node (lf 101166412513416) (lf 837769590141796376) (lf 101166412513416) (lf 101166412513416)) (node (lf 59929625468941) (lf 1135007169977974838) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314358860) (lf 107761535320076) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892968591) (lf 95668450738200) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864371) (lf 7822176177757792567324) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 119861129461846) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 9002857866071852417044) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 131952334995552) (lf 14429642887) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 9297942731852075089960) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407790235) (lf 945830694914506760) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 134152767569976) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 79172890886160) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 981880382721572910) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 945863679390810160) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 105558217064472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 963872582892437562) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 6936804511016068513804) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 1080956280485314600) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 1134992876326256668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785941) (lf 116554675683404) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 11140464678) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1080943082922508304) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 9298023796645367906344) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767885) (lf 909808494965243924) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050865) (lf 134153707094086) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 85765396856856) (lf 4362346513) (lf 4362346513)) (node (lf 125357547602052) (lf 1135009369000722484) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 945870277333106768) (lf 1892455) (lf 1892455)) (node (lf 3326269) (lf 134148204101680) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 8117477220718175928376) (lf 1138823)) (node (lf 96218610196615) (lf 1080956277062172696) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291179273090748661770) (lf 116554675683380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004648) (lf 97865662087176) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 117653516156952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 927847082797678656) (lf 131955422773392) (lf 131955422773392)) (node (lf 7718199347) (lf 9932505108) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 105564055797824) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 10469769244) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 963886874932985940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672121417788) (lf 13153894448) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86322065875085) (lf 79169937899536) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 11677368366) (lf 12953559197) (lf 12953559197)) (node (lf 138553297895580) (lf 13556768842) (lf 138553297895580) (lf 138553297895580)) (node (lf 3195157) (lf 8560118003799113007142) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 7674755369545411149892) (lf 10000375941)) (node (lf 57728185999399) (lf 100059182432280) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625469003) (lf 131953610063926) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 8117504215927661133832) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 119854821228568) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605361377491) (lf 14630469708) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 936830091722620948) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954848892909928580) (lf 116553870311459) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 963856088607408156) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794139) (lf 107764958093380) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 127555295051826) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 864770299735310352) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241712) (lf 11677728814) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 882798991828877354) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 936849882931986480) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 1098992666073202768) (lf 11208417415)) (node (lf 127555698237576) (lf 100062001020952) (lf 127555698237576) (lf 127555698237576)) (node (lf 100949364644900102929432590) (lf 12482871354) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 120955675049996) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175854093) (lf 100066497314840) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538930286613) (lf 9297915703657241051164) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241820741) (lf 14630518874) (lf 6241820741) (lf 6241820741)) (node (lf 16577650871) (lf 882786898073387028) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 756683904919994384) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 954855485616848936) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 666609717040283660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 114361826410556) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 954842293893496848) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 1080959576134516782) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 990899676537126980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 936859778536783920) (lf 3424565) (lf 3424565)))) (node (node (node (lf 756683911430455428) (lf 3457393) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1392780) (lf 981890277923356696) (lf 1392780) (lf 1392780)) (node (lf 53331750412365) (lf 102262635233338) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 8117396131735627300876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 1335348) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 7084387479601361141788) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 119853210615884) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598971) (lf 107763280150566) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 117659019165736) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555702301) (lf 990873288258060308) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162371) (lf 13556875338) (lf 3162371) (lf 3162371))) (node (node (lf 12953329821) (lf 85767007469592) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511682) (lf 105559559241780) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 990907373118521426) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 7674692309255023198258) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 8117414170323392626744) (lf 90117)) (node (lf 352291) (lf 85768349646872) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 14227767348) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 127550597431391) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 622616) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434513) (lf 116561118134336) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 7674728317161321299980) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936836693155217544) (lf 927841589735833654) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135801968418983) (lf 864776895462899740) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 131949449314380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846119099) (lf 11140956198) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 92368640737296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 138549740404776) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718491165) (lf 1564720) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 13959528528) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3408207) (lf 9002947957855609290808) (lf 1335443)) (node (lf 127005875364007) (lf 837765192095219736) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 131948912312372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957033582820) (lf 114358336749576) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446959) (lf 113256140750872) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020456222141603906) (lf 963875881427320896) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 108861583835156) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 14227767331) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136281) (lf 981870486714155036) (lf 66524279136281) (lf 66524279136281)) (node (lf 5839167513) (lf 1080981565830070358) (lf 5839167513) (lf 5839167513)) (node (lf 141304224719069) (lf 14764703792) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730843) (lf 100065222246416) (lf 121508719730843) (lf 121508719730843)) (node (lf 532543) (lf 819750797746552878) (lf 532543) (lf 532543)) (node (lf 778319) (lf 14764728412) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 9002947947960004640806) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3342681) (lf 945863681135755332) (lf 1006706695)) (node (lf 57728185999369) (lf 113254932578328) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 954863183003811894) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930667) (lf 6789068428839538032652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956871) (lf 963859940119330832) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 131949449314328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 117661569302606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754132) (lf 6936777493816350752788) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1237015) (lf 113260637192270) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 1080949679992864796) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139091) (lf 9127583752) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 108863999754296) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 117657408552976) (lf 221199) (lf 221199)) (node (lf 141300197728441) (lf 95663954690094) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 936846585403932722) (lf 1876163) (lf 1876163)) (node (lf 3506473) (lf 936852081955274800) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550791339) (lf 102259682131992) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 927843783054819386) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 846753699786522636) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398537) (lf 131952334995480) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337364) (lf 9297942725255005323292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 16912449632) (lf 7852433429) (lf 7852433429)) (node (lf 8121131065) (lf 936830093601931284) (lf 8121131065) (lf 8121131065))) (node (node (lf 1269787) (lf 864770297587499024) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 819747499211669544) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 12819005460) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 120959433146436) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 1080943082923098128) (lf 2214830105) (lf 2214830105)) (node (lf 11953868503918561476612) (lf 100062001020980) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852630117) (lf 990900776048754758) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 114356457701424) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286727) (lf 3342661) (lf 7453367412465659838520) (lf 286727)) (node (lf 1466531) (lf 783718697226534936) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 983092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 81372987424776) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 14630469656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192721) (lf 12885884992) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 8117477196528920117260) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 864776898415689756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 8043744299713359953998) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 70926889558125) (lf 101166478721066) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569877) (lf 783705503489703952) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696718364) (lf 927833888658145320) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 139103053766869) (lf 12819300408) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293449) (lf 14764834908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1044936275868319800) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 927837185984806936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 105565330604086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957033566376) (lf 6789149491433807593480) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9731940491) (lf 3539327) (lf 9731940491) (lf 9731940491)) (node (lf 62125695639569) (lf 116554675683352) (lf 62125695639569) (lf 62125695639569)) (node (lf 102158438020456222074355730) (lf 105561170116672) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 127553281785876) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 16107462768) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 927827291588378652) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120967253) (lf 1135024762164019286) (lf 8120967253) (lf 8120967253)) (node (lf 1153060609606975708) (lf 101167015591986) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682637) (lf 102264245534736) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 864786792409727022) (lf 1581247) (lf 1581247)) (node (lf 6510321745) (lf 884831) (lf 6510321745) (lf 6510321745)) (node (lf 3490077) (lf 828760191729549360) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 8117504252211544850506) (lf 4765048839)) (node (lf 128105521160359) (lf 131948911951896) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468997) (lf 100063611977782) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749317144652) (lf 97865930522636) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892706443) (lf 89619862323216) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 756690502795198492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 14227865684) (lf 7852433491) (lf 7852433491)) (node (lf 8121147447) (lf 7748461254658811691028) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 1080981569252753494) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 783718697629237288) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139035) (lf 891787499385962504) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056439) (lf 120958627840056) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 9664659472) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 954858784957300782) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 101162318291000) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 1098981670956531760) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061028098481635332) (lf 3309929) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772115115) (lf 1080966172666970136) (lf 15772115115) (lf 15772115115)) (node (lf 131405532684431) (lf 954865382027067450) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 990868890009862156) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 864783498371137576) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 85767007666204) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 113257751363660) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 9003001981259928535060) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959644179) (lf 963849490866044944) (lf 3959644179) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 105564391079976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605901) (lf 828743701672427540) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657969249) (lf 111063962566726) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 1134986279257047056) (lf 2214797329) (lf 2214797329)) (node (lf 125908377182341) (lf 12482723892) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 990902975072010314) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 120953527566384) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 882806689282687032) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 11274616856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 131948912148532) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044900) (lf 91268592222216) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 16912449560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 105559559340096) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 990868891083964428) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 116558702215196) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 1135020364117311566) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 11945787440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 819734300642934800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 1134999473396580392) (lf 12685107357) (lf 12685107357)) (node (lf 138553297944788) (lf 13289119814) (lf 138553297944788) (lf 138553297944788)) (node (lf 3457297) (lf 16375513196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 8560226102284798001212) (lf 9463472261)) (node (lf 26940786663433) (lf 1080959575597105176) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688581) (lf 864791192066850870) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742763) (lf 7674674271766769500168) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 819744752043212816) (lf 10537279629) (lf 10537279629)) (node (lf 32439284441139) (lf 1080981565829988376) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361361107) (lf 13825065036) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 846758097833033748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670547) (lf 1597560) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023593) (lf 8855392004271011168284) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248956272724) (lf 1135039055815114848) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153060609204125884) (lf 111062620389426) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730829) (lf 105562780467216) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 882796792805621798) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 882806686598234160) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 990906274479308880) (lf 13355786375)) (node (lf 127555698237606) (lf 864791188308672536) (lf 127555698237606) (lf 127555698237606)) (node (lf 1695823) (lf 105565599039546) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3489947672) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 756690505747988508) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 14362083414) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 7453367392674450538516) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 10939727968) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 819747494782468136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 990866691188293640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 107764756545596) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 927820694518611984) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 1080959575597514798) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 909834883244310596) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 990899676335603760) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 12684976269) (lf 927847081589604376) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125265038) (lf 981886979791339578) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 7231952416195958210572) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697043081) (lf 11678277678) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 7084369465202851627036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1135023662652096588) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599027) (lf 97867675353126) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 79172890460176) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 11274911784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 936830092729516052) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050817) (lf 114362765934666) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 819740897712504856) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 12885426228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 990906273606893648) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 6936804531906789441586) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 909828287046959160) (lf 1204359)) (node (lf 127005338443943) (lf 92367030124568) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233316286277107722) (lf 1080980466318344244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860044840) (lf 101164197019656) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 6443073560) (lf 35737416622121) (lf 35737416622121)) (node (lf 131955422773392) (lf 927847084408291392) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 97866467393556) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 1080969474624847936) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 963886876543598676) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792886373586534460) (lf 13288128560) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186389) (lf 79171280076816) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980123837) (lf 954858784151732270) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 13959422032) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7748569350945473429542) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 8117477227315245695044) (lf 13221601413)) (node (lf 57727112241161) (lf 102258474123288) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688525) (lf 12214796342) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 936823496532164616) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 13087408144) (lf 3154255887) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 1135026961187029016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 786508) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 990873288056373268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558702747794) (lf 10939531340) (lf 116558702747794) (lf 116558702747794)) (node (lf 105565532897448) (lf 963856090218020892) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626206978123) (lf 12818677855) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 11946262578) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 864770301345923088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 131953073193006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 1098983323848310826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 990893079265738800) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 1080963973643681816) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 12483035194) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 127552744914956) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175854089) (lf 105564055535640) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524332597) (lf 7084333436405832597532) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852499029) (lf 131956025983066) (lf 7852499029) (lf 7852499029)) (node (lf 1112522164304265398) (lf 9002893894868871446548) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677893641) (lf 783705503086870544) (lf 1677893641) (lf 1677893641)) (node (lf 103916399648923) (lf 92365419610152) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 12818939916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 12617351228) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 963849491537641488) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1135002771931463726) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044942872669577284) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 990902974870536240) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92368171745412) (lf 3482023) (lf 92368171745412) (lf 92368171745412)) (node (lf 12617859212) (lf 105559559241752) (lf 12617859212) (lf 12617859212)) (node (lf 62127843434573) (lf 1135009369001033786) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 828739304498331660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674566190327676371080) (lf 10939531316) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 102265050841116) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 1080983764853276748) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 702640713149677584) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 119858042454056) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 1044916484390510612) (lf 68725987057693) (lf 68725987057693)) (node (lf 3187075) (lf 134153975529546) (lf 3187075) (lf 3187075))) (node (node (lf 12953329809) (lf 927827290380009496) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 1080969471201902644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 1044950569250971730) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 9002857882564526833714) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 8560136028093227171896) (lf 155653)) (node (lf 417827) (lf 1080949679992307736) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 14630469684) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 134153237332076) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3228021) (lf 5033271307) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 13825064984) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 117660629778496) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 8117450174931155845132) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 100066497658934) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 7822284264148849655836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 1135039055815114828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298289549712696230074) (lf 134151559610406) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 756683907336044560) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 927833887450169384) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726983244) (lf 778288) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3178761) (lf 134154378182736) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 9002956965054864048184) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 864786790262095896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 981897982089117834) (lf 138546787385396) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080992019110461608) (lf 127552476479496) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688721) (lf 1080977167783411736) (lf 62125695688721) (lf 62125695688721)) (node (lf 102157552558725185994768402) (lf 981890278326222912) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 111060607123476) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 14362632278) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542185) (lf 85768350040092) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120967255) (lf 117655798022230) (lf 8120967255) (lf 8120967255)) (node (lf 141304224719037) (lf 15570108464) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521223348365) (lf 819734302119346192) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 102266258800686) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 15570821224) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 936842186350526506) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 9002956971651933814852) (lf 1543577607)) (node (lf 10920940896786848227366) (lf 116553870114840) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 59929625501773) (lf 963870382258569270) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722712141) (lf 91268860657676) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745239183) (lf 981874338628845584) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322978) (lf 1135039055815114776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 13825212494) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 7674647256766074994708) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3691192343) (lf 1080977171206242382) (lf 3691192343) (lf 3691192343)) (node (lf 12886417576) (lf 85769960816668) (lf 12886417576) (lf 12886417576)) (node (lf 121510733439131) (lf 747672311309844488) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 111063023042616) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 119856431841296) (lf 188431) (lf 188431)) (node (lf 869299194305118368) (lf 95665565302830) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 990889780932476978) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 990895278289027120) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452171) (lf 927843783054671896) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717255) (lf 954865381221695546) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 882782497342357516) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 10940022812) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11363716799950966136852) (lf 837755296490618908) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327672045637) (lf 16107110512) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121032761) (lf 9002947938064399990804) (lf 8121032761) (lf 8121032761))) (node (node (lf 1946378259) (lf 9663873040) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109995) (lf 7084387486198430908456) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555816989) (lf 9932890132) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 127556503011396) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 79172891050000) (lf 2214830097) (lf 2214830097)) (node (lf 11953940561512599404548) (lf 1080963973643681844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 108858899685446) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 990907372917112880) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 7674728341350577111096) (lf 286739)) (node (lf 1368103) (lf 92362466721816) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 16912449588) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 666607514862911496) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 786456) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078771788) (lf 138551351017536) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507124957392) (lf 909804097791148044) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5570453523) (lf 927843788759089210) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 9298023790048298139676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 963883576398102606) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 108863060230186) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569869) (lf 95667175669776) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559227) (lf 1080956277062631464) (lf 12953559227) (lf 12953559227)) (node (lf 121510733455517) (lf 12819333180) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326217) (lf 134155183489116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 1098979471933669432) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 954858784151683096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 864791189114060854) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 828737101985349640) (lf 1925227) (lf 1925227))) (node (node (lf 10537246859) (lf 89619861536784) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 1080980466318344216) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410953392339) (lf 1135012667535917120) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 9932996628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980732527781374738436) (lf 983075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119913) (lf 927827293198991388) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510256153) (lf 119854821277786) (lf 6510256153) (lf 6510256153)) (node (lf 1153060609606975676) (lf 103366038880306) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386137229) (lf 837748700628860944) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 864786794020339758) (lf 1564859) (lf 1564859)) (node (lf 8657838173) (lf 16376127604) (lf 8657838173) (lf 8657838173)) (node (lf 3522845) (lf 936846584397054000) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 936859780415881290) (lf 9597689991)) (node (lf 128104447402121) (lf 8053489688) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458639373) (lf 1135007169977778230) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408012) (lf 101164465455116) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745222791) (lf 107212048367632) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 7084306414808068325404) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704933397) (lf 131955623329876) (lf 5704933397) (lf 5704933397)) (node (lf 7986798647) (lf 8117396136133673811988) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 117660831383638) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 95668786282536) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 909801897895477256) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 127555697705016) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 138548129792016) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 963865984212058158) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892515) (lf 882808887433527356) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 909834881834975280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061028098951421958) (lf 3342697) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15771984011) (lf 102262634922008) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297862) (lf 954865383637680186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 1044912086343614476) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 11275624488) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 85768349843484) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 1135020364117164108) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615707) (lf 1044916484659019796) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127827) (lf 981863889643962384) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 864783492532666408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398229021) (lf 882786897200971796) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 114362497499206) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346521) (lf 756690501989793816) (lf 4362346521) (lf 4362346521)) (node (lf 125358554259650) (lf 102259682132020) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443547845) (lf 111063493083210) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 1098999263142838320) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 9002893914660080746552) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 92364077334552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918146) (lf 138546787221556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205487820840) (lf 93467615510536) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 113254932774936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16107839694) (lf 1080969471202000960) (lf 16107839694) (lf 16107839694)) (node (lf 7852679251) (lf 91269397528596) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 105564055633984) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 117658213859356) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 1080977168320561230) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 12348489776) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 864770297587728400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 819750793317351470) (lf 16980091067) (lf 16980091067)) (node (lf 121510666338460) (lf 13288333382) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490065) (lf 828753594659766310) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 936852083834486844) (lf 10000343173)) (node (lf 57727649128487) (lf 95665565057048) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710789) (lf 12214435894) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 8560117987306438590472) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 837759150552727568) (lf 10537246853) (lf 10537246853)) (node (lf 63225878470707) (lf 1135024762163740696) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410819158163) (lf 14227767372) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389332) (lf 882786895388868628) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108525670533) (lf 16912769148) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023577) (lf 954848890963263516) (lf 66524816023577) (lf 66524816023577)) (node (lf 1549291054145634328) (lf 138546787582048) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1056891) (lf 114361155321906) (lf 1056891) (lf 1056891))) (node (node (lf 6936696433977169445004) (lf 864770298393133072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222010417) (lf 117659421818926) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 990883183862710310) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 891813885987192880) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 9003002014245277368400) (lf 11208351879)) (node (lf 127554691580040) (lf 12214255640) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523139655) (lf 864793388137316410) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211051) (lf 111060070252556) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 10939170840) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 8855193845887406506012) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 131955757547606) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7748515297854340235284) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 138549404860512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 864783491727261736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1044909887320743944) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 108864268189756) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 927820696129224720) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 95665565466670) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 936856481008582724) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 107759387836464) (lf 3309875) (lf 3309875)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12617859212) (lf 954868679756480536) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092016033906830) (lf 981886981401952314) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7453313345080875483148) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817677) (lf 95668451344430) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407757334) (lf 819740900531290140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 117654187327564) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 101166210285606) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 1134986279256260624) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 113260972589096) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 945837291984273428) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952513) (lf 120959835799626) (lf 17248952513) (lf 17248952513))) (node (node (lf 6510092321) (lf 864776894657298456) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 105558217064500) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 1044949469739343952) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 7305739413381651562546) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 8117504242315940200504) (lf 1335431)) (node (lf 100616656707719) (lf 1134999473395925016) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233317385788735498) (lf 117654187327540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860028456) (lf 103363220307976) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 131948912148504) (lf 26941189333009) (lf 26941189333009)) (node (lf 131955422773392) (lf 954868680561950784) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 101165002326036) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 105564055994432) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 10469965852) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 981901273442500692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245789) (lf 13556596784) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 1080943082922737680) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 95663954493486) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 14094426194) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 8117504232420335550502) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 909834884116725828) (lf 13221666949)) (node (lf 31339370061833) (lf 105557411659800) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710733) (lf 100062001201206) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 9002947931467330224136) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 89619861962768) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 131948912312344) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 16107044940) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 81371108605972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558232961156) (lf 131952334995532) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 981870487116922908) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398212635) (lf 630578720997998600) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007711) (lf 134152364916786) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 9664299024) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 11677925422) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892581) (lf 105015708942384) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1044936275599491120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 100063611633688) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967755) (lf 131953878499386) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927727) (lf 9396125708) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175837705) (lf 1335320) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 783712103512260636) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820693) (lf 14630715482) (lf 6241820693) (lf 6241820693)) (node (lf 8121147509) (lf 8117477200926966628372) (lf 8121147509) (lf 8121147509))) (node (node (lf 3825410069) (lf 79168327057424) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393267) (lf 1080956277062271016) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 9396019212) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 134153036005436) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 963849493148254224) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 864791188308672564) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 107759388057668) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1044946171204288560) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92368641532038) (lf 3506545) (lf 92368641532038) (lf 92368641532038)) (node (lf 12617859212) (lf 1080969471201902616) (lf 12617859212) (lf 12617859212)) (node (lf 44535523155985) (lf 1135009369001230394) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 9002839847275296391180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936828446616682632) (lf 864791194952532022) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 837755297698627612) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 1135026961187029068) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 111061815083046) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 702640714760290320) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 11275075624) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556749) (lf 81371108990996) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 115462680232016) (lf 3219847) (lf 3219847))) (node (node (lf 105563922071696) (lf 954848888546885656) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736546106338197510) (lf 105561169854516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 115455969452114) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 9002947954557074407474) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 846777892263657528) (lf 90119)) (node (lf 1368227) (lf 85769960259608) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 786484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 76974940848136) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3277173) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122169894) (lf 14227767320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 12885688384) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314385) (lf 882782500026875916) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 1080963977066709046) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 864776896805077020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 138546787582028) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072701) (lf 11408900138) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 7600815242275805528080) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 92365419806760) (lf 68723839311901) (lf 68723839311901)) (node (lf 105180088500219139439820828) (lf 12819251250) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3211529) (lf 134154512400466) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3490127) (lf 8560280143281303289912) (lf 1089541)) (node (lf 8486322024707362447522) (lf 11677319192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053955576127045770) (lf 837769591349788726) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 128108541542568) (lf 9127690248) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887797112474035109892) (lf 3408255) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416572945) (lf 113257751363608) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438002440724053245970) (lf 981890279936835648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 114359142055956) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 1335392) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 85769960652828) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272537) (lf 1135024762163822678) (lf 6510272537) (lf 6510272537)) (node (lf 141304224522429) (lf 884784) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914654638229) (lf 819734303461523472) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 837765194645454894) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 15570108511) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 7674647268860702900266) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 990899677409542212) (lf 2617319431)) (node (lf 89464347826477860678582280) (lf 117653515960344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132727140365) (lf 981884780768084022) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930637) (lf 93467883945996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 89619862126608) (lf 13892722831) (lf 13892722831)) (node (lf 1089971177395601554) (lf 138546787581976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 131955220676686) (lf 6241820755) (lf 6241820755)) (node (lf 138554908639444) (lf 6936804515414115024916) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5838675991) (lf 1135020366734786638) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1134992876326617116) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 828737104602660872) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 114361557975096) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 9664462864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 927837187193028654) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 97863783407666) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 1044938474622779440) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 981886979388424216) (lf 15772016811) (lf 15772016811)) (node (lf 113813078204559) (lf 102261024456762) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 909804095509233676) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072140) (lf 927831143905607708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 864776894657495068) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 138554572243056) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 945837292856688660) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 79169937670160) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 102265856147496) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294605) (lf 747678908379611156) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034785) (lf 13154222148) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 1134986279256850448) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 100063611633716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 936859779543466058) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 1098993765584617520) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 7748515317645549535288) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 837761893560287256) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 116553870311476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 6936642379230459625480) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 16107044888) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396644407632502292496) (lf 927847081589702720) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140753663541456) (lf 8117504218126684389388) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 102265520914490) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 10469605404) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 981897974907617358) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366077) (lf 114360618450986) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85835946946058649289785356) (lf 783705506442493968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 92367030583336) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 13154902084) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178765) (lf 15570141288) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 7674728343549600366652) (lf 4630618117)) (node (lf 1384489) (lf 963865983540641816) (lf 1384489) (lf 1384489)) (node (lf 59928820162635) (lf 864791190456238134) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255283307) (lf 6936804508817045258248) (lf 8255283307) (lf 8255283307))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 86321394720901) (lf 86321394720901)) (node (lf 11216124826914795094032) (lf 1135023662652096536) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133605092925651) (lf 1080969471739166784) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 1335416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 8043735265026314502172) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120868889) (lf 1135026961187274842) (lf 8120868889) (lf 8120868889)) (node (lf 1153060609606779068) (lf 107764085456946) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506572181645) (lf 837748701971038224) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 9298023799943902789678) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 16375513183) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 990889780730806320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 990902975944425546) (lf 10134560903)) (node (lf 128105521160329) (lf 138546787024920) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 1080963974181027894) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590604) (lf 103363488743436) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706439) (lf 1134996725959720976) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 92369446043676) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 14228062292) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 9002839851673342902292) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1080983768276009050) (lf 12282159239) (lf 12282159239)) (node (lf 67623924883483) (lf 783718700582027304) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855771) (lf 936823495659749384) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 12348915768) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 79171280273424) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 963865985822670894) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 990895278490615868) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 936856480001851440) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098951421956) (lf 3178861) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102816082649227) (lf 12885426200) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191291231262545068174) (lf 963872581281824826) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 76973062094860) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 92369916264488) (lf 114908697059465) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 1080949679992504348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206611) (lf 981901273039798348) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615675) (lf 93469628776486) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 79171279847440) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 864783493874843688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 891794096455729172) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 13288439878) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830169) (lf 783712100156669976) (lf 6509830169) (lf 6509830169)) (node (lf 116561454579844) (lf 102261024309300) (lf 116561454579844) (lf 116561454579844)) (node (lf 134155989721284) (lf 111057922941002) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522875) (lf 1099005860212703280) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7674755362948341383224) (lf 1335429)) (node (lf 100617059377319) (lf 92365419511832) (lf 100617059377319) (lf 100617059377319)) (node (lf 99739700883462732043010058) (lf 113256140750900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040680) (lf 9127198728) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 116553870311448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027440272) (lf 105561169952832) (lf 14027440272) (lf 14027440272)) (node (lf 7852679219) (lf 93468420816916) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 119857237147676) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 1135020364117508174) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 12616958000) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 9664102416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 864786790262145070) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297944732) (lf 13557555274) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178773) (lf 936839987327270950) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 1044938474891575356) (lf 13221568645)) (node (lf 31338833174537) (lf 1135002771930857496) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 12214599734) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 828737105475076104) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 864780748316999696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225610002451) (lf 119853210615832) (lf 63225610002451) (lf 63225610002451)) (node (lf 133604958691475) (lf 14362001484) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434528969722038816768052) (lf 909808493555744788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771907383428) (lf 113260637044812) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 9298113862040845713436) (lf 66524279021593) (lf 66524279021593)) (node (lf 1549304248956256280) (lf 1135039055815180400) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1056887) (lf 120958225186866) (lf 1056887) (lf 1056887))) (node (node (lf 8117288054694580748428) (lf 7600923328666862616592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96716463925156082222497824) (lf 119858445107246) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876647) (lf 91266713640998) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 909828284765110320) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 9003056057440805912656) (lf 13355835527)) (node (lf 1044936279962468488) (lf 100060658843672) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465358) (lf 864793389479493690) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 114358605185036) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 4496719896) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 756690507358601244) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 14362280022) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 8117450179329202356244) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 702640708586242064) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550600218) (lf 11274715176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 74774039224328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 111063291478076) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 954842292282884112) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1135002771931267118) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 945863680263340100) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 1098986069003108400) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79174032212100) (lf 3408241) (lf 79174032212100) (lf 79174032212100)) (node (lf 1540266) (lf 963875879145439256) (lf 1540266) (lf 1540266)) (node (lf 1712209) (lf 1080966172667281466) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 7674674273965792755724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 105564055535668) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957927) (lf 819740902141902876) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319253) (lf 117655797940300) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599003) (lf 103365233573926) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 702640710196887568) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026805) (lf 116559507521576) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057741) (lf 990896931314827284) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304157569216) (lf 127556905664586) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10805813393) (lf 10469212184) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 954868679756480564) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 114356457824336) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 9002839868166017318962) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 8560226100085774745656) (lf 1204363)) (node (lf 127005875314855) (lf 95661001654296) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 1135024762163740724) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 107761266884616) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 8053686296) (lf 62125695688745) (lf 62125695688745)) (node (lf 16107839632) (lf 954868682172563520) (lf 16107839632) (lf 16107839632)) (node (lf 16443662547) (lf 103364025614356) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 1135012670153392192) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 138548935098396) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553853078) (lf 1135023662652391508) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245757) (lf 13959299120) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186381) (lf 1134986279256490000) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 1080959575597154350) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 14093639762) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 8560226090190170095654) (lf 3326229) (lf 3326229)))) (node (node (node (lf 882786900221427845) (lf 3227993) (lf 8117504248913009967172) (lf 882786900221427845)) (node (lf 57728186064937) (lf 426008) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132727140421) (lf 100063611813942) (lf 51132727140421) (lf 51132727140421)) (node (lf 15772246187) (lf 81373255860236) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 927831143100301328) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 8053850136) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 983116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 1098959680723877908) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 138549404860492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 981870488727535644) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357895706) (lf 666607518017028104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 103366441533496) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615890572) (lf 113259361976336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 138550143057966) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925349) (lf 120952655151152) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 101162317971504) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 864793387331960856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 12483231802) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 134149814779916) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 1597464) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299797) (lf 8855220867485170778140) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852433477) (lf 16107044960) (lf 7852433477) (lf 7852433477)) (node (lf 8121131113) (lf 909808495837659156) (lf 8121131113) (lf 8121131113))) (node (node (lf 3825410057) (lf 819734300642705424) (lf 3825410057) (lf 3825410057)) (node (lf 103916399583387) (lf 100066832859176) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 990868890211549196) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 111063828348996) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 981863890047156240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 12214255668) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 909835982755938374) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 111057922768944) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92368641532036) (lf 3539313) (lf 92368641532036) (lf 92368641532036)) (node (lf 1540236) (lf 105561169854488) (lf 1540236) (lf 1540236)) (node (lf 62128917192783) (lf 12885524544) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 9002857861673805905932) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936836693155233932) (lf 12215148598) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 131948912312396) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250203) (lf 114360350015526) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 131952670539816) (lf 68723570860085) (lf 68723570860085)) (node (lf 51132995575837) (lf 12819185706) (lf 51132995575837) (lf 51132995575837)) (node (lf 3285391) (lf 120960238452816) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 963856087935844376) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 622644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1044956066809110620) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 7231970454783723536440) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p30123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22443d14295844a08ac3038294a2ff045409f47b18f62071a8bec03107cd45ee2e486c08f8322443e047e191221f828bcc05503bd428685082baa2ef199c345517580ca38b20dac175036945ce35b83e7101222228b8c10922a945be0fc83caa2db1e74444516b80aa459c114516980ba18342075167819a032401243e7879e0f9a89dcebb1f8a061c735507982fa41e276ac4cb09c6137c76a431f863e44ec509831b16bd44ee198913a863f29bc615831f16d545961d880c50275458e0b38192a2c303040ef47ad8ffe1eb28afc6030c4d457633186610bb1456e428888f9122223a8acc6030c49411676d84cd2089455e3a2874b0e5545561e78031025e1e7c1f3515387ba0f5c28351518ee21cb28a7ca9100ca272a8a6ca9f014625ca8a5c3db0c7e17621b7c3ad06dd1f2e3f987caa29304542604075803601d28a3c0510455451630586070eb10db6131836c8577081415d5143854a2eb225fc3dd022a12fa8a0c6f906dd43463b890d0a27f1dcc1e4513d87ba12fa89dca55063229ba89cc5f700921864035913790d61e2e425878aa26b081c3018226a26702ec14551318b7608543c1886086e30eb41b8512f875a1be41b8512d8eba1ac438b512b83ee02cc07f429787620a5a894c3ab03f20f12893c2930cdf19bc33585d887c70f3c1f151258406020c1304d058a52149c6704bfd97fa341474284351d2534165fe8d0508663a1a745c5e107cd341621c8bfd9d1a3a2c2258e8097cf2ef464582a113952f765ee8e2d01be39825eec0e101c63822529ceb102b638b2526ca53149a2ff45ee833517cd2ff618d832317f929365298a4d14720c7451e4cfb99f634142b18cfea2470eb434e86a106e5448621d8437208d447e0179118a23b080c0448260a2371b0c34f8502a23317941f44809909620223cec84b0f3904c61e7844d031242b4098879f90161fcc3cf51178b7e17043824e918c1a3a4288ac7730e5d21de44d889d10ed444e06280fea2230e74887c773079544363b183baa21707ec1e54733816602b43998055004944261e784410bca0f92883c69709c6042409782bb02061e5a882c15b09c604ba3e8c08904bd040e44a87d081fb040c0e680fca20708cc77c42f3874e0bca880c787100543fe01683e4a1fb0f6402b80d1081d43ee17b8e90a1f3024421250f782ee05cc21250f58b4e4244012817103bd1f3645287cc832316742d7819121e7213c878c89d0f4d1bce37a86f30bb143be0fd80c5020108a61038228a11702442134e91840e422a744cfe3086a3f62741ce8920823a0c81c4e899d1210dc21a8e909d1341342278e88879b0eac1e650ed8bd21892875c1c301cd43a637b858f0e5d439e0fd81029d0710f421a8e8288e316a40688470a1cb024421450e38df612cc2ab50e18b1e0e7c39850dfa1be41042268e90a1bf112c2288e829d1f3a3c829844f207d435e2ce81f521ae16bc86ec7fb10ab215c42a50db83f6040286cc39b0e59435e0fa83bea1ab00e48518024a1a70eb438090d18cc21d62867c5a5075a1c0c3ac43f1807a0fc2866c6ab023e0b1a865c0c5037f07ec07c41bd837a07240df413185ae13ac0848130a19317ec02583fe8f0f225c3c350c78cce1a3a862c039026d430e07980b6a183044c85fc039035a04da85ec7710e5542ee38684510c9d42e63bd8800a16f18c432550b587ca193c858c80510e3222c43846b98e1e1ae23e2d0b10f8942ce36c81530611206640c90b1912a2002857c019002601da856c5e7006213ac1f450ab89ae042c09850a98db2054c28e479b90e61e6a053c0a70f1f206444a878ea14f00ec1f850a58cca1a3a0a0c1cd03960a5c3a8830a8277199c14b407f8282005409d407d80fe004403e465187b64292326c60304960bf402c822a8b6719442d9864c8d23428c09b468d8d1a1d1c34850a58c7e026c21350a38222043c0ef50a18fa2225444044718ce211c284fc3b10529418e2d4867108e91cce0cc81a5015a077c08790628e631cc43a18732a0c7081c05b80250332069483150878416421a3dfc5a908e11e0e3c187be902b212c40a48758e821a0c45188a510e9203644a88188ef71dec40643f387ae0fca84ec8950f8920d621c8fd28eff1dfc41a48658bee0ff23bec77d10c9426e30c85b90d69203e3be880e87e717b41f9509987ae17ac1f843f389fe0fca148c3b10521425e1eb83f08f7722543dd47c791161f1a84ac5f90c31424e429879390f61e4a848c14d02a20092847c14f029600921e5c3ab0795423605d82a101d1422e02e822a877b0e8c1de4c3382260b1a363c07100e60092361c6c70b821b0a529d08918660cbc18b8a5298674224619831514fd42261948311064e2972815c67d0cf640aa843c1130d420b1a842c1cb03a206ea841ca9f1a02149c67b508182e605dc214507fa0fe406c227900aa0ff10f421b9012a0fb07340e981baa0f70bdc19f5073840e172415f822ca0e341bc83890731eb941e63a4874304d20dc2837d06f05b60b3479e50779e2a0b6c79450758e921d0c0ba836ea0e70b4479650719e7e41be7a882d51e5540de81b867b0cee3f1a81bcfc90cfa40da835d06b20ce41b665d848b137941ae65e906999be121c4e45067890a11ec662506580aa418e02c81dea0c30a8c1568990a0bf00ec1fa505d807204fa82dc1f50775) (ReplayFast.packedGroup 6 0x98c1e581c9039a475a903c74d2371481615e8024a4071dd4885417382e205cc363520184c644ba8e9c16723a547fe0b881730049474e1c091d2a3fb07ec88751fb86020b1a3dac7930f6921164228822a3f305c409981b8a3ef1d143a5872ea3eb098c13a51f3886e3f528f8c6d10eb147be20991ed8cbe115a8f5c6a50eb147a60fc91e78eea0f2a144c65f051147960298076a3c718f413851e182ce0de40ca40838702020a8efc0bb0542039a8eed0cd0ab5476e2bd87610b5d476613187430e8e0dc40e991b8a3af46e48eac74d06e1474e3778356a3a3156c866836ea39f221c3fb51cd818e44aa8e5c03b07dd46be2d391ae8a7f1bc4209853ea393099c32051a980e602c407e50b5a11e0c2a437c0bf08b11c66381855a8d9b02c405580248cbb156c2ac84ad0b31040e8d4852081071bbc0b383a50af61d840f4859d109a213c3f390f1110e0d5c1aa8193032a1c6438b90b5010618cc34b81090146192c437909d0206216c12f82bb0d9a197442e51c789160ab48cd51c58b820b1a8e1c2a1017646fa8e0c039016d46fe1de91a301cd46f60618100a37703148dcc263213d46a686683729143191c3af858302d21bb42098719235214fa3d6c7ad114146de0b786f106ad46d60b7853ea36709c413c51b1818a44aa8b5d16b0b5d43ae8758194a35f1b643ac51ad8c0608a28d5c60d081946a63f9889ea34f1d4428f51a58eda0ef28d1c7950ff54686062909ea33f1dbc1de519d818a46328cdc76f077a437686e85aea33311047325197832a43cc2d751958dee156243fc7fd10fd464e0518196a323446403c487d90aa21f28c7c0c504c64636333909ea31719c484f428b8cbe0a2a8c4c6010c4d461e2f583eca2e71dfc403516b8e3244ce443884ea24f08ec792512190121eda88fc7cb0f714466026804f03bd44368478308a20f071c42f51058cca11ca881c5e722e543fe78c85e71e51437e3338292a1af1fbc42c50d1823e1aac16450bb8022006c09f50b58e2e178c38c473380721cca84dc3cf216942362ef909a852b081c14a505b8762449a822c205220d06460f481909d1f081c8b54e8b9daa4112455d1031e3122a60159104914f178c85d48a58746435a451d0df1d1d227621e91209137113c88f4897805a3a2a44ac6f521a122461d4913286db0ec41b6488b8746443243dc3cf223121961e790fe826300c409847d18c6a1f4242bc7750d1d05060e7814090970f4443243bf87460efa144c3a905110976101825c84c3080c130425f8406097a20ec3d30839211e0f8908c8b5f16742d743f987a20fe21ffc3d107fd0bd61d382f4842b080410a42138402084a145c3a905150a161d4828488330f4c20c42f1874e0bc2177c3a705dd0d4e1d28352850f0ea414347ff8746416a1ddc3a307750ee61d183b8876f0e8c1db43e5879e0f921f0c3cf07c10fa61e783e8894f0f5425343fb87a20fea1fec3d107f910061e8840089470f5425144ab87aa12aa252c3d5094914fe2cf853e88af168c22b47b38ffe1eca3fec7ff0ff91fbe3ff87ee8fcb1ffc3f241c790ae071a3d5c8570f55209e42b88268fe7215c423479590ae1e52007c7f3001d1fc63f987f08f231fcc3c8478d8fe61e3241bc84b106d21e643d8878904b21ec41247d991221f62443c89d1135211644e88448fd322743f4485d914a21723c0c8a50f01208645288208fcf22943f347dd914a1f72439c873110d21264398848908321cc420482d911620b240ec88b103920f644b883c9057225c415485b912a216a3bcc8950ef120be44a882e8e8322ac3a04861914e1d0242fc8a90e81217645187408b7721742dd485b90b616ea3dcc8610b751ede42f85ba838f1edc0e347b58f6a071a3d9c7b9038d1ebe3d981c68f031ebc0e3400f8f02003a3bcc779001d1e9e0f4859d0b5e213c44e87a702ce064c44d86ef0e2e213445287e705ae0d528a3c03d09f60fd21a8c3a506a10d561d2835486af0e941ab44598b46116220bc3d3082d106e1e9841a882b0f4c20a44a987aa12a289fc3ab227d417e103914687af0f5c82f514b8412452a8a0c3ad228145261ee9148a1f7183487d511d8c6a4472889c1fb222543de1ed90f6a1f30f6c87c50e587b64392856c3cf2159422e1ed908aa1930f4486443f187ae0fc2853c3d7214d438e2d290e282770ec409d429387620a4a14cc3b1053111d62d48474a30b0f6c82f45538b4a154a1f7c3d707dd0fd61eb83f487db0f5c1f6442b87b610aa212c3db0849108e1ed84229867082c619446f8b5211ba236c5a908d911ce2d48472860f0ebc183430b875e0c2a186c3af06190dce1d6837286d70eb41b5422b840e08aa113c207044d08b6103822c8587082c16142c784160b1a261c3dd098508961038224881b0f6420645218b4e148228fc5a70a3d14762d3851c860b0ebc1824309875e0c22165c20b05950b1610582c48593082c1644271841209c2207c3d9081d102e1ec840a880f0f64203440987b21022213c3db084d10a61ed842889830f7426045198b4e146228dc5a70a350f1e1d583c687930eac1e443c587560f122adc5a50ab5155e2d285568aab16942aa45598b4a1562840c3db210145a61ec9168a22307e488850a98b4e42a2866c20b219942ce1d790b2a30700ec84c464d840e19321f9c03d07e546062f486c08f47)) (q (ReplayFast.packedGroup 6 0x36b46c98d8f1b5221ac30c8d9690d700b42fb8049086a0f94400880b10061dec3c68dba8c3300b42fb804907a208146f68d7f0c66148c43587b70c321a4c34c8d9d1c0a0f94400880b0ef61e341ff852900d538161d783b10896113c6d08d5b09de150404884c10852006c3c5c5c70459148e01685f7009220543c5880907fe01ac29183e69bdb0eb41d88dc98c7e026c1384dbb8efa0ffc03585290c3135de2fb83d11aed1d3e217864a856b36c43a785db0bd617b41d883af0b7a089c11683ad0b7e00642e0801b0596010400882b507dd35de3bd885b109618d43198453084e37b215ad2f921061d4c0ed851f045e364c15a8da50dbe36b215ac3ad075e335c4968c5f1876143c6d283d1075a0ec413885f70c32218c3bd884b08a6109c6bb8dc91c0a36ec15a863310b535de2fb861910d221cc6ce8d971b52361c27a84ed08724bec6bb50838ea6076c28f8a99a10633d49448a98a60f420c9838a9899ef18d420c474f8e9e420c67b530d953e4c269848c3ea107143484185250a522a6a985c5c7084d4c2618d8323192d33de3a787531b624be40ed851f153233dc3a98db125f2076c28f93078a6233d23a7cdb107da1d3c84b516d82120b5c97d916d11514bee2ef82d725f54c163bf8812a60714a429889da93bb27744b9852713c944e62ef86df22714c062d180bf038d4bfe4af831d12c54bf60ad806a8e9f0ebc1d88011002600f401b803b045a171c3018d5b1ac61d3c6a052fb8d2e4b9a3a7c74f0852365c21d8da51b4213e497d474f8e9e369497dcdad02b61b7c54849bf937e331423e89c68e9f1d3c0ea84f309f2155a97cc3af07624bde306805d04594bd62f583f0a5e701dc978c019016d4bbe2f59146a5db17dc1fc52eb8a824392974c0530819106e044863508354b9e36f84e30d6d4b8e2f692e2a5cb1a7c35f52e389f20f5a970c3ad075e047c35582caa5bf17ac96052dd8bd60f5a96dcbfb05422e7a96cc6a105892fc61bc8bf0a5af13f40d7807ea5ab007c09e51258c664492969c69f25a317a43624ae5835e41721bdcae715ca0dec57845b78b6e1852967c5f700920ffa966c60108194b2e34c810d094d4b265cc82a318114b1e27b92c5822a04f2961c4e1025d36c61d783ab067e29346d852c1806e425a95fc69f22914af61d783b12577014411251058926441295cc38511154ade1d286ef10b94ad695a8bf306f62faa95ac37f070a314a8dfc76d03e20ab48df52b18b92102c95852b38412081c14952b1897a14828f5c6a923d54abe36582b3062e0bc2914c02522ce48a2956c0a303ca0652955c5ed214d4aa635d86bd0cdd086e84f829704ce086c2ec52a783a2156a8f6c0bf23d94a963a287510d15490e2b186ed0ec207a48ed838924854a8e0c087030aad4a8606080c30049468e8d183bea53f059c3778354a25f0e54897529d8dae0c3294dc7610ac616ba94cc39907954a5e2bd8194a52b1f843f55133a2661c6a949ce1b1e9a090478a5291a122147a86ac08f04124352947c6cb05e934165468d0519a549f693e8a90a51b413c5bc528b82a61482504c56314112a268278cd70a622a22827c5250a4e2a4281dcbfd113a40ec227904ea51314c48415287823a04640ef4b418aee15e42b08b40a50b00dc03d5283895a1462940d2810aee15ec4fc5281954215e4504527f88ea1252667c52d199d49f62958a86966f15dc2bc8571166d49ee0f683850ec60c9c1dd5279a4f2279423c89d4a4f3121c23e8d10a4ef0eb40ba81dea4eb05d41b852739376120464d527193d6120468b51fba0e647ea68acd151a6149be33880d108e548ce0a49232a4db491c838521d8fd21fda8dad21d07c9467e0fa919e8de31bc48da526b99c232fc4dfc479090e26fa934d2691a62419c6805269a4ce345668184791a29499e2428cbe8c5718ac4f289e9090a2742932c175228118ae31584870916340a315cd3109123402314c6290b7a18aa875c1e50f2a1eac87552638146079424391db2126039a900c175240149860a486cf038e1f8c17947b5819a088414b47a58f6a039a06dc4ad0a3903660b383a503ca036c0c780d901ba1ebc3d1816081b71ea43d287a30f02036c0b05253a4a605ec1614215808e085292fc4b50a0548d63389234a4bb0a440ec830ca4a7433492982c4a4b7064c92cc1c102c11e863f487a0a4af48ac0c95255a4aa2d142c18d00a4ab15ec2bb8b26a4a71aa42ab5251806a01da927c14b0609493622b8825904a214a925c171026606da924c2b306a949060a49240a48f044c161524582a6147a921d1330e2d49062d083a50d9e0acc91fc2f30fca1d0291ec0bd01762f228b5c76122d548ee89985aea4730a5c10c8221068148de8b38296a46b034414b52338d9e0bca414c01b026d1ace359812b1dd51ece3d98828a46305ec0ef522f83a61efa912c339079a1d143a39224a45b1eb40ca522b8f561fb23d3c57b0f4d48a6132909ea44f0e943f3878106aa050c1588308a447085c14982910ea2488a912c217052e488e0ec830aa44312b48545209871a482290fc263231703448c54791814a1e44405521d8c32486e3be8802a43300d488c8024a42f074c0805215806e0fba909c609081948468788194a33707d48cd4e899d123f3a907c5bf0b9e1b12902c269240948363d587faa4171dc48635209a3b2) (ReplayFast.packedGroup 6 0x28265008a091405185e90d86169b170bdc83982c69aff4c0c4ee49398096084a491c6031b3922a61e183a090db1b2c91f484b90c220e63f483548f97386416b8e0a8f731804205412f825e0fb23cec6df0a651e5e35a86470c251d3e2e3822887ab18fc214412f807600dc01e85ed07d617ac09784cd07a919161cf827e8b6f16dc32440a5810a10f405244198b2616640bb855a87ab132c75743478c6219dc3a7412f8026362c0978e0b1c7e3ab42df8d8f1d5e3a9c1a38ea31b06365c75243478d2a32d421e8ea50852109c29c84531096204c3bf850f09450b360428631083104be2e085bf0bb6009c00a80130022042c6c98695025e389c70382cd1c3a0f5441c882f0f9622043cb82d71c320b241a38359224a38521eac4a90a7210a46cb8e20825f17042ed85bd025e0f5434a810b0bb619143dc82d711521e723dccd8f0b7e3cd43dc8831101e32d421e8f33084e116c2298f31109717dc02483fc8f7312a429c84291b2e3cca3cec8890f2d191634a8f3b05ae191444492e68c8b042c45443d58b7a1914117824304760f547a78d9d1e050f5634a810b0b8216fc2ed85bd059a4714164823b04861ee41ea42cd85be0b340c388890f3a42aa1eac3d510961f2441b84a70952143429c840d085224e2425cda105ee4a4a3dcc049196a10f43dc8429084e14e422984a9260a212a3dccf4505ee3bf2322c5bd0bb61a5408585c10b7e0f5460182df05ba0b1c1648da9102e20e443684a70952143429c840d085224e42fb804907fa185c4918cb508261ee43228f7892730d1c7a18f551ede3dac17b8359087a3bec78689390bf235fa6d4c34705ce1f2c3c182151b420bdc7a78f3f224a0d647854da1868e3c0c8928ef706b23bba3cbc69525cd04be3cb812e91531e74454479787aa1a543cb8c029b3b0bdc11547998df21cb210ac5f904291e5e16f82dd058e0b2472e8e4f1c9a0b9c17b83591c8a391c10085f90476011c3199130825f04bc3c3c2d71c9504be09782411c9104be34a810b02b604bc3cb8799105e1e1c253850d081a1b847294d939cbe3e4c71480131b25365e21e8cb49b27363c08585bf196a3e1421e8f7b0852109c6c1853908a63dc4287804910964c142524d8f889232d220cc43d0831363617b82c69b173aac543815b1c49361e36c928a9b0716fc2de845b081600642134d6384d205f41b54d5b8a8245224d2c10d1349350639483a0934b1a64254485fa602217a327c4350c62193a3cdc44b10f51e2622d80910a82109235cc5bf0b9e1afa1f4c03325e50ed600a801f016d0e2e1f490b10c950b3626b86950d710ad62fb8616840b1a7c89e41599b620ebc1d882b5040a44d41268d8b071605646c782cd005a3502166c3af0762180c116801b0032004489a824d0756360c6d690871b0e1e246c682cd076a1e6c4d280d5016e06bc6ad8c7e934b0ebc1d89135049a180c1168d41008208bc034878d101626946b188650bca36a26b1c3af0762180c116801b002202cc6ad84fd0271356e6d0844b1b5126961d589948f37360c1da8d4103ba073c1d580f9216e26ca3c4c3af210e361c6a083ad03ba073c09b81ad036203e485b8d5b1b4211344cc89ad056626920accd8b1b1e0ebc1d89135049a08bc97c8d931a82358c01681590dc21e243cd8d9725860b3c7024d978212042c6c392e11b390e2e6c583af076244d4117824d25f20e2c6c785e71b2635046b1802d02b213ac37087f1a2020f9a1c5cd8b1b1e0ebc1d88603045a006c00c8041002244d4117824b049a420c6cb85e71a8200b41f38da5101603543f8838b216f360c06e8d5a87171abc1d683af016e06140d6926d1b1a360c6d083b50e220e2a841c5e7075e0ec4301822d003600640208011226a08bc1268d97210606bc05b80d51a8236960168da4a107179c6c18d411ab600b406e8da587ce44040344d97898a04f26c5c3af076244d41258d8a9aff18d488f911c80d71e3403547c58f8a0f92102c2b5040a36942f08d8e840b0ad41028db08f5f1f843d74d7782b628fa15cc3af0756293415c486b89d645c2370c04900d517c69648bf28a47173c36042b9867e362a15bc011003604f2102cd8f05724be46bb8d931b5236942fb8697040a0f3c1d683af07621b846a08049005a148c1178225044e00642e382711afe18cc15b87b71b2e20542f884268a4717dc10283cf10d6365c6f68d7f0c66148c3db46e18eae1d2495e82490d16360c6c586790dc233926bbc2b91b4a4be46c98d871b524b842fb83cf075a0ebc1d88d9d0d2a134c6bb822d0b8e1724165801f022609c46b18d7f0062080c319912107cd35de1e783ad075e0ec40208019003601441658d410b9e225c13888011afe080c6bb42b9857238166c383ad075e0ec46ddc2c50586172400d822c984f09c413b42b985723692433c08f04e118660d982768be3114c1fe42b98be24be41d783b11b1e35046c98dad1b524af402885f7045e360c11686790b92185c431886710e20ae46cb8435216d0ae61e782051bda35fc319885b0572192a2f8c20525f20eb41d783b10c3208bc11282271b1e364c6d68da9008200642e385c90be20f3c01682711afe18cc15b8d97084e114c425877b101e20042dd886505731a647028d9c856f18cc1e78205075a0ebc21a808907ca200442d877905720adc6134619a5f2))) (q (q (ReplayFast.packedGroup 6 0x3e445998aee9f2304940938c1a966704a45994f3980c2095259acb450a5a2cd2755ceab1e723e429d2cf851d4e0b5c79a53a380a611ba79cc2d71e7124e629889c68f7b1ef449c53a18a5e33329cfd27d19bd4d2e0bc934b06dd4e7619f8252a7370fdc92253999f0209047115397828a4c529cac5590aa605ec89e53918af24e429c9c76f272343743ff488d910e22329c7c76b0f4d4e3612a821727170cfc12c538982a208b29a1d3430569224e01c8892a70f0d8c0ef53858a62322a9c1c11b03bd41fe83f8e7b1ce610d473a538184aa4dfe10b833e8bf717ec200487b886a21ea9bec15306154dde00d8076a127424c07249398bf624e2447c11b26bd1c6e358875f0f521eac447889f225a1c6c39c9376a2b71ac48ed915b0dcd496e0f2857b23b643cc428884f01ba1e8c878925aa6f70ac41715379823e140a879c57b23b643cc0cb53778cf21b9a8b4c7610f4d43f68b490fd05214dd620580cd05214dce9b1805d0ce24b229b8c00107c94dbe6988ac31a53149c694536d950631fc19a8cbea6d705e43635369847e08c47804993a6d2264c4ae831712bd264e191832f13254da64d48c0b062a25ca627cc4f18162f941918a4a989f313c197831714b5313e627831515853e6681590210cf2407a71ac059045538ae7cc8e35046a38aa7ccc24104663e627b8c23d0462384a798c2d71d2d3a8e7b88ea305ae3cc27bcd0d106193d9e01b80769cbb3d9c72e84371ef14d9e5ab8a13024a2b3a99ad3351ece110c72e4c9f8a5a327a9b2c18106e53d7e7af8f791ece10cc7c5536380ba08a29b0ce13046a38929a3c047267d38a606493468f971f2c714535f86b60b2293ec53119c9333e667927c92e314c44b8535d99ca337c2988a8ea4831bbc920535b8a62302a776ca250a622eaa770c531137119f633e8ee09dc7301c2988a3e8cfb19f433d8eec9dc33b8c33c8ee0a6b3004c00c807aa6af19340ef53559c52038c7c253539f0a0b4479a4815886a426a3dec7bd102a43229a7d3530cf64d3a9a9cf8f0cfa3e0a9a8c46100ba102a9a7c6791f014d36400877b07fd4d2e08b81dea69306c403f5347811e0a42449c7570eaa06b4348487990f2224a9a2c1d901f14d0e89b80689eeb07ec1e64f63a50e130a7afcf751ec610e47af4f75886a112c7ba533f805a4cfa9a0c0530f714cfe034910110c94cf62628da4a6770314148487990f219fa99cd33926760ca41938ac2a677302c19a8a4aa67332bc5fd832f14f94cde14786729cab07dc0804e519caa3d7c21e8e509cab113c21a8e54a66b11042248e50a66707240e980f8a66311748455103806213ac34b9102a65f014c205532da19a147230bc61707c94cae318909aa65307dc07c42bb82120aea993c5c10b7a0bdc6ce801b05951cce1038732a36b17848da5229a56648a210dc66f043549862d09260a473033491c509b8bca426a839c5e320e5365e21a8d96a3f701648fd529783d24a5a8e1c1f123851ace2c086b28f4f0dfc3d3504585ae4112992c4df263549b608d926c832b15940ca51ef8bc245f2850c2d72141193e2f2864e868f17741a34ccf8a62333a29fc0bf23dd05be0b7853ea3bf07c48ef51c783e6471a991c77507994af60a792bc842b08ec10a529f87024a7a900c3952401476e0f491da91370f3c44d4897879e225a3e8c2030fa11ffe3b787fea57f13dc95f5105818e4412990c1c903a603fa631c5e110c926b64d68c670902318a98fd293047e38925c2cb8509022e1a98ec4e107cd4c6e2f383e6a633150421452458db2491298bc5fd0bfe1d6294cc1f925314c062c69300a62b1b2c17953138726098c6d05311811e022c84f530f8b5e209422c5301895a4be297dc01f002a03d40d580b6a5f305dc2ab52f38ea21d34356915ca5cf172c2e18622a5c307440e581b6a563006c0a692b0a593181420552c380ae077a95ec21d06154a2e11e82431e494a260fb80c303bd084e2fc8212a4db075c0ea923fa3d60b222d4c5a9018e077a582c1e703e207b44ab4ae795ce2c145fb812514e92c16095812714792b9e4fa8ae702522c12918c2b305c5486e31f809b0b1e10a28f0c39b23f9473e33485d8a38b1d343df48a58ede22922a4c0990a9210a28d5c7470e9a1caa2d2c5a5246106560b481e9032945c60f391e0a2630c7418d8abe85771a5c15d512f8a1e4b2a892c69f098544860288076a23f00041f350c38bda13e41fa50a182121a5c85092faa16f098c89743d78bda0f5a855c033011e430a35bc4d70d6d36b68558dad149142ae2928531148d420e17b82c49b631adc6d886149a5f1b7c35a46438ac234ba309c6430c2541ce38686b4827f007c09f4f6f803e04da7b5c113026d0ff622a83fc8f671ecc22b4f55904e115a29ec53d0a76441a786c05100f53bee3508eef82260b22729c2f7210d393e2f692c087fb012c2fd83fc9b53169c2d48da89c971a841644e4788f211fc54e4aa5952a12145524e27861a0cfa710cac114921ac455f4a099412388455b857b157538862b2856f158121f635086c0851302fc144479f90fa16ba096c79f0259386629a8e15907a200a703c39f0e5d21f643e86829c0b07d43b786ed0ac60e1495c91cf0e2d36c643988689b5b14a460e4da980a610226d0c70303020dc26cbc631071717941c54d93840e094a6c7c05d2355) (ReplayFast.packedGroup 6 0x508c2e85457897a12c43619456a8e70f6484b83ef0b8a095402e8d8f0d9a12c428e5471a7b250b42e284050d99518e0fa81e903de27d2a27d4470ea2513c9ec942d0b8a1184a3180b101565132a37c7570eaa1a42a36c63904e14b9e2d484949c4f338467186b1180d12de3a39447096e03f49f691e10eae1d343aa875128da4c5c9ec92e7285a51748d5872d072a34142e285c128d210346c7801b04a20b2471354698166147420286cd096251a2a36c4b727da1d446829447096e03f412a91e104b20cfc10e820727da1d441ec8d8f0d9a1474a35c4b1280b333ca12944b28465012a34c4bb0b2912dea2387470e9a12dc395944f28bb17a49ec544fa8ba11843a89463016202aca278254a8cf17ac9ec44b7a8ba031ca3284b708c21d44a3180b10156429c2e2944ca8cb07dc05980f89ec7491454444b7a8ba11848f094470ea212dc2ca8f6327b24b9c2e28a890a3212ec28f81510d9a4d127b1ca8907ba146425d851f248a05449a2833f1b261b3225bd45d08c2031c8f094470eae1d343aa87470ea2162ca3180b1015603d425b93d90bd217042e2872d2522224c7b18506896f1d343a38751096e1cb427791538a322a2225bc7291126454c12a825928ae081c19f907b043a12daa31c751268a3412a30c605080d4d160e59344a8bf030c0a7805ea8b7516c561545da88e1252804c01d0032004410e908f00bd3fde1698ff69fe7402476382d71fe5516e53f82a31469516653782a3144d1ece5cc87b317fd515e12a85ef040e473aa2ac05d259151463a687470d761cb2a25cabd14f60a8c51854478ea219943319447016202aca28945521b64fb4a2554558cc619943a8868504aa4ec4a2754518cca198433194510d1a4fb43108a8928a71d449e8851f279e4b2402e8e2704a15146a2386630cca1a1412a93b10ea202c4055944f840e5136544929187ba4a42160c20b0bb20b043664aff86ee0e0c1c28afea7db072c9f654478ea2511c07c81d90cca198ca25d41b1a09512613c827f072609c2583ca7b03c62c1aa23c0fd0d0a198c332875103964ec4682c51f15132a24682544594de322ca21c531190d51066678d04a87f0cd41948a3ea81b1a84a06543d841209e2a1dcbcf0546328aa1cd423190d5086a108bcca847508c66f54378ed21db46725435997a0a8c5d84bb58a4a2ed20cbc38327ee48340cb54339912321c23f8485191d50c65de82a319c950be1518bbca85b1d5c3a687550e8e4c5c9ec85bf0ce531d60b4816718e950ae2c1856f19f14cfe35e91aa8d67179499f45d583ce0e0c9fb920d031d12de3a687510baa1ab425b80248ba332746568bf90d662c1a2e5c5cb0ba12b8e1c1838515c5505e3ab874d0eaa1d1ca0b54298c6e109aa13c0c7092950966988cab05462f52a11c2a31771508669182a319412e163ab8755130f023404581de930b2e144c384791309507e008801301a5507608d835b0585506e02b840aa8330acc9195417a28a08b2a0ac5fd0c0e095aa09ca030256292290bc1c9242d504631b908aa81f140c285869f0d8150369e785069903321c6408c7ea563198c33280fd265e1d448ae92b10a3e4a840e580fea817198433186650ea201c4997940904a64fe41165409867e09246c38153279e0c32a03c1d306e55016298904ea7e304949f753eb83964faa45dc74d0e8e0e4439691e70d4207248a048b98cc619943a8852f0a5222ec45c89c127e2270aa01c5310cc619943a8852f1a0a4f444948ccb124e5006257915ca7ff050c1865295a52a0d429f7c6ed0ade05a49f753fd8a5e33c25cac3231729413e2978c9c86a7316c6718c37198a0e941a94b59824e2d6266bd32f199e413c9e28cd69567149455953fba116156a9eac58d27a949761048207041649729fcc751257a42cc0a992c9279e14829a8c60526a14fde0f3838307754fd61038250a7e712e43565231828a48c415982ef0fad4fc69e9915ca7df064c3d6c7ad22594fb60ec8100a7d7076407f53e986fa03629f3c4af0a394f960e483caa7c708b412848798eca1ac432388790dcd17462e88672a7c31aec3954307840e082c18353dfa1a242a29eed2b70dde0e0444c8716a7b717f43125257a53e0e040b39256a7b317f431153d786723dd28e7c66d239d3b9e77384c91db14f5625992f8a7a712bc9e8c51d0a32054420543dd87ba0f6428c53cf84160f7435585d8a44b0ce49128141842e05029e6c03300f54f2e2bc85aea7930824103933aa78f1ca436153c5895e146298fd31f047a4a4a9e1c0d303bd222e2bb838521ba222a9e0c665092d4e460fa838327214efe1948a1e908b0c9c605416f82de211429f53bd8ab607442904ad182522b42602cccf199614bc6704bdf8a6233a2209c41320611ece1d48c0117be301457485a3017e05143d953bb950611e45424c8188f232029dcc53117114ede9808ca4a76b10442ad53b38fc20bca3d9c41302d2078c3d953b1a6a24cbc12a53af9f0208d477f53ad848208cc78053ab8ede07b42bb90dd24f549e693c89d0a75314c44cd53a7a74e2f0c23e8bc6a74f12042438bc0a477125c3464f91824a3e42177c7dd05dd44ce00f801b01a521b62bb923b22590d4e2d186ef0566051443642ef8fce0bbc1418352a1e7054c1864f91871243ca5c2c48717092cce3b386b10af6476c1c4913295df)) (q (ReplayFast.packedGroup 6 0x12e02585faa22b00cc03b49a98bfa1884330866527f123d633286210bfa1d448a18c051512500c1ee93d111ea50024d0c9a925fe0cd419189a0935326ec4b9831b1351267e3b0930e92ff0e6c88a497792fe0e141c3897692ff25fc1c1899ea7bb0a840f8943b13de0e1c51b48f5923a0a8447a50d9a1b2262a02fc40500bd4b6e96d82ad054a2e5a86cc99d05462652698cbd5054a34c257acce5054a2ef24c6c74d0e8e4362449c24f0bfa1d1c3a88893016a02b494c898d0c4219843328af52286500c544892f07ba51ca57ac7472532101c205815128a526363a3889325322bd43a38893253226329ebca27277b0a8453753838d624e0a958c98d15eb4ac457a498d82c226cc4c689c89ddb35fc4ee93bb0a4a25aa449c5fd0ea2224c9de86210cca2a249e883dd1dda2a329dec893269705849ce51438bfa05844b8862112ca19943a88a8907ba4f44776906194f60a845184eed999e2374a004caf85422ef253fcbd5054232aa4f1ca7f054228d24b8cbd912e22bd415682a51dd925c6657897113c532be4d9898d854626325ecd34b20c232bc1508bd8a0c341848a1534ba69627a2561cac3146a0a944b953bb94622af4152896ea73b259454782a5144d2b8e9ce82a115c62e729cec99b070625ea449c5fd0ea22a241ee88930c4219949e89403180a12bc497915ca69741844dd489395120584a16946728ba4e7ca128339180a4bc41cd83c10cd21d4424f934b08d6224c9afc5070a1612b42cb52f18e8e09dc1e5808f25e14d2e28f928303b2439423752f18ea207240e583c10a3a09dc8669446a5630ab41528ba8979f2f345ea8527179d2f3629885291799469e08a85008043005c01080b6a2c30cbc5f9510d97720a844e34c4780224bc257acbbb054232222e1c74d0e8e4f8225bc7570eaa09e412c8255067e0bf42e181de86a727944f5857b12f905861a980b30e8e4a6425b807102c219949648a8915ea505c886874725321a149ce4af580e2199496486610cc6054c6238af4a21b4fac8d34ea98e9a1d449de4cd7a7762a32623c64301ee03bc07987570eaa077c3d9827f0b870d7ca1a4353896e05841a9874727ae01c433292c90cc2198c2e1864315122bd63a8940927f1190e310868c8b871d1c9eb85c30d0a502c54445c381e650f407b80ef00e61d442e186430f662bd4886944b22c12bd62e0824928964d7a1a9d45b06a527ce4fa831d13e5190e13f80ab01e203ac9a5435382c20d4c54886650e8e194c321910b23c20e3457a8767277627dc51f8a930f4e298257aca0314b22a8c54d8e21158229a436585a30eba4f723d9c0f304f1190e0b083531522199454689f714de2a0c3b393bb272228fa1a9c4b700e2058433280730e9a1d1c3298cd7221607ec7ba91e1071a0c3c127868d08ee03cc077827928de1944a36943522c2007c0aa865d0c8614c43d98ce30eba0d4a3d0caf517c631343d08c468c87165c6058b1d0c8604947544cd7896e058466b92b100e2505c9ce547b8eba32b2958c6212805335e25b81611266335c0389417273a50f403986850c424ac45444cd78cca198c3a880f30d1a1884499892f19c2335c8ae5473a122469aa2dc747285f0c3c9f8cf7514994d7e3ab87550ea20c340ef85cb26bd4e3e1be8c52a707049437792308b971d5c3aa81172705058625b80710e8e172ca17910b03f63dd49eb838d049e09e48b094351b9251b49f5801f08ee05540b0874722160e348f09299271e28145618a4b158a29ac55e875d0f4d4e3e3a3910b071a478494c874d271e28fc9f8865d0b2e28247c453f18cf22a345498b3313ed4e3e6058abf140e2b1c9c78a6c82c307ec3a3910b071a09e48b0946d003e05549cf874722160e3413c81fb22c24fac23b81431b9250d412d8f75061e0dd48f0929900c2058429893f090bf2bb45ce8c25182e2f8c42f8beea7e31d3432e8c0719c62c6466c87a183c64fc20b0cc0b28b62d1463c8d3503c604948e987a102c1516e3b58ce918be1e9c58e409d84d202728b0c7570eaa51b4a1a9160a6d705f49b55005a00e19e480254598eda0eeaa17d35d284b50bca12510d84d20d648865435812e51b2a12d45b284a4e7a42fc1e30752059c37786cb0b46217aa17d4390a625162a12d45b284a50bc9c245cba8ee12dc05580f30b9651cc07580f128f61b1a321c643286951ee3ab8755250e07443a894798a3a2a22a39d47328ef24bc46e94758a62249aa39c757096e03ac3aa80f103be01cc07985cb0156424454454718ea20c24a0b8252a897054c544534b84ee4d2c10486c6a8771da41dd45cb87b2172a9a5c7570e9a1d5413b934b28d950d692a8d348c87495468392550c854dbea1a8c7e95674dbca1d8ab315794f762c193dca87714c42948d22a843149c59d8f911a5534a6a1d8d2928422acca254d29a8765094694945aa87750eca10944b0a4a29dc1518a2ea84314c42949420a8775094a2d8527287540ce81a86792065513ea27855aa2d7191c8b554699f263ab416b8f3aa8af1a8416345cb87b6172ca2ac0c708dd513e2ac84b50b31511e3a6827306de51b22e8c059282d12dea238751096e513c07e91a927da2a241ee851f0a3a1744a398255040e515402e94570d9917463a893ed1512147428f83dd01fa02cc9ec942d28ba51c42e280c728d212c408a90db199e) (q (ReplayFast.packedGroup 6 0x274493c91db261e21341fb8821250614fc4f0419190a619940b082e5032241840b088530cca0b940c88a7f170a2f045868c87065e07ac53a82a115c6275c93d8add178e1fe43fd852f024a1e8c4138bcb27de2f4425688cd01c2038c92c85d4919b194c22c845707ee104475441918e9a0584429866505ca194c0c88767119a28b44bb8a7313ea28f405e84810d621e9c8ed924314be213453c88210302115c20885250cba29da4bbd3bf05424f744f78a2b0ff6120442a91da919b194c0b088530cca0b942988191a8c6302c4f181910f5248f409283890ec215ec4668c9b24e64c3c92d83f7149a149c9228ca2919b15ec3b08389024a0c9c0cb80e124b50b9695888cd137227944b789e7133625ec582897728761ac409287f90fb20b92466d2b128c623344b1895712ba25d44b492b90ff6215456191da919b14c44668c0a961b32b41508bd6907314c44d7473d824a051419182b302ce4fa49cb873d10721f7a55cc9e7135e25ec4c793831335214e0b08ab910a650240b0853127392ae60b089c71572502257acaf513952a762988a9c95030df41bf8b0c945b28dc1508a8093af0a845e649cf9372263c4e989e7139e266c93d852f0ff6275c413853f145a277a5e0cbf905422e725c2c76928f529d605e80bb178d28be53f89e493d300cc05b482587124fba2fdc1cb0795065e092819681cb05842fd882501c926ee9229302933f096417e8254929b05844e548d1811e09da072c0e502c222ee4e38853a7764e7c1528bb88f270cfc4a64163a03e1b7c81140e582c627a433289bb01ca121c2408531152903962fd8161133e234419c874713d219842fd874d01ca0e6c397868d079609dc97d81c9011e219ca2388bb058d03964688339137607cc3a3929913d2199433181630ece17ec04f81610a62311c940822d0b5e095442980610f2603924cfcbc504b123462fd89e90cca26ec517899f02c6027c53a80b5015a2344429879301ca018412c48d183e619943b3874d0e8e14c42d785250aba381c4684a7582c61494298816103fa17ec4f48665137628bc4cf81f30ece027c12c894d00c200cc05b80e5170a1e4c0a98853260e4f2c4ff4a2f890e12045e082a1191d28b60bb858d0ab1267e4dd89e90cca058c3a6874717b602d405685310a4a14ac468839f0e5e164451682a114e923460f986530ea2234415080bb11b62a045388a7314ee15dc4cf48d183e6194c3a888d1146e28a45158a2f0aee02f44cfd29107ee267a5edc1630a4a14c418789bb03e627a433287670ca60cfc5ed89f514e228945398a770af202ec9cd930e97b70a844f78a292722287a072c1f301ca14c405e80bb14552f16129805122292b0e23c8966957305849f14a6d82ea0e4c1b749e9a69614c40b149bb82c24f8c0b1498d8c8e2cca4a6c25904a60144a0b45cb8b960092445c9bb13d6274493c81f50ede222a47ac57721b923364dd89eb06a607d43b792b90ff6215493c85ae82c717ec0b08163104a2b0a0cac7472532281c605874d0ec20e243d391db14da2134427838d104243c41e383cb23da065419c81c90822474455c41638bf605843a38163253220945ec45d18eae1d542e891790459224e0f78761275615dc5d68c9b0b5e2134410853f194e05dc2ac858d193d058e0b181ef181617ec04f8747119a27a43328ac511ea224c18783c7079a0e340e5825904a601445e2941691eb0584010874707360f1c19c898d0a4e14b4978894d1a36514447a48938bf6058c4f48665158a23340f78c0b013e1d1c3a8889306724af41e383cd071a072c5e2d47121a242a4a104ac5890e120467548938cca48f40f785fb013e0584623941714d62d243b092551e72224a535c1ef181616743a687470ea204947c88c51028a4fa463e9421071a0f2c0e481cb265a0dba4f4caf502c527763b793909353325c1508bc4919b05845ec85fb104b4f04346419196160a84570416383de302c0b0874d0e8e26440b1929913a22f644dd86650ede275493c93ab13d60e7c874872f13c2157429f88250b5d058e04f816112fa058c0c88665181625f446588cd03de1d343a392791f2214b44f589d90736514439688f58d7a45720c8c16113d21dac4be81631816049404f87470ea214b44ec88f507360f2c0e5862b13a215e4776819101b605a44f048f592fa07bc60589eb0c563e420b1cc0b024a027c0b0874d17b24ac44dd86610cca1dbc2ea816302d214b44f089d913ba12b49fd4893a12616ba3d4cbdb054232c238dccaf270917ee47a874711264a642fe81610bf61c6c44989a88e3750043a3889311ea0f340e581e1078e0e6c1c683752532027c0b0875114d64eec6988ac5065e1c6c5e98c77168634cc0b381250d621bbc0c792310f5231243ec937b06111c6e19782a515ba2e9c5eb812502ce063c38d858317852b165ce82a5184529aea008747112623d41e3839b071a0dd494c809f2812502c2988767284a28145358ac502ce15ec37787ad252d5096152848b13de288c3d38a36a81714c450f82a51495502657a940182c24fe64e589c727c714c44b253e1876a43128b0d16114dd4efe19a82a1277d4bfe08f84c0935326a454452b1a5624bfc4dd832f12c54bfe193832912e54ac66058995066a257247ac1612562188447a89cb117225928a1c9bf137917ee62383e927c5) (ReplayFast.packedGroup 6 0x253442981610cca198c3108643276226ec3c942e5856a500c42980e502c2188413c946d012642bc25b42b581ca09fa0cac0e500160e5413f419194be0a8451141479cee0374719414393aa2f241508c9a81071ea44f5400b90a6199407281610e9a1d1c0c8800b01062afc524896f14062a8c5608e21146229d40f283890b460ea40a3838d078e0f2c0e4836f032a0c3c0a1419588ee0384321887d1cfd051e5248ac114060e243a687470ca61d4453481670dde051c52c8339079a489c0e481cb11320c2489690d10aba155c50441478dde1d7436582b310c21fa494f41438752168c52483890eba1d343a38653078e0f2c19c81c90396296436581431562051c866836f14d2059c37782b31095051e3a8851c82872964524874d0ca6050c1b7924114d1050e52c874d0ca60ac4866923324c21f8c0b48827156e4ed422b408380160644429866501ca065453a82b505ca050c0a3832f01062cac23e8b24828f305c23e8c108107214c0a184770c860654070819100160ad4072866514ea0b940b0808308fa304409286b1071214a40a3838d19ea14b419c8e7d10fa42ca296c9ad0e7a30f20a3c7470ea20f2c3748e7f03961b049f38a988287002c58c80e510a6064400581950cca29d415a82e503d61d1c329875102860c3c1978323078e0f3460b8b9d17c60dd41c681cb0b460ea40a3414390a606440058195056a03943328a7505ca07ac3a386530ea2020c29681250d620e24294814306720f1c1e6838d03960c2415890d105c61f6c3eb88270fce116494f83f71b0e31ba0a1c8530322002c0ca82b501ca199453a82e503d6020c29681250a520e242d187510b5a0e342fd87a1188a30a49f481430a3a12b42978c428bf707ac092838927de14a43a687510a5e1cf42fd8c6b18de31cc0e884ad0aae23342ae882318ce43c48c945ad90a606440058195056a03943328a7505ca07ac041852d024a1ac429483890e8e1d343a883cb0392072c2d6836f0bf61e8462280db0dd301fc3618ed08bf707ac092838927de14a4297873d18d631bc06d8c728b5b194c3a882b1219a0b8c3ed87d7104e1f7422c939707ee1484622452d8b461d743a386530ea22e741d4852d06720f1c1e68375071a072c0a3cbef0612059c37782b121a20d543f68827038e11640a383f71b0e3072296cb9d0752168c3a687470ca62f8c0a2885f071a0f2c0e4836f056243349cb87e3104e071c22b81690822156c610408383d61d1c3a68c17024a0e2429493ef1a1a343c2968c4106720f1c1e690b3071a072415890d1010631a2296c1eb024a0e249f78d0f0a5234343a387510a5e1cf46848c6901b60e342fd42e583d619945a28d110a5a0b9423e8d008a5b302c092874d0e8e1d441878315078e0f34625838d0392072c63c83090562434492b855d0ade155c69642e58cca34442d1874718160e2409281eb0ea20b9419c83c7079a0e340e58c790612059c37793e9056243441aa814724ae1fb4692856f104e233469642e58cca34442d18c0b024a312c0a293e90f4631e215ac6651a6a2d1c6128d13065e168c15a8c25024a0cbc3a687470ea231340a293e918f60e341e581c903960dbc86685290a3a349a15acd130b462d1c3a38c25024a1d4419c83c7079a0e340e58c7b06124fa486881472152349a0cac00b0322214c33281610e9a27944f3899b12f60cbc092838903c64fbc29489df13b606544d38ab9071a06046d086510cb906560f181250e8e1d3419c83c7079a42cc1c681c90562434441c8083a4ae15742ab400b8322214c33280e505ca16b429681950016121c2408a9480171d840f986650cea002c4fd89ef017a19944fd86530ea2149429589ff13fa4a044fc85af261e21341fb8821250614fc500400b8ec207cc3a3822f0e9a194c3a8857b23b6213441080830d621e9c9218851017a4c3c22b841100160c3c18b83c7079a0e340e481cb14ce294418490d10ab5002e1e8857b0712476c4278887225a1bac374873916661d84292915b0bee177415a88630ef6216c00583fe90a329943d1c38d04fd020e8ed88510fc215ec3b081f30e8e1d3432987511486234c46b8083017a4c3c51d83f7071a0f1c1e5830f067207240e58a3906de0ac486692330a42291a0cac8530cca05845628a07146a2a9c8a681948a5b16b40f988530cca2b1c51b852d01761d9c3328aa90ca61d44292852b156a2abc9408aa1261e16bc1fb884d2506208429f8aba8b5b214c332816112ae256c4ae897312ea25a43588767017e2b0c3a3895d0e9a194c8ed87a7248621344b0896d10420e340c08457078e0dbc208833923b90b9629882e48a5b121c2408cec85cb0b940c888530cca302c91e85ad158a14b45708665165a1d840f786530ea2149c59a8b3b24aa2c9c2d7930f109a0fdc41092830a7e2cfa296c125071215ec3b081ef0e8e1d443d391db24b6213c18790f1078e0f34293852d03260e340e58c7118da036c63a45ad8cca48f43a38c0b01ca05843a892710b5a0c3c18a83c7079a31441c681cb0612434429390a91a5516b65a487a30a4e14b42d68d2b1a3e341c0518a6b067248842cb8e788f47302c5a486651a2e07bc3298d07014615e4535930f27365082172c53105c90d4e8688d8685cb214c0b0897d132227ac1a9866513aa02fc3b081ef0ca61d4429689d91afe))))) (q (q (q (ReplayFast.packedGroup 6 0x3cba583c5c70b7e189a582d1eb05892bde0b391d324564ab2571cacf00ca27da570d35702752b767748ed908663b7a56ac6511586109a566cfeb1fb610f47354ac98d4e1a8c3ac4ac78da21d643538520958b1dd48bb4ac38192427a560c7b90c02506c02e813a9577180c1154ab9905a201255bc69d0d361d6255ac24b22bd0a2e099813522cd02fe05f828a8f1f197c1078890814b02943c782cc8f0f1e1c71f406f9e623c22036c51500b61032000c06f000201b2558c5eb07e908e678a8f2504723bc2557c40728c218243ac4aa9a62e188a553ca750c5129de95a8a76953b4b6c86c4a959b1e0a5c338946094ff4acc012916700a20a5a14cc207053101e600b801d00f129e628591250a050ef60f883bc94ef32341bb8c6081cf468c073488d911a1c5253ac2510c06188a539c5c92835139e2738fd31fda13ac75d4a6b890646fa534c40d00ae1efa533c03d07dd29962c8873094bf1d343a1868a94b34f7c8594a5182a649148548a011ef1291e7d98fbb08963efa521d0371f8528de3a687430d1d28be30f86210de51e7e01b8f0c8483012433c85dd04824d0a0f4c76b03d21e7a516cac915aa0a8c5664a2b831206347594a2996ce2b3c1bc8b6a91172b345b8838116c9221e4458886944700ac98e4a19822e47ea4b4c63912d122760d7889c94231b449f34a0b86464e5a437c65f10dd28260169324940f1bec9ea4a038db24df2500c60d26c527fe31b9330872f0e5c932453d8b3e14f24fec60726e527ee23092c893c311242178e7493ab278468149579d0627542208449085e3a02428c85112ad27ce4f989fb0882112473949fb9cee113c80649f3a042404c2218e7a93df42c41f049e3885e402a4f0ca9d19fd277e37186e51fdd2766079868c93af005400d807a917322e426f84e11d7d1f06079827e848f091c3e087f8884718dc21149d593aa10c4221903c93ab3a1c2168e8c93a72dfc5be848516e527469d78f1e939f005c00e807a9377014c96444e99d163b5427449ad9fd23fb47d790a11d7521b643689ad17760a6c64449ad853e0aa45d4492b80a224aa469c1d10aad15b62b685791a3913a64698eae89cf139c75f84e51d69139e27484e71fad26a67de8e2d1f2a08ec42649918d0a03f24c7cb11163611ec587497b818a03e24adc607044d222e445829b05522f4a44cc95b113125de07e9333268a4b9a443c88716dd25b650c8a110546282a4b4c607266d259e7168fbd04763e52302c60508c219ca340c68123491d563aa8cbc8d0321fc3404963811233da4aec20904ed256e9d6936092af28545c4833516d925367648ecf09a63b2a121c2431c4a384c11c8e1a8487253412182371e01253677a823b1e9924ae303822891eb3e0c21a8f7291af3c9c21a8f1c89ab235c27584d52049235e80a84d7201d234e26a8f86919b00248aa48b99fae138c75a489d807213c48bf48999c2e449c7784893853e2892445cca9053e2eaa443cb8d05462d3a436cb4d16d60a8c5bf486196e62dfc23d8b748f4f1e9c65d485f9242249c242892a90a72e045be852516f1214663f83311505213e23c8cc68bf717ec65f484d97022df42988a128b97082c2e5484b8d564bfa41cccb5150614bc65f482399ca4e8454747ed885e11047e6456b8ad61fb2410cc8918fe1fde2428c868fdf1594677431d99ca0c7461c47e39cf610c480d44b78fc612da3f2c7e51a011fb6a318b068fcb4ff454d47e3866a27ca3edd26719c91ea63a8860527a251823d3d06719bd1e8e58c917118b50bbe89882ef066a29623d0cccf180a2a323c9c76d077d1d5623f8cb28e370c7419a8a5685e31b2c17846818eda1a02375c15b1d8d0d5e39c83568dd3072c0ec80fa8bf714c454145ad8a6227da2bec265015609e22b5d46303da079c501453f823e141a0bac26302ea0e4c1b8452d84c60e5413b44b795ee0c6c50344b3a3b6435c8e943a581b6165a177d13118950b960bd944e856b12cc2cc41c1873e43a20a1c7f50fce050c17741958eae1d5431c8271286a024c0ef4191874a1b2c18b82b30e821f943f78161a62a050e0e0835481cb07cc25b408397fa40ec44e8451089a40f2005c00b01ca191400587472532214c33281610a5a020c0a18a2d13c60b940c8837f0dde335c3ae82e5032a29ec53881f310d906563ae93bf054207c4a1d8a3111ea28a20a1c9752562258c4b3896f12e625748a1875d070a15dc0fa90dd2875020e3a3800b2532214c33285ad056a002c2d680830e8e4a640a18bc1161a1ac45c288530a5a19943a68653032a315c5d58c9306fe1bbc2948ca10a7e208c44387170afa15ac9db8c9c8a7f19943a3929919321d3429f8ca52602413a0cac6b114ea0a8493d8385174e2f0c5e387fb0fee1bbc4138887225a1c5421c8456828716b4298808383d61d1c005929910a619940b0874d0ca628bc5628083028648f44d481950ec215dc208924d0b5d16b600587472532214c3328161256216b48a18ee127521d34329853113ce263c4e989cf24f602fc2088f550ff516b6517888b181514b600580e5072609fa15ad3a7054232020caca2f158a020c60588931351002e005819507360ad225bc0a30af2465a0cac4b7032a4f5a172ca1f054228f20cac16103fa214c296819505c914b625b81610e3628ba25bc16112ca0584429894d1172) (ReplayFast.packedGroup 6 0x11dc3368bcb0e961d3434e892707b6038c2ce85d90bda31ac65d4bcb8b36038c5ed8bcb08ee19b420f83db18ea17642f68c7098eb005c2e2909718e12f2e34f855703a207545e58ab698e316746338cba90471bec2ec841f0ab119ee34e869f25f1101620284c50d86038a202c5a10b3a10142cf8d21098a19ec4118cf50b1e2ce460e812b00fe22260718d7d089211046ac92e31ad9208e2cf859d0b42348437b872e8cf7167c2ce85a11a421bdc07184770e52208c67a8c670bda461433d88891c01208e9ca869f18811ba60c0870306dd065e193819688d718049744405989610140ee859b01c611ac55b859d08ee3134638846d07b6249c41186e898db0f6c071847718da1ba2639ccbb138e122466f4c718e96144c6284c4d83ba07642cd84770eb231c41ec840308ce167449386fb189a32ea638c5210a9a11b2235c40503b21d44235851e98db17b4633cc6718d931ae2cd8c6718d61d642a38c6d9bb211047004c6b9a72110469d4c67887e11146ee4ab98bd21afa336c66d080611ca202c40518951a6e2f683ec880b131423b84050f7e208c1f6882b080a11dc3df88230d36038c2208ab88d3711dc23984030f7e107c1ed80e30b36167463389210bb231b434d81db0a39319e1ed869f1276176255cc4c507da166c69c8ab7098a1b12411c4c501c611dc2f685e90d1220ac55c8ddb0cee208a55cc0e30bda20ac2208ba89057377426484d91bfa1504700440581c6167423b8665080a20ac2f685e9082e150466f8cbb169a2ae46ee4b4d888219dc6ed482b81c611dc202869f0ea20f74334866d18ce176220bc0e30bda17a46268dab082e374c6ed86771699105e20b84151b31105e40d882b082e369a626c0e30bda31ac6f7842d1bb910163a88c4d0a3a11942024c6d8df61d643df86d1083e1762635c42f0882374a634c5c90b9a100c3744c6189c635ea0bdc17b00492f2626d8bc8905b004c7b740e38b4616740718cc48dd3473c2368473083e076458885d881c72a240718c4b091b12b43d040e381c62a22202c1d103b247142ad40e3989611dc62680e30ea21d3423292a70a39038e23b8c4d08060f6462580e30b3a101449386fa880b312c23b8c6103b21efc210814d189a10141ec848d01c636bc6348dfb105a2e9c3bf88070dd212346d7859d1bb6249c2f383e7004e0092634c477189a318428b859b03b61d6420180e31b5e167431187711c4d1ba62ce8cbb151a0fb41f890a725824c043748b19138e028c6ac815b1a79319e2ce88e128ea254a630c477189a100c1ec8c4b01c6167428e874b0da231443df8c57883e249c2ec4c5183a6119c2ad4c4d8a3614640ec875108e5312e2cf859d19b120b6262882c9893074c2ad4c43891224ea620c5530aaa1d34917471983021c6261ec89d1bd11bee37d86ff0bb130a633287be982f031c2394c05807a0fd25fed30507f52eae2f38baa97b716842ce8cd297a702642144bcb8ea211942904139802e008c09c413f802604fa5c2c5ff0da2176241ec7710d1d20b66fd83ed09a6376a33dc44508920fd401d8d5e891b36bc6d5867b0cee168c2d0859d17962e145e9883d088a1b7c26d848d105a14ca5c2c5a10b3a375c36f84cb170a14ca5e9cbcb17a52f5e01d8091016d2f4e0718daf17a2138c26591471ae92f466d7879d107620bc5d38d9e907b37e4265883c97972ea46d58daf0cf636446d58449088a038c5e58d5f09da0fb25e5c0e3214d19ee2ef867a8007168c2cf8002907f0fc4282482d905a20fa41ec83d1bf12e165c28ba69793138c6bc4bc7905a2042444c4471ac120f65d38831107a1e7231ac837111110762d1859f011218d420e4b4d8b4616742178415091a20ac40d40e381c617ac23b868d169a36ac33b859d19bd2f166fe889d1af91e762d0859d0f392ea62ce8cba969b038c2f58da681c7038c6c8467b888219ea55cc43f1c01105e2d1859d088219dc246400390221dec40e8801082e000c1f2467b8b42167426f86df07c23854299448f8b46167c5a640e39b5e19ec55c80e31a86200c4158801101a16fc2ed85a30b3a00b45d58dab0882105424780df1aba367c9758d989573176c6a1802d10ca2eac8848ba881c7201c42480e31aae354c22084e50b09038e26f88071092176c6d584410b0a2ae40718dbe9777201c4208b6c8cf736bc6d584410b82176c2d185a11776010402984df07c22004403877b101a20bc42483fb082a2e9c2c28de11bbe378c5e0867a97772eec928867a978313c46ad467b9b5611042d1859d1aca42b4401882b091a19ec6c245858b3e16742c24ba9887e2ea25d5c4d317552eee26f8bba9753110c2168ba8977703542ed8ab9088236aa5d5c3e722e62e9a5d4c5bf1c0235846f792eb1bf92e9e2cf85a10d2a128a55cc5a30b3a123c55c83e0973b03c42d44b8d812200922c2c70d0b092e262d0859d02b6133429a8b45170b20bc41d4b799082204a5b7c08b01221efa20ac5a30b3e18c420a4b6d82b614d25b2c5a30b424bb25a7c8410a692d360428416968f13141f74b458b3e168408584a4967f01241fd416b89f6299a043d09d010e09840b5877896771dcc1e34069805201a259ac1f527252cce8a189bf1976120465943d581360f52596c493018a04ec593c05d164d2cae832822c964f18342054b118daa147a586cea105ae)) (q (ReplayFast.packedGroup 6 0x4f3403d803713fa1c5c05283b11b52153464a85bb01ee077c67f808319f60e9264ad3590f7e1ad450ac0db0f4115360708d8f1d22054c69e851d164e01f402993cd00f600dc01a89d726b202944fe8717076236a45478a150f7e444c35a80db0eee153250acd8f02a634f46d484770b7603dc50a8d8f02a60ec40ef817719f606f41cc8c9499f7068c13f4c95810606f464a8cfb06ea0cc459a4a15874a020c65e454d8eb2153450a4cb18a161e82657cee318150e961d2859896972c9c8c58d8f076236a485986a1269e03dc52582c881c302941d88da900a648d4964829703a607340629191006600dc5a58cb109320382052c0a500f903864e880e1088626f250acac9098106d61c981b4814b280402980d5142a01ec9e680271a7607ec6ad8453018e03fc22d884d169632bc0528d029ab734ec029807b279a102c2e3827f071a2be26acc4930d1934f630486d925d134ee4268a1514020d145ae409d82fa0272597cacf22d22d9a2b8c5610af215c45974bc3818e124c07f4a159402014c3148b8d26822c1c4dd84930d1e1d143ba93cd00f64fac13f827915f20d641a2830d063e27cc63f8bc3142a0a6c5d84bc397860a6c5c34d39872a0e4c1af8d338cba165a656c279194718f41b0827096bb4da46514b5580a64a125a5ccad1c8926ee33289ba961b2c347b448f196962d52475c053279923a647888e9054623aa5a5cb5d05462d2a698c987278534b65aa898105422d2a5c9cb93172214c450e4ca999520f2a525c301270d28165778a050256292a68cd23528523462291c5bf0a4534ae63e8d25823e42a2690c435202d3466328829294b7296c68c831b062a2fea68fc3a104fd346e1cc9128933b308c243899c9a33292c1888a7c97470c545d14d17a46a194256bcad70a6227b2689d037206530c65c38a15a77228523ccc7730f312f9680784cb2029296e5f28a5b064e30c2687cedb09b63b5a109c2830c66084c003825e9a073e3c11a8f0299ef15042cb4cf38b32165c676c5410a0d335e1728596999f13f49a44cb19df208d47b24caf9eee08d477e4c9988fa3262440c5cf110132b611a8e5a9953073414b4b8b88fa2e2a653c0c70182109a652c5e10bf2185a651cef5046a3d3209fc0ad027d3286333800a91a3234413f4c9f818a0a5a097c12f07dd3276063866509261efa64dc77122ed31f636c90f2969f09ac38083729103099c82d4863a16608b23a7c4ef18f91ad621484a70e9d184e31d8547085116ee22d8b26894f0f548c5842487ff2d3c4094095812a117c21243d18b921704311400d8a1e17dc1e886df09961a54253800d00120ffc409877b101e21cc43185bb0c261ad23cbcd8308b6425c00880132616102a253c6950bee178c28786df094e20c4417877d11021e5a64bc5ed212d320622d840a97fb01242878bfd094931f634f8c7b8a821302505c217052d1ebe0a287af141507a624281e886a70d4c8594af9802600cc8d94a81a2361b0227cc4f9278d0dee1bd8aff15022be263cc541257d31de1cd83ca98eb169c8f84c738b9217043134c718736479a637c4930ca10b2e8f582ca8d030ab4241868086a3059c1a843dd83f20f72636c50b2632141a635c1530db242cc1868aa5842e0d12551caa5157a2a6c23d8aa2954b391c5524a6b817a29aa634c345061520d621a883486ab1ce41aa43c78eea0f1a072c48701c9319e1cd8b3a98af0b5c7944a9f8eea3dd24a6c0470bc236920b0c37f02c1135626a894c908b315c4228a9e98af0ca419a8a40888f111c2228e868fbb0a6c3ee4c518e961482626c5cd0b8a188a515c44114553116221844f1f0531062e385bf0c4930762e685c50c492f6e2e385bf0c450a661048298979749145008a02971b17ac8c44b4d88b64d02515c3df1146110c21f8e9291133b9c27084cd208520ae0f681f112dd1f7618c820f1f291f5e5158e410316398a3c8cb2119e615ec67844d78f222192085c10b09ae12a634a84a885c300ec05b4161862e0acc37786b102c21f5c17047a58eea1a2a0b0c7dd0fce058238bca0101a22c9a35fc0bb0f4919b60fb80b30375166e300840682ff13e434d417b82fe05ea20bc0331719038e2ce85a301c633121eec39923cd0f6e916871681c7038c23b83dd0bd21a341ee80e30bd217b41ed8bdb18961d0c2ce8cdf082e32ec6338b4d1056332c98084fd0b35105e20b83dd87b61d145ed83dd08ee312c33687470b3a31a435f89270bb2107c3df80c718e51afe23b83db0e8a2f6c1ee8c4b18d219b43a3874301c6167435f84ad18ae222235fc7710d7d2526859884b21511a760fd83c48cdb1674336859f19b119b6071869f07b61d0c3a285a10b3a19b4951855725f2074434e89490a3a346459c857f1bf213342648d7907e637624a4c3db0e86038c34f866d0aae07443a285a10b3a147467a469d81c61aec35087450b4216745088d2719ea2ce460e8c6f0b060e246e28dcf05660e8462283c3061119b6071859d0cda1a722cdc59d0b3522262368c510f7d1a761ed80e30e461b0a202c12518310f6e0718c4b07b610142ce8ccb0cdb32ec27e858d0b372224234cb19180e049454643db98962f6c202859d08ee0f6c62084ad19950f6e5ed840501c6166c2ce83db03a607742348467156e31343a58557095a25246368cf087b7107c5ed80e30b3a) (ReplayFast.packedGroup 6 0x50c3ff4e8b87322572743c39f12b9391e72391c29d0712d409985029d03016c9614e7f921a06da73eca6b036d398e214863b0e5d397e7ae82d71e59396e06780249ca312144ee4df7816a02b44744df5940211c45934df389ee4b4a6f8c519248a1b4416345cd8b9a17143134de78222066409b4dd58dee1cb26e1c353164e280a6cdc4f1097d35ce2ec88950c45353e1cf81bc98af00f408a84f50279187631e85d88c3718742d8861a970b00ac97e48df91be48da440c8df1101105e46f84169047237c41146fb91be1bea561c8df170905ee46f817a94ff237c53f428b91be0a2a535c8df23fd28be46f8a2e9457237c85a45cb91be172a505c8df240926a646f936a82e7237c0b9494f91be4022160c8df0581252e46f91ce928b237c979494191be4aa2490c8df2451246e46f92a08437237c10d491191be4352337c8df0cdd243646f92188d9b237c366490791be3a3a482c8df22b9240e46f905a8e67237c39948fb91be43d2379c8df0de523ce46f908e91d3237c84846c791be1b1a012c8df0049176646f85d885e71fe43fa87e10fce0bca211c651094e108c56148e79b5a302a3c3c7871cbd16ce38685b291c70a3c13c48e198ae3c4a46ac22f040e273c44c48ad840e3a520ebc1d503ad0e8e2e083a28d07196c3414891876603820f5c1eb11d1217623b8a2a8f1f0a743c7482b811e511a3dfc66714151ebe3ba90c68e7b07d441540e381c635ca367c0e31ba91b260718d4e8d03038c6fa465981c637ca303c0e31b8517460718d9a8adb038c6fb453d81c6379a25bc0e31be1116646f8281017a459a22bc25713510e9e1be873c87471724a06434f876612da0cbc1ed032d0d360f18f90869715fc2b643498c0e1742176d18b21f908de7788f15046e385a175c0c70f7d07ae05e829b053e246a0e3c59d017a0ea410582070ede467c3fd87f5038e07ac42e42e98fea1f343fd83a9017607c444882ed038d0a660b088f683d71b249ff40bd91e6081c104933b0179064628888c2817b02f447982991cc6126a05ec8f3032202f49e48e51069a120473188c8817b064447980bd279205264568531119502f64798191017a244c9598209040e0a440e68747079605249ad88d482931d1c2eb820b0046171400b9299073604dc36093a4817b06440f980d50b3a23cc14c820704120bac05e82ad0292396c1a592b305221d4432980b924ba0ba4481414991e6064417580bd055a082c1048fad06923e9205ec209069a398c0f580bd03e6081c10492b305221d44329874d03a6076492e890702920c6c47141498ede0e8c3ff8b350ff61574413845908ae0fdc208851f0ab2252c4a786cf029214f2175c8f303220bac105820704124acc86f82910e9a501c488434d8532081c10490df12890bae0f9829904160ab4175919b0696243471089410aca158c4738397128d0d2e535868108a22482175c20903d70dd413b419191e60a644a18e6312a219642d1820b040e08249e492b30522231c72887510e8e1d3405c81d3039a49741b98905121e0e9c174891907960dd4470895311f607ac3b2819105663e9c1a787ae85d30e9c105820704120ab43b681f11f5a3e947cb834b069a0ba417591069cc7081c10490de922f246446dc8db0a4e245a728c8f30532398c72888c69cc723cc14c848b0906250a72ecf351e8e0b3c7534e5ba38e466c728c47f117d0a66068867105310086010943c9c8f027ca1e435587362572179c35505e538860c08e209c8b345c99d4d018ce250a2675cd0119d611fc68a4e418c06093482f4e3f835e02448e04e3399c650ac58c4e27899a3c82712c5e11e4904b6018812d07cd1f5e3eb913a9c43082c104870306e538562ad85550dee1662709ce671f9a113c7ef4e078df20e548a84de99fd620d47ed4dcf8cca1a2a6e2c7731ee936fe0fb80b312f536a61958337181536860628a0a98ef0e048b147eba7661faa494c77318ed1a0632c868091bf24a446f4be597ca137c26490249b0b125424f8537818e11d21f1c5371c2a0f8a499c27f04f20e3413846838eda0a8c3414929925214c449944ab8e32165a0c9c1e702d2064a0ebc1d70eb10b3640c82cc86f716842cf84aa81c30dec0704d838a0e1ca42814d618bce36926afd0b907cd356e3a5872c84732d7411c4d3d816634ea454c38f115134ee1cc827e9a070bfc1154cff83f20e7489f4cfb886a412a64acf8d1e6e0b447a54bf1873609fa5a5c77307224f948a04aff8cca11b24fec0d120c522a683a916e8e2f472c53381b68cfb3a4491a454f8eea0d122a6ce511cb912e61e1834486f70e1c1bd40e186f62bfc5f840a5814a038425c8717137646e4029807d165a44ac9058857279a347a25cc0e1014a48d48b293412475038631480e110990f661ec8eaf05aa3a6a1ecc2d305be3cf2070c0a51b52038438b8b271b1e27f4748918b1a7a054c03e851d07b212e40fd8c6b2376434225cc3b10972478463544b9949643421ecc0e11b1e3a44593807d00a64f3403d8037006a275c9ac80a513fa1c5c2a682a907b203fc3df91130cfa07dc57392210d690f666c781531a7a1474593918b0c1a081c1d88da907b203dc0ef8c9504c6099c13f81830a9e12e43ac85d90bde22a45a54c9582a649dc0a9851d21a209fc1cc8c6a8a9b03846c78e9102a634f4593807d00a6))) (q (q (ReplayFast.packedGroup 6 0xc8c53d4e0f82be383a28bc05b0a2d391e04980d28c2f00bc30b4e2f8ca2255a68ac6df1a29340e3058d029c1f057470746eb8dd638ba70ace150b2937c6106815903be23cc45b4d73845629ac698c8f303bd29fe00d8a7e8f1f09343c74cfd83a606e60e681b8990b14243d04bc7835606840ef46e189c2056c511812d101600243704a4b94963a9a248cbc70921172e3a6895d006603c403889a90b960dba624c15503bd310e79d82d31d59185e2f08616987f4f8c4e54c218b7a08b25d7c1fb01fd2e5616e8f5c96f345846454b41904e08b2595c11300491bb638687131f950f6e0b486ed07b52c8e02693a296430b747944b0598162e5450f4ae5839e077407f4ae1953e18a2564c7450ea21a3a563c01b22292ade0c181de955f045c0aa4aa98b8e09c2525c2dd1f0927ee389871120b1261e14e82a7172d25be474851a92d72de42994955908214ca4a9c2a9053e2eba3b1d023203a1c34810423184623bfa18cc8b1058d091e7c18f7f0e263d62107c20f0ec60c6412383be92a31bec2ac49478c4e2c1c45983ad04e1250e1d58775116524f66048c0108fe301a0bec17d02f2009230dc8830efa186a28bc51724251a6e279869a92770c6c19a8c3e926f39947e784311f9924d6346918325be03f23f6ce890fda3f7c2168fd4925f124c85249258296048207dc91b01f5248e72f8e9e923f2b0c94846ff883e1bfc624847484df09bc0be91d6923b0d6486849198eb223dc4fd491780b201540ef46ab83a643dc840866908e5047e08f86ab1b19244e2ef909492230d8c0ef490f8bce45f215dc2d70575243627e8ae4921714740a6813c921300d434848ff812e077a47ec427084a18ec2ab48f981ea22b22b2c28f28d90a262b2828891ef159474042998aca0a62472c5651cfd23762b28d7291b7159458248d98aca34c2467c56514950b2e2b282ca9197159456348c98aca48fa463c565155123162b28ae0918715944c348c18aca2b2245fc565156d22f62b28aae916f159459548b58aca4a22459c565262d22c62b291ea915f159493b48ad8aca244244ac565250d21be2b2890c90d7159488c48298aca2252413c56522891cce2b28732903f159486946918aca1a4240dc56521451d662b2875883bf15940ef4803861e4a2c98f8e168fdf15940cc8690871f2d041c7478f80663c323c0c051049a46b23a0c387166918962e486248837056c20d46258b82189238ccc850a4e29ba20dc5e708351b863c68b848d971724362465f87320d122d3c4fb269115962d38a888abf092c491453ba2022e12288c96f12d614944b9450f802220a220dc2d710d50e76287839d260a4b2a208c27f04f209ac1d0432b88220cac192c32514dd1046509832716d50ef601a8136873b143c864438f871e2ca42b18b22871f15942bd8cfc86ab0d542ba87ee86ab2c8c2af8b2080f301e461243118aee2292174c64305432414347429980664642144c3ab0eea2b220ffc30f153e0c7a0f9ca012489071e66281919986149c542416d9be2053428d41498bd221f20a1c6df07c2201c40188730efa423205fd0cd0e3101e6576856f1841007647c8207003a173403c889911d9029e1cc8136805302f41038f1502860a0c77a402188a23f5200ec14911fe007419f892f11ba008c00b8021014e04dc01488e4814f25741c7839d1216058449a402992ba00a41d3838d1215008605e80230412005c01080a7026e22bc0928e97050622b2053c95d071e0e7405f401d803a005c0534149840e082c63e88dd125e14a4492414384123c2a010c95d00420e6c467402180421ac479440bf919e058445a402192ba0dd405e85d70b8a008436080bf118e254c1aa89190ed2391a05fc5d70b8a1b0401080bf06aa244a05fc76f12ba0dd405e8e470291029e03b93f4804311dc01080a7017e23244a88487127902fe05f848b188502fe46384851179029e33285d70b8a20f43604021814e008405f8937090224ea05fc47d090e250a053c8bf004222f423c88c6810b12b428d4029824a3a62010c02112ba0e640a1895d06ea02f401488bf118e22dc2d1865f0ede467c8cd87fb0fea157441391ed10de104474388cf0ae6158c46088c502ee38842aa88b5095a064495b402992ba0a641508029073e2552014c95d00520e7c4a34029817a25741ba876f2386467c3fd8795108e00a43fa87cd104e466c0c2865f23da21bc14480bf087602140b6853b014d05b602483d312ba0dd48cf87fd0fea1dbc0f9859d017a02ec1d481ff0e82144486488171022003c40e841b02da1e040e382e902ae2362150c95d073e247a14cc299124e0a8447e8207041631f448b42a18ec206144ae8375017a467c8cd91c30ff61fd42bb85630f2a209c3e68847126e029e01480bd23da0a2404480a708350a664ae8375017a0a6448c89430ec6168c32f83bd0fea0a841c9890e85434adc3658952853302f44ae83750ec20a648cf919b23861fec3fa85770ac61e5441387cd108e00a449b91ed10de0a2405f878f0836207c40d878d101e1b8429390c88533257414c839312110a6614c891c8287257405e8e8b02860a8448c8393073e242448f88f7062223f40b0891c8623082c1038c7d11b5050e4ae820b040e231c45b8393073e22d446788b10dde050c4598c7d11861494465414392ba0dd405e83110566) (ReplayFast.packedGroup 6 0x5bc54f8b69111603f418f8b07092611dc4c893331c8246748c78dbf15aa2d840708cba9c83222c5b48aa182de44d454dcf011099298e54d8a63154212cc4fc4e3784ce46725b4c16f153e0c7c5b44c6fa7d606543474b6991164b7c44587dd82de2a7c13c8b611c8245943ee4b6193e631bc83f488b911638da1c3cacf17060e1c5b5488b9116463c95d8b68911705bc54f8b6101663a3c1d0831f1006222c79f4e8f93b22d824b3c96710992d865b08e3782de38c6401884c96c305bc54f831f1ab209e4328884d0472417c2de92c120fe2d82715d071195d3166718844f1c6d1f763ee8c7e92cf38ac4b34b8f80f6014c2484b6982de08e44264b6197fe32fc62c8cc102c230d25adcb6117222d6c5c7816116d105e60bc86cc82df3a3c0b74a85942217620b7c16f1509412e4d48b3682df05bc19f838d03b91d763988dd50b291b9e3ae86b10dcd07760ee8ce2a0931af4482416f82de3a3e8f0833e813b01cc1d6809d1d1d410e2e7863d15172a2c3ac503da5ee095280fc8e90a3905be0b78a8481c32a243d080e10aba0e3c256855481c351140708b34955b14c465f416f868205bc2fd8aad067e0eac3ba81fb125e460c05880b315121e8480f80ed0d0a1a447b2935ea03f4fb4564901f0a3d3dde4828f76955b02c40558d59254a0954103865d964e51322fdc24f13b105be1a08aad049e03f424982790ca21a1c4c89333039e092c8b2861f067e0e641c681bf0f2203043ac82710b9e1b6c32e838f01fa124c23b816f0bf52ab65568341067e07ec865903d0f4934ce03986c711d222542904aad868209248b2868d1ab2297c13c80f70ca20cfc1cc838d0f4a002c0ca943528da2ab432e8597071e3c8a0d1c1a31a66142a81ed3330692095281dcb1d19d245a462f4b37812e09c22b9cb370ae540de281889514f12ca65748bf3070e3032445c89111151e4613c81bf0182328a2bac19504f115ce3c885730aea2ca2819ca2f0eb1409610b9164a0472c9c3008a03080d407e3dc9341237940563c08a0308d53c1607b80ef03bd31d663a87589e033c5470d82331de93bce3b8872e97873c14779435d86ba0b123a4c5cd018e32748828493178611ac85287450e923c0204cc099084908c67a382311e3d403e48b8228815f02a40578024a01322fc9684f318dee1d6274bc74d0e5d0ee63b483b898931d2c79849ef8bca27bc32545c3a67e170a413c159104d170e2e1890497a731f45008d8683e707cc63e4a3d8aee28f2592c3af11e600940ef811b06192b4e0bd8bd28347142c28381a30a8a165a2b8c86b189115a61aa8cf919e215a459243558ae20d52401c803252528f62c18ad29197232c58885d8864b36a41928a3d18152f563688e96976305345ea4a3d866e0ccc51e492b8cce24aa1a1c34304711f765d88b730fba30d2207c3ad03bd016e501830b1456016c0488c9d081d3ff640d88950a0d12469ac944c88ab23a44798a8a87fb0ff422a84909fdf2b24a264fe9884e255a4f0c6971f091f8e4f087e29e0b0b5c7824fdb95123d8c5938c7c9f87020c9b64cc986b63b8a545c5ff0db52a16901833e82df2a146648531198a2ee462d816f19b12a165458a61144e05bc5424e33871e38ca2d6c5ad16393ebe588822c94af2a84531816114ad3eb649b8443085a399a61dc53118753e9e0188e989f4b09344ec4f97981629042988c109993317c5de8cdd02de3322538d34504ae24ee5938d048e374c3449d871b14e124ee49d93089ed303c47b44ee582ba057c7064ec59dca0b4416e8ec49dcb3b941678ffc9f231b4c1844f8f83b2193414b4c2395823d8a55ecabd18453e1e369830c9ef33d8c19f4ba383f24c8a582c6d915110c5e5828317065e2e8a18bc31714693dde32085d89ebb3d741284bd58962146a15ac2b50b2d2f3645990ec946328c45e68bd49ee7215c1a24f6f8bf632ea7b4c0eb10361b1a4bbc1fb075625da463c5e90e3e231a745c3730dfa3a2a7b2c5e9117e1b02775c6d71dd53d7630188b69eab22fc46085069e970a3c1284f3b8572225279ccd2521653a5e1d68759103f207c74b4f378ea6076c28f4f318c822b0a796ca8119613c2e37e83729e131d2c7844a2195862a2218bc31714413c2632086d2957b2af40928b429e07280c5444f018066024420b88e9112a1472747c9a911d2077a381c70326c93a063b8868a95df05e40ef811706e52ab600c8e80904b049441241dd98b630dc7478c06839f073c0ee80f8940b2bbc5028aac88cf145c23381de9dfb23dc2064ef9917e1b142de86da9ddb245c1124ee99dc6230c0c14ee7904e22da616c72118593b8e07a80ed03bd3b863a5835d06113b7e02a822a94ff006453f4edb9ea23cac16b8e9c9db3172489e4ed58db2214a765cc6d0f413b26413822a9d5b0bfc3ac416da19a05b2754c12100493a5e37e85d894ff004453f4e5f99c6397c6744c7598ea1b542ec4e938af62baa5f1ca4906462f8a5f4cbe90646293a72fc5311525323e2408c8e985f30bc72f8caa9d1f05846704e8d94c2058452a4e8b8e02176273ace7b1cea10e473c4d7f8df64fca616c7270eb124ee49d832318591b5e27084e309ba4122369c6d70da61762288cd7f0a213a260bd85588c7718ec3ac4e8798ea452a60ccc0b148a14c460c4e81803e055238cc719190d39fe517872e9cbf)) (q (ReplayFast.packedGroup 6 0x50a41608cd70bd6321230bc09d0156082c05888f300b60ebc07880eb03be17ee6398345111e480a2bac2e913b2027417b82fb0156082c058868d01da03d4592945f075e297c8b2805b068a1dd488588bd071a29421d2c27906b209fa174c09d074a0ba478144078ca209e21d2c05b013a0ebc17d82f705f20d148b2877503f6442c1c683a5080e1a143ac926d1e0a1e42203c09d05ee459402d83450eea07ec885838d05f215d434543a598de09e2195c2e906150afe7db84311cc1025e192832b16ad016e04e805b012e02c4055861712ba23cc1d28493057e3564564824b06190afe2498643193a40946ac861f04ee452c15f8dc8874b02747ed805b012e17ec30b895d013a0ce41d7907b05f60e9412a861f0c42237451786a122a10e9604e8097016202ac30b895d11e60ebc3c08277074a3b8c342868706c649b21d2c0970c2e016c3c082770ca202740a4861f230602c40598f6b05f60ce483d85fb12ba28dc65880b1015623cc05983a519ae101c32e4781813a016c04b833920f617ec12a45458b32165c2a285068cbb517c3664617813a016c04b80b30bf6185c2498c9d1ab224bc9f689351592092c3b8830d029243046798cb08c2f02747ed8781072a1dc432e805b012e02741d782f90c2e3b8c342926c8f03027404b805b0cba02cc19c83a11fb60ebc17c8cc88cbb016c04b85fb013a0ebc32193ed15921a3430f824b061a1974414883d279e0b043d480c3129d197604b809d00b617ec9f68ac90d1a092c186820b0c3e28dc3218273016202cc19c83a1057e0af448285d90d9a246c320894f21f228542cd464998fa2a222e6d0a9151112f62498fda812f027402d83af287a12f434692a51ab21734124807100e603dc0778279164a025c0ef82f91fb5173625e809d00b60ce42e6861da0f6095230bc09d1ab21dc41ca868b21a21ea47b145cd897a35647ed809c897b50f404e805b075e187c310824f01fa264413c84930d0e3f6c17d88b10c3a1d62248c55b1b362542174cb271ec5016e04e82e9016202ac02d80f31f4a2b24107c3071455016e174809d00b602c405593f511e60ebc3468257254a3b8c10e830902361b3202dc09d05d202c405593f511e6187c1078493220a2b2402d92bd0612363c69286cc85d30ba40398071013a4094544943d2166280c3c082791ab2282c6e142e981fa124c9a282e904ae4a9449d42e981fa124c107c09d039f408c7b1416f872a43446c140e1864e2a4204ec16f041e038412880e1013a1dc410781cf27da0ba20e7c0e102de083c12c862127ea0274517820d02b2073c3b8892f0d0a1d6454480ed01ea08340ac8b27015602c4474851b03be04742e643fda16219220e7c20f01fa05bc070809d268a0ff434281cf0ee24fd451787590c42124425e909700222d0471b8a20897b05bc54f8a4d111609e2248c16f01c2083c12843fd8ee21a2c952825704db4d44682420f81c202743b8892f02de2a7c33a80d5041e02ac4ec8fa501e624d49a0883d194250a45268fb91f2a3ed47db87ed07f9083e0708071013a1dc40b78a9f149a09b4117867522ee1a2c1078ca1282e3efc7ca8fbd1f6639842fc844f0c2d0bbe810900d0896407204ec16f01c212449fa82ef015602c454488e9013a188430f8251041a056425e874515921b4449780ed04362c9c116801b0b9b173404287a08b9b02ac05888e91dc603d4561875101660264774826b189112f605880ab203e4a4402e92f70d9a031425e821a8923038417780b1015603cc07880eb15922a24a3b86c71e76407a177c2ef01fa124c04e82790ca2096c070816f04a22c9c3438477268a073c999899127ea188454487a11a0a0214465874b1c6e09ac5a08011116a425c2cb808319762ab453142ef813a09b60708279287a188430f82ef265e2a243d08bb10d8e09b42ec8ac327890bbe03980710c42187c64e91050926452c04d840d15921b1c25e901e85d32a243d08a1128ee0ba204ec0e102de364c6ac92a5013a02ac05889d90cba095a04ed2a501c235640b78a710d1a4a94070816f1b2601cc04e919d04ca2cb4a26409d81c201c40b7809d041f4b046108252813b05bc54f80e11ab21a3407b80ef149a364c13c865116c22a246578cbb155a32fc04e8a5683ff0bbc61740e182de2a7c18f80e103fe083c24880b30ee20ec48ce920b231e459413980f51576180c71a915f003617a46ea8ee8892307fc89a849102de2a6a248c20f016207fc0708771125e03cc9a08ac90b9a1242107c1ff02de083c8ce916522be17ac445cb611edd083e0ff820f15411f761ca8270841f07fc96f87dc83ff03843b8816f22ee1a2c4ad81ff13b2259a0ffc0e10ee245dc345895b02de259c07092a5287a1dc4345866122ee26ec13f839515f21242070c88b03fe459455d801b0c0603848ce8273231e199c1d8816f041e1a1c31382cb0bd238aa107c0e103fe459474893c9016202ac7f741ff83fe083a48ac4352031083e107884c9203401c80084411ffd1d26814901108824072107c88b226a03840b78f0101e64b7c56482311e823d3c220816f111603840788061016202ac059860f153e1d249a0856b15324a4405e8901122a24fc14d820e8e934414029874895ab046c0ef40e191162da407e81cf0d0e03842f5909704fe09e48af86270026459465188b281c3) (q (ReplayFast.packedGroup 6 0xef66068beb09662ba219bc3bd13d90c8623788f0833b0cdc19040a5814a2a220c8cb57065e284a052c19d014a4d644978191097a01f4077886d1eea1d143a39283092a11d42538a5090db06440ce84bd26b20294922849510da48d44fe905f094e1b54941492f833a0294472cf6306810ef65068a0f22d2287216bc279046209fa11ccea51ef60b5c799419da6b208e44eb807d1416273c0ce83bd0d3a06c4472419d941608e44eb83bd032201f407b803500f612f431480971b7a39847de886b033a3eec49784511f7d282e11c89d7077a064403e80f7006a01ec4e78345075621ac0cd83cb0e8a2e3a467d3190b9e31ea0b8c3af11e616940ef81710b2d08e63d082391c9e12f43148a0b1435103ea2b86a10237046c08b840f058908e625e8629153e00dc78688cf0682274411c8c0b153628345a983231f79233e4678a9f897a18a450583410a0e24fc866847b18152a6e6058b570c223022505c191097a18a454d89b514163d8a54dc92f1e4918de31b842894370d0478a8a9b1e4a1b9454f8a1b15430c4c52e4a9f9b520c545b14a9b98161b947924a7187560f041c68ab694c73c6c790912f1e2500865318e6500423f4a531ca63089611347374a639fd6113c73549b5936a384a52bc4d909c23aea15fc09b04f106460c882be8eab3d846228e5688df11bc154829f172d0ec625e8628857f1d5425e886d00fa0ec49f582be8eab025c3aa83451f7123961d583bd03f223948944a2d950e300c0928b128eab1d540c8c191145a01f23aac4bd03221d54052926f10d91d563aa80971e290afe0528629057e014436b49d193a23c52528c2790c7e24ca427c7731e61064620381908eab1d5425e807d15ca4c849f5834503f616a4833884f0f4d28e6676850a8eab01f41a283ab27d64c840fd85a9097a1d5231dc38d1b9118de31b863a91cb066c4724a2d818e2eba510c6331e0d27465908e9892570b7c794423f847e3e020dac1f703691e7e16a8f3488df2fec14d8b9e8463098c1d04191925608c40c880a525be0afa118c07d0322029425e892b28aa4fac4ab8a9918622754922851f05520d043a282311eea50ca15fc84d1ec60d045ae419188de1e7c510879f00fa11bc5aa945525be4fac25e8191248a147c1a08745057e3dd418f479f8f3e11ba29fc1130a7d24ae03e93eb15ca01446fa86d79a0a3d8c3a2874b1d9111be25e86290dae01f49f5932115ca12f4237892b145a07ec2d489d0945b0d1411c8c3093a312f4618875513a124ae5008f63257511be8898471068a21447dc8fbd10c224ac675446d88de11b493781cd03b2065215ac2b50a0d28ae1d282c894434b7c4678c31068208e2190c321147126662c8850091c3304c4cc848b182111ee4708e98886311ec51084311cdd2886224842f1ccd11ee7348fd9087a3f8a218c4311fbd06464298ab313a228840c8847b0c223442510ce6d08623f7250ac579163d282e22d930b265d27be0e6847493bf3cdc63a49d99a32259a4dac9b523e639ba4ddc6e9169622a42cb49b5886a26d2481ce991e26440c794467d8cfa49ba47cc90311f20aa451649b5887a39924c8cccd16ee0aa4641496787aa1ba46e4490392062c224adc51f0a3205343a747558eaa32ea4a8c777219d250e5b882a316a107ae44881ea88ff389c74c419188fe064249fc9df1f7a1b7c7e0493b8b92130a49bc94b08e524d63378296925f2dcc65f892b8c2232f2481ca2d05362b7a47cca2d053e2b6a03ac01500e9237e3a8830c919f2d547b142ed9402183417646318c6227ba465cf2f1d420b4c7a948c581da23e245ec58d1d05220695988de8dff16fc44043818b060e021d1c5cf0745086e448821a8cd32244481435d8d520d72137c6690dfd0326064826e91234f2400e488f8a8213b42df8429003e17042604827841a209a26bc02d09ad222ea3b944c801b177c00640878406021a412c3b111891ea61d788ce83d315e40f4438187022bda3c8c20b14151e064da8c8f19251d264c28b86857f0afc7dc46d79f5a24dc7ec84371cd1197632e84411a41197680d842d204115d626c85748c871b5c68741cf839e1d2230bc05b003a3dda2bac4df1dd512f602d807c8927292c7a3432b97fe330465f8b0f150632e40a4c1e310490276448849280b7052404e84bd0656016c901809d016202ac2ba405b8656052402d809d04e646740f98a888bf71a1434381d68aeb052402d8ac9068a0c1e184830711e5124e95a8c8c865702741958149097a03f2182cf91040e0c12195c149013a12f402d809d27d60524564830d12563dcc18442ef94de049458042e984f20e9413842c186c609da0a4c05b013a052424991050cca3564564885705d20bbc500918f0292016c882809d0cca35642498ac9193a215c17482ef1402462c1328e3700ba2e34300820b06561b3416081130bd23b2a21fc43f1cde4664734443f887e3f3c2278fe2887f11242218fd48657052424991cd0cca215c41e8d1e85df18041858a03029e1032174c2f705f231a20e7c2ef087e1114809414985d202740a481ce85d3027417480ab041602c44798149254a0caa0a4c575013a0ba4055820b016223cc02d83af029217ec771414980b60d143ba910b071a43442ba91e1029207ec17480b301623dac30b809d0156082c51b810110ae250c061891b0cc2) (ReplayFast.packedGroup 6 0x2925eec05322292e6e1e18776952b0a8c5cd4669a5ee10268c58668819b2a5406680d108112f3e9bf92348cd319a459385bd26e92cb627792e493cb0694596496187b2239a336c3990cd9257e4af896113c928c65188bcf176a28d205fc0bf05892f561198e2288db37242364bcb81da49fa5d8c6010bfe34125d6d1a70a151aae2b08b34837311cc35581b8965f345c6e44b2197062cbc5be49eb87560ce44d8c8b704a925f60ee8caf164214c481d496192fa27ac8b489b092bf257c2988960973f037472c4b6b8a622c724f8c9f10a622bb222cc45905212d4e1478920947728ec2988bee93cf1e7c65749af96a641a42448485138d269e1ec8cae92eb4d6c51f4973867240f213ac65104e925864f389a702c226ba4afc95f12e625840b0897494e725bca2044d19fa23f5c2688fd293932dac53989c9055226ca5cbd18b07aa27f21c7c02d0062382a03cc38f00f12e3e9c0834494d304d45344893841a0564104828d0432099444947a78f4e49a42988aa297170ab461c4b87815a02d40124b6b93062dac1568b7e96f730245f982ad132d2de617b8dba85a70b4c7894b77a18a2c5e9f0810f02223b8a2b3cbeb17e60de457443559b1e42a497b434b86aa159c1a545618ac215e458b4b7185fe0cfa539c2ab054e3222334d18b164e19a4539829096d3358c2b44b63842e09525b0c5911a9d2d7e2918f87067d2d7612a8344944b118c24d4999a7323c7a476ca25027a23cc089830c91ab434477d89991ed50d9e46a88ec83af0be417d836703ae077a5aac2d31d4d19ce33987588197032c72d4b0397ea2c0c1be8c5495f70ddc57d4b53a0da32f25a8cc7f07062c3a382c5490e092cf6470851c8f3f1e7c7ac4a2580264b52339c8270ce51aa69238c330d5249d21b3c1df06ce26e22b4c8f306190d2e1aa834b0ad11afe3a286be8aff42a4a2045678ad2159c2bf8b3c8d7f1d2c3a88c7487530ea435f479f8f3e3e12470c74b0ea21d4c63a411b82360b1a451c8a311c126765128f589147228c4ce4a259f0a0b7c75348d9841a05640d581a1122e2362509cb97175a0cbc51248d98356068446c464b9426192a594cb290d192d2e37d855a9653373c24b46d3883e1b4a585cb0b05ba0b447614b0b9da20b3c7fd4af38de61cb255fc771155d23fe04988fe955f016c00e8e7e94f728bc85e4a49a1ca2452382c45f03bd0d961b2870493eb3f2c7e4870d1f89017e0a8805e93b340bc8188435206903865bc943f01c2302a067c09b13b1017e067805e8c87190c594434f8d1a4f043d24323869e2bcc4fa832316150e2e319838a942742c41f24947942629244a38a7a94930cbc1938caa8f031e04524844d089e40a2524ce7b089639e2488caaf12210b5616a82df1d81284e6058bf9066a29224a3c329157d2456509894708962452596c133033223dc0124a13a02640a4219901a9337016c00e8dc917aa452a4c2cded1d0d0676509899b03391d264c28748964b09441894b2193ee397c8b48a60963f011c29d4313862638c2589c6bb0d7a1762588c0b5015a083a4a3d0110872402a49cc8c3016d1e06809901108a239ca39ecca3128d1b5e785827306dd0c4e36b809706260f1a36bcc7300b61e04106915f0c0605642f487a1109a2a2465789b71466199c36b84b104c60b2483790b31c362c44a22873d229e24e4a1d8a6114aa1fe43f092ae96232a248598caf18ce453c49c8e8d1cbd1e0611b884c88f311e43c0423d847a388a53bc7030b2d29a6099892087fb17941fe83e693c7491453b4989803e24822cdca690b3526164c28b8b131114be605852b0a5e292232ec65d2026278c8064b09887a405a529cee514a52be62198fde8e0b18f438248a1970622845bd4af7904e403a572c05b0c51145e28b847495bf016c24b4adb8c023bf256ad0771e2d2b0e55d8236956f11cc06791ac846f08dc7b88f00828f2f740a38fb8955b22cc2ec4aa18bd6456254fc6d306152a6e5b98983090e2df2509ca1316be0c8c5c046d7a13e462c0ec805528361b5a53ec0190306245a033c02d00cd255640386df12a929de71a851e94bb07b43c94a518092358249cd14f00ca24e2196c05b132d06460c88da915220cb451f4a33a1523a4428c851b0c1638d24dbcbcb044a28041138151162106460c88b8086272a244268caf136e36a4189832d14ba3d8c85990a914062c9c48e918a93f30b4478949b990da0b224dbca89109a32bc5e5899b9b520cb455048a3891212144cd4643914632341c48b008aeb15d432148a3870a0e0c58f485da56a29dc60644479146217422344799372121c23c89b6937332644dc4447888e411c2248e8486970d2c598409982f602624f0c9e11e69248e095812913f11d5690e91b686b70be41ad81de87b30f644914343a66a1d52052c34300fa029407893cd00a600cc9ac8a33079a1d144454a33814a4f3402988e494370214544434380fa02949e6805300663c3402d86291ec60d0c426413992ba06b409c4a1788f6303a2abc6fb0aad282e0d4819f03bd275e4e8893f1815273e1d7886d249d25b63a88f08925f16f48bd419d981606746058b5306462832495cd1b016d23c64958e98894f25b42538a33053629f2449c02510db045c56a44bd903604f2253c2a91125029605287a0866f0cdc50b446fa46a1252037c06f1e21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec1e590db0b521d0c48d82770ca2335c28287a0896b18741b9434b86e6065412a907b05ee07ec877834a86e70dcc25a833f16c60f6402d85f0896b06549f6921723520f644ae805b03f60f2c87790db13d616a43f887431236171c25a889286e7065402d91a9242e09cc05586ab05ce0ce41d08b4f0e060dcc872874d05d6277c71989ad1f12224c9d28f8d1b623452449cc0b127a3262355c19504aa0cfc0fd90ef136225cc305888a86bb506c28f944084830bdc08d419584aa06540fd824112e60d741e58747234207ec4bd80b11126269a1aec24104aa06540fd897312f60ce4139866886970f0c1ae4241832a0ce40fd825504824ccc86580f904fe245c57d83c3168109060ca833904aa03b405880ab048209dc0fd83cb0e8a081c1a5929112c109060768195067207ec06a838d193a1aac65787cb08f62c3401682408d5706541c68273016202cc0fd833904aa016c8e59097092a16f48c589eb045a074400d8a1b14f90d2e6088c9d02da245c48841958696065407a80ed04aa081c19f907b043a0f6436688952152239a1a5c19501ea03b412a805b016202ac139849523163de46d2889506a906560ca827e855f19e415742418f963aac751824128d1065612a833f05fe0d2c0ca830f1b9e095410f821d16c609e4005837508ee016c38888fd081a488402d944528461aac9b748fd80b614dc24a47119b920f541ca8950869709e49a2825500b60cfc5b182ff069618e43028d048697095419f82ff16c6065438888fd04f20c3c02d834b072a0d846ea434b84f20dd4999847707423724616919506962b344c5419584f24d14999825500b607dc994839f1b7e06d40608afb032a36f42e388b705fe37565cd87589b9f23f46574545815602cc19f88f30a8a3b8a388c05b28091bb638886ed1fe1370e7f5870f1fd90d9645883650eb12dae4fb8b6b163125b651c83d48db707dc69746d38da625b2304c5130c121a8c36d4dbd836a46ca4d8d217136130366068c090c8e2ffa6ddc7470e9a1cb2689c35919392f565ea8efe995b2ebc60ac0c1126524de2df8936885f3d5c2178f5a9487344c5214afb818232b22b3c567182a0e0c57d4c1b87a24b42554c95d0dd22aa45a548f591ea3d825a8cb5117fd2a565fb8a95183536c67c586791f1136a67ae82589b4b081c02e8024832748340c946cb8b7a1b2a6cdc8e10a4134d64b48758984b2c6c58c8485161d30569c78b0098230d8c64e4b91890a301a3f8c7f1172230923f8cc151d263042033c067005a1fc2141cf0f1dfe0a0c78f45f18be234d25bacb7d16ea3382697c05b1b3603f22efc5df1a5d36762ef85dd1f25309657885791849366ea1380f896eb184466f4b738d9a4d12450cb7516fe2b3c4508b7296ab3cd45aa8f589ae71b3407c412183b204840654d6384d609da49ac1af27c10a6e49a829a9ac3433c17d86e8915722ac70f4d59889610d476e4d399c4a3c6269acc0b1e4a34b636f8f289a4b007c258901e82db49140b64d21842e48d2609c0071b4923f683d847a8633304c18c44e591fa1552267c4e5099e3f9a60fc08b01a5149e60f85271849347e75382cf1e6929de24982d11dde3cd24efca77074126567f08fa9132a3e72353c8e10d4e277a686c59d0b42168c6864d079e3e08f611e8f46847f3c7c11f8f46969349545a48d069927448c1d044b58b3212d466b4bf5807204f256cc827045928f65358ea8930f28f44c38ad884eb422c13a42b5856a16625a4d255169215e469a4b918aee160c5764995850628c24c5cbf5166a30424c3c579172126060998732926b261c696429b9302265414d898a89a73f942698fec8fdf0a3472346fd857a324a11ac2db1dde41c20eac1d50fdd084e11a8212882f311c20b46d78dfa1b5a427c89112691e661d5884e836b02cc0da439187221e6237fc8910dfd2cae1058b2a9a2f081c6b944918df61242688c7451df1343e2ef8db099db0d8469c4c498ea23122463c639208515be39288c687b715bc1ed485b840e37c22e5c0eb0b951fbe0e487ee8caf024473144678ea6119a32ac6550cae216a675c2db0a5d333616d8f6b20e1063616d8c3320e1062e18b818d0316390a0ddca6b037533263a2916e989f04d4099802493270ebc8d743179d8e400c0c48e70854b0c5c62782a51325050e2ef84df028530660ae815f1c2114be2978c18972b19bc84f49a18e3607fc24389a08e6708340ac8732866b0cd460542db99920b645ca8e9e85b30b6c16c8eae99933cfc7a882df1d3923863a288e09983251c958848726d932ae7a38f8505b63d620b1ccab02c532e64019159046d32ae37186e520ad2fee80f88e917f5287e50f8caa96172c2c7f94a1f943e3afc16c8fca943f0b6c16e8eb2866b284c19a8a1e99573ec47e082df1d61327643682c2895712ac1d04b1596322c5429389f6896b007c09084b50851326682a86df20a10d761ae941d1dcd324e83c8024991f173419f4b5384322d4a646c21912413226593847106a93216490822c99073f1c36f8fca98ff04544b74c7b849e0292637cd8d0b923672634ccaf0f4e267262ac1a7033621aa622c19508e930be00a93768d4f1a9c28c4c21819611ca24dc0cb0935304e1d682c288b3099422c4bfb8e8a2cf25fcc0ab11d22e725f7ca310a220a945594417803a0ed420b4beb8492) (ReplayFast.packedGroup 6 0x4f419181fb075606b485f90c10d22045406282b685cb2f4c1a0413d864607ec1d582e5103604f41b4869085cb257419180c10186031448d8b2b022a0ade29b8340815323bc05282e506460d042d480a9056e29ac33645a983f60eac09b86911ed60454062853797a6214a248c0a502010b961a0832305ca42a44294473835e2dda233c0ed03aa3b8a1b4c95d014a02a41a0432388ce0c8c1d5803500724ccc0fd93450b5203e486580170026016c8f0827f04f224cc57d837506820f0c1c68dc928da171c2df85cf18820da43ac88990db212444504467875600d401c90cb002602fc5f8852312650c8e01c8d3a8267005c011813c815304cc09a81fb0756246c07c81d5015234c2172c4f12589083e151868310fe467a0ffc05b0f4d07a613c88d104d20e8203cc2e5014a093402d8079092a48d407b80ef01e631341e8807100e6093c3e08279041e07a422e809b07aa37b401285a508aa07fa0f4c1e90a6d083e052824d00b601e424a923501e60b9496f824f0c022d34311907f0bd20c8c1078f14864703cc07b80ef014a01cc23342e5814a093402d8079092a48d407b80ef01e64b7c626807100e6093c3e0827905ca0c8c30090150c4617a452684678756478469d869109690c8e91a85370e8e002c7ba89b526d90b9631d809b07aa37b40128a4d11e616920ffc63b0e2101e6052824f00b601e40ff87a71e8d07fe03c92df00b631345ed80a5049a01c4039824f246a031c0ff846b1e2a002c1758ad305ca083c1d58bf919590b964f981cf01e202ac9758467203d083e02d936e83ff11cc0f4c00b1e2901e6052824d00e6093c3078079246a031c8e682e528aa11cc3a886530e8e002c7ba81e9041e0c2c04893ea83d3016c0ff871b14b607a419142e580f2031c052824d246a016c6268bdb00e2093c2359015149a0eac65681fb079a1b343a3814d05d616948724079a5be016c62683d117b60294126807100e6093c9a0891100f217a4172897312c24fac7178a9f0e3525ce052807104f2258607580f112e50b968f0918080f3016c3d380a500e2258413c80eb01e21b3405980ab211625dc1d591e1079a3da443687450e863b1469982e519ae01e44ca497784f225ce36689cf149925864b08cad1c5e4db24b0c0a500e203ac07886cd04e6273c34e8a4c922315f464f87510e8e083c9f848fda08240e421c903e917b112c67d48b58e8e3a5a449c685201120ae3008c808fe3012499e46ab8eb20bec46d4649918231d4261461d997a26f42418cb281a7013406945f180a649422a2c8bd170d1486201851e88df289c9de896486e727f423a81d3039a07646288ee686d30bfc69a435da46a19c4756429f80b6214c518829f156506d63088f24832b06b45bb40bf817e06d49999345032a07ec0ef80c12196016c5ed8932832b06d405f8195265203040fb897b00b609fc13c83930d5506560ca882d067e06d405f824b06ba016c5ed82e90c910d7607e805b08dd06d605f80fd017e09fc0ca81b500fe0e6419f80bf26664d140fb85a928ca095417f821f06b906d605f943d268a4ccc0ca81b5116a51940608c4e836b02fc13c8255032a016c41681b523c20e5419f856516c60bfc3888271185a16fc1f8836381063dba0dac0bf04f2016c5cd8255017e4d144bb833f07420bfc1b0826d0eb104463ac82ff168102fe0ca80b3218a0454088837300723dac125827701560d8c9f6921700b60f445ed81b50c920cfc0fd90ef0b5202fc3d3836886e706541b18111007202cc7b5921704ee14840fd83cb21de0dcc3a185c706de219a290d217067e2d8c415896705d63f6a1b1c11112ba065401c80ed01ea2ddc0ea81df015223a454441b59b76450464f8866822306540d690c516ee0454088810f036a07ec2d48363035a431408a80230a1e20b401c87b909cb25bc544436989ca38cc7bf4363a1de09541b989730c16148454441b5835a431408a8c8e832b06d413f81b5032a092c02d83d117b618741b181fb067247f41e58747193e02fe05982770b2e219c37480bf194e046a1b1c61d032a016c5ed83d1230606d412580b3016209dc19f8363242e151491a886706d21e4402f8a888a8b06548c1805b07a22f6c30e8363036a31a21b4d1410dd2165a1b1c0ab036a2574058833f11e6065413b824b01da03d42a28ee30be20da41b1872d0e8a2da230ec195036a460c39880b3096917c659b89b911be327a0dac1b523c206d41ca81950be203f49a2824b00b609e45978495246a09e402d83d117b60cfc1388019003e28ac63e830d259a1d4429b41b5832a17c402d81b503f6432c07c8bdb182906d60ca85f100b609e430e93291b7e06d406086ab97b609c230ec1950be2016c9a2824b07420e9419f929d0c4617ac25a45f18be202cc30e91e1096918762f880b30c3a0e5425a461d815602c402d8195189a0cfc4798bdb07a217c412580b30742187435587a118da05bc46f82ea8d571e840b78fda8c3b03b407a89b90c9117c68c181948a87142c2838f550b2e150c2568a8a896b1e849af8a888697016c5478485151906560ca80fd01660d2a1b9d21703f643bc4f5434b84aa0d2c8f0907b069647840ca8255040e485c8d4833f043a085c17f86cd124a0dcc02d847b28d634a21b9c52f1a4a239a1a5c34b06e6082c0ca91a904aa485c9f6811f096a)) (q (ReplayFast.packedGroup 6 0x1f42109d09d0f76084a2cdc07901f90dc668091a082f3098c84f829104321d348fa817906e10db6332859b15fd0dae131836b03a60db257cd18304fd2bce46889e904fd0cee0fc833a941b27b40958a0c95df1c74391882695d732843d24913808e2e1436f913712252b8e1ee834495bf0e6c1a242ed94660bb256ec6870d0a3d92489c23b12252b6e571897894ff3a9c0158e22875f0ebc36c88288c8b2afc31086570c8917de7168fb31f6a3ef463180490bee4d32467ca7f00f5223e33b8ce487eb223c27683f5002600544674ad1835e2c5c4864acd91a202da565c0f303ab075492847538ea21d4a466c2b91ed111ce15c847283ab0ae40ea43ad875a2bba45ec4411179231600a8d248baf175c46648ad857223123f7c2b911590a8e1d982a28a2f1d4428b45218daa148202ac0550fdd08ae11585c9040e16f45ca8224956721f45af4171802a05c2538c39914e127961178cb891db00e44f24133826623b2325c5e50c951d4e3a98d10837725740dd4a278412412a50cc2b916ed23362e48a188b3718042cd464592ba2bca033c4e10bca23340334489891211f466342ef85de2fca0e1c2a3038629bc02d938528710a8e0e1805b054650c4298943888df02cc32242a3944e0a8c54741c3a88a11bc88640e583860392237cbe70a6211ba557d3011389120602d8c08865b301c600893d09020cb214ecb5717320a744cb43bd877a0772556c039035a24e203ac07506310c5e02d8b32831702fc19d418783160c5c73c81871d99213e062884e912b031410d47ffa8b21ffc66f47dd905a2caa3b4ca8d12ca122c54747678fba1d9c3b48c868fbb33843b78c8a898309fc3ee8278812b4bac2a085cf012a130497d8894953f0bdc4b34a8b81e628d253ed0e3104529ae01b91e494b742a46424a51845e0292524c6010c45285650a85830aee2c6250aca1519c528d688a83e9009a013c5e34159841a0564623805500b22f1a518c86910e6177a50cc6d11afd25ce28692ca852b463414a8973045927d697b8fae8ddb27d43768dc29427112c57c46f5815a20b2335c66b0de91e2e3c5827093d715a418680b12689275688a805110fd26c6066926e935b386c7a18a511ea1253670d8f4d1e82253477a4995817e0d121e4c7730791262e05f825883b72cf40ed8c74879307ec1e441d79162075a3f1c7e320422c2473b497792ee2b445654977824a2d621b6d20706d91ade34a86b6907f2c0c41f8afd06ee2baa41fc37907062fb2243c9c1196a121c66546bf907e140223cc6bf0a310cce935847906661d224b9c61f04b1252638d8603046d243e275890e8d67113c359466982a619a2478c62922be2c92477c0f317b9235612680a48de7363c85986688d1315041ea458f8bca110432541d58a1e013400881d5034a21aa258c8f11e2d0b5616a86f312220e7c32280b3016a02b4544858f11de25748fb9291203e1a2425d84b11072483c5244689804a36940298b25093d163e14c8a890c8a02b405a82d50de624441cf895d0b1e47dc45a81cf2522407c3448839096227540128da51f32014c22b458f8b22163c41c920f21ca197216ac6f312220e7c532873121c21d5ca20852f107223544b9895d016a02b40d7901f219a2c2c16a8ff71d9d0d4e5018a0106a523564a494408de733fc3798a4c8e5f216c12946f58dea4722379ccff12220e7c4ae87a10b22299435e91f7012e4af44bb821f0de61cbc46a80b5015a2604183937900490cd619a8a1306520c9c51a48d5873e16448fb891112ba2d84842813506121bf446a4977962242141854973a0fe486c13d496188ee1e9c8e689ae92231914955884b873e212a344c7710d1122866dd8e8085330e7c14c884b8e6219140d58929035e4384532852f07b20b6c42588938afe0cfa14cc5e90532188c30085ff073e224c45090851a0922862c88c1a91270a6405680b50bd2188c30085ff111506e60dc908a8f533f3c3f68fe31d723f64018932a8eaf1d146ad46578e461c7445f8aac8533016c32b849716660a6441e8ca11e3d0a663ab859105311d5e63992d10cae0e7c02d84970cc328dc8a84657873e09fc33086570b2219943b8839f05721d5c80491508eaf198432b82b9035606840568665073e257437c86f50c261d5c0ef84751bee2b6a3abc0d1184d195e332877103820e7c4ae87310e5e353c2f486f30cae180467e84748cc30a640d7864485330e7c3b88aaf0e6217a48af829907ba0d14592429987ba0a64127834485330e7c44987570cce22d4331866104fe016c0d581a1201e0a645924661873e36ec33088b50b221994333805b04ee09fc4688271035606841cb86a125a2096412980d30f520d22449c771073e2574450883d0d162abc51782b90b22224c8a848a1914223be2c887a091433a0402d839f0e6217a48af807d1649134e19f8f1489a32b746ac8ed708723b4a267c4d1099e134a43fc25301491c6e11780a51005145e0ec85168e2306043818a1903bd1a0e052912104a5075e0eb811a8cdb433495192528ca719c423883d5213d16a691a8ac08a6f4f7c63e43ab97aa3c7a098cfbb1d6239847d98fab02623f021b4cadf09290a16106828485cb247463e42b7872646ca09ec071014902a605280fc814f0c8c0fd813d014a0adc07c90cb0182030c59580a7022a0b9494680a8856f) (ReplayFast.packedGroup 6 0x15b21f6d14b04f105fe22d8368821b36442e884e3025e168c2cf85a10b3a17b4086817f0aba0fb466c8cc519a6249c33d81771046252c0db840313dd0fb63cb810d0aba4b8409785ed0b3e16842ce83ed19b20214669417f89c604bc0bf8d79025e17b49608d530d361a62086c10d1ab9062626e83fe821b04bc2f692c10b3e16840bf83ed212e1a6c26280150b0a062469f8d791aea04346b486a11c960b1c21dd2a321523342086c5a30b3e04344d28bfd106635bc40e87971ae210ec24741898312354c34ccb891bf116162ce8b1889c704bc1f98d9089430fcc6e8447380962cfc6d988d51a9111461f9812e87df2d9459f8d5486f71a64086837a87c317841f3426f98aa47ba097c12f1aba09bc01d8b4704de00ec1f7826f08a213b42398daf0f3a20ec406826f0ba212843cb8d991b560f846d144a19b5e25ac6ca447384de460c6d343ff8b4216740ad83ff167d1146137918317a2369a20ac89d1bc50f8621c841484df36446d784df04de368c6d58daf0bce112c2288849100e0f82228c44b0b091076048808f083909be1378d9087eb34fc6be8d71167e10d4001426f88a209bc2e884a108e6138c6d787890dc635341fa8d708f1300b40188d3e8dc7016c6d784df0b4216744aa8bab2636201c42085330dc61e241fa8b6d1aea35ac97580bf18811286228826f09c612846a68e3f0f1334fc6d784df006225546aa85d10b4216744878bab1002201c6a8877b10821504975853321f216fc371845b1a8e352c0258ab51a8912862e88daf005a28241fa880117561dec59f84a1103235c43c48d74903338fc61e44e39b5e137c271802d07ea0fac5d58bc489c7355c21a8f6e8943377c71f8d6e88a31744545826e87eb13ac2d0859d177628221f5cb63103221ea137cd5d025f17446d5812f02d7113c7b7412f89c6364409784a107ea05ac6d5859d08a231d2097c4e31b323644271816b1b5636bc2d0859d0f2e2ce4625812f06d210841378cf508a20fac6f18daf0a0a4bd45d343eb8b4216742c6858b13b509be1b4826f025e51dc23c83eb12dd04be2d09187242a04bc6fd8c6d1aa12e9e4b58dfe9673204c3bf8849174e31841fa49db9a4e2ce432380a31a46016c4ed4c7589b633c25e4c5a30b3a34342568d0889c736ac21e8f6e89b7167c2d0859d19ea12b467c416b9b5e131426d816b09be2f245338dd882d736bc26f84e302d63642271c4e31ac9012e2d185a1009531b69678de089b7136c6d7496b8b42167436f896b16c931a627a8c0498c731ec6e54c6188a216125b6c5a10b3a35ec6308b6c87eb36646d183f51b3d10766dc841d1ba525562d0859d12a9315685c8b6492ab255498d4b3f8b46168459f4b63886a10521b9cd8706e52a7e1258b63153d11267a38e4d08923d3a359c6b31e2931467268f41089e3d3a359ce4d1c3603747a08f431e9e012435940e783e2039a626c5eb04b131164fe8afc8c33186413c43db83ca0f6a616cca10d1d1ee647b87b89837014c6104b318c1e2bea555c14d0d991016555840516613056436802482f30dd40bc856686af031464f835705212fb602d8079017e18a2322c77117d90ae615c864495a30ae4568409585720252545c2b91515062e15c818a95bb0ae456e4aad85722ab225ec2b909790a5615c829493170ae44c549958572265251ac2b91469304615c8c5491ff0ae447f46578572195a233c2b908cd11e615c84788e230ae438845438572150a0cac2b9032902fe15c80be8c930ae432446ab85721aaa0ebc2b903ad0d6e15c835a86bb0ae41ae437385720dca088c2b90221303e15c8d1286cb0ae41b24c01857236a25fcc2b9193924e615c893891db0ae44764673857219ca382c2b90e092f3615c8bcc97db0ae48044bc785722f1a57bc2b915ed26e615c89b88c6f0ae431b4be785723ff2436c2b910d9282e15c8a0a97bb0ae481b48c78572231a5eac2b91e092f4e15c8c748ae30ae42b84b9d857230b22b7c2b90add2e6e15c8f54972b0ae47b24b7785723b8a5b4c2b91dcd2d8615c8eec922f0ae448b4919857224625afc2b91a2d242615c890891ef0ae447b48dd8572237246dc2b911b50b2e15c82ca96b30ae45ce48c985722322461c2b91185230615c88c0917f0ae445f48b7857222da2d2c2b90b4922ce15c88b291630ae4458486f857221ba435c2b910d523ee15c88fa8d230ae4348481b8572206a3acc2b90eb1077e15c81de96830ae43b886f71165234e06d84ad11a5254e15c88ff04e1250e0099428903f254c4a147a78e96207a18bc3170f4d299646680a480cf056c0334969873e299222cc01308b10d5e02d867112d23d2c03c825285eb059c3fc87f50fc21f9c1ab82f48e570ae433388910ee22c44517872b0c4222fc5a0836882f303144488178939f03144489223042e273c1328c9f0d8e3d2a315c5310c552d06068821a967b2c2c1d04459803e116259bcc8d11012cce24992d91cb92c5e8c58368948317ac8af47418af61d02491c185162e2a5c4918a40962f04940938c0e96234a94585c2b90ee240cc34548298572187c02d801d0ee220a43224b09857222cc41382569607031ca324aff8d1a41aa57ecdc918892bee11780a511312ade15c81a51b922cbc146881b0e6522f6089890c886722f4826843320a51f16332926f156d1eee2f284350f8a))) (q (q (ReplayFast.packedGroup 6 0x34846e489670dfa0af483d8255093e306a07fc10d05aa03fc888833f068a0a641cf846f003a09fc4688255035e069405a819910de47dc8fc8132821b0b5442580ff22220cfc1a2839f1ca609fc10b8397130209dc907886681ff0a6423780ff0ee22ca207fc46f093e1c1c48889610f51038e2c8920e81b73ad475b84351d7902366dd8757011902565958306811b20a4450406b851a2d7a02bca7504b101060758254806303fc017c0c703fd00262b98ce31632160466540058bd222fc2ec4003811a369c09780030c0217a401780050012138401885a10b3a350c0ad862700ae14d4117804100d6210a046c02f000a02340ad8d42805f00bc2e8408d800a002427080310b42167470c83e0805f00bc477800280af000c002800909c200c42e88dab10560fac6cc400380063652002c02f025e001402b92ab1ad9015e0028057005e0694046812e80af001401786f5025e015c046c3f30d9e2864017405780ae00bc01c812f0b4616740d681af12ba23b496384bd08a2375c3678dd908c6131c6844057800612840974005800a0254017812f09ee045402b808d034a417202bc02f025e13dc34f84bf01b6007408a92bf0072000c04580cb004a2f2402b84d908290236017812f09ee1a7c25f80db0072038c0468199016d038e017812f09ee1a7c25f80db003a00e40ef813f11d1036e08a803922fe04e40cc81a5015e246c0a881de812b00142cf859d012a123466c4095800635bc07185a30b42330c22d8d71196e10d46be4005800a3592025c5e9149100162e8802f025e367c264804b1a8600b4002877f25ae36ac403879b1b45012e001802f01e617c46ca4005805e04bc2cf85a11b3e12941bd81051b122fd477d843b28ad000e0028d9f000605ac1f7877b10020024017812f00961a043648095112e038c26c8115121a1962025c0950096081406d800302d600246bd85e10219036e0b580090f12000c1f7877b100206242f080db07cd06260b58003031108160b580090f12000c1f7877b100204bc26284ef07ce17840c4cd7b1aaa06246ff404b825e012c017416b800a367c04a812f02d613dc6b2416b812a00bc01992c51ac90256004800309c209bc6d3404b80724b1a001c00304fa377404a802f0b4216741028d570f1e36dc0258813108205ac6be84e10a6a0574631420584fa000c6ee809502d635f427083fe82d737cc0974095800600146fe400384fa001401780950006375c25b8ba908962a2c6fc4003812a09f4097869f02d61b3c001853d040a13bc26d844b0cb108160178079082e0a6455c812e82d7025403c802f02d60fa403c812f042a30bc102421580f242bc03c801d005e00cc09785e907ee247c14c86b882d70254017878f00f2001409784c509de05ac2f28ba908960f5c6da80311abe012a0b5c12f09de131400e802f006609f42cf859d1b66376402588131022212440e841d13d206141b485870b1210e43898dd31b9a117c50581a9033e3cec6fb88f30ae1025613e8005025e05ac04a84c5042a375c6a484f707fe35b210ac5e5042a112c5d44215898a001409782150f120f9c400877b167e35442778d5287af08540978d7509de35e210ac12f09fa13dc6fc416b84fa001409786cf096e1b242f280030d3e2cfc29e877b10022194511844b01c62f0432c4095800a00bc0978ba9001210d422585e5012a2cfc3bd880102d637e45118ad11ae905ae0028095167e1dec400812f144604346f98d78812b00bc6a88d53012a3532086c02f012a22741fa400984fa3642001c5a30b42179421a8b63000620341fd880126e10016002802f025e002426284c7099a043410a837b02d60fcc5688dd88013001401780091062203c025821504fa1b3c6b68db307fe352401980f3224109f609785ed214e00ba10ac831101e001409783f316ca11cc6ed4009800a168c2cf85a1168a0dec25284a3001204142dc86930802205c4098783108200bc09785a10b3a14cc13e83d71ada35a42f691831af64b043728d3f1ad6515c6c682e7042a359a1ebc12f09fe3704843843b1df509f60178bf5021b00bc09783d71ad900162d1859f0b42132413e84a509460014086427d8b461684418877f101e201c1fc83fb0b62447a0b5c02f025e181c45e8658821b00242da8d5f07f5036e27084d91af100be2cf859d19b2167465d816b06d23574086844f0b4216742018cd30b3a249c13e802f02d604341ef812f0a82107c22d8de51afa222423c826f0bd2380a017c02f01b6100e6ae84030219036e2ce87e5189600bc09785a10b3a13f427b84370aa615543a581d101b633d221bc10d1aba10dc2268dea880710dc2278dee805f00bc13ec56d175100be2d0859d19a605ac13e845b025e31e427e8403021a35744ad87450e96333c4ae802f089e20e2017c16b08ba0434097859f0b3a37f401785e90992076c20f8d1c84fb04bc3288ccf04f900be6ae810d005e37f46e38e0306f613248b983e0880705ac0979087080604bc63c85a30b42123c8548cc2891f04bc63c85a10b3a116c6c38cd2880705ac09790871df6167c2d0848f2546138c2018cd0891f04bc8438efb0876123a2b6c10d1aba113c2268e00887704bc2cf85a109fa13dc21d44e38b46167c2d090a91a15123e3509087097e1b640a9836908b6147a201c45b1b0d05ae6ae810d02d6) (ReplayFast.packedGroup 6 0x7f42a093190d12230430c8295076a33dc1d784c283fb094404886130eb2016c71f8621214e187c0fe8277229618fc45f8eca83fb016c0ac801d036609cc14a86d30b2e360c2ca40d382ee3284310861f04f209fc0699099230e13e4276801303fa452c1ea8613140e162c1188687130a2a22118c27f04f22b2442b823107ed07f606992df04a205dc8c384ed03fa2b24644915283fb034c84c80150c420fc496f825102ee461c276827f09f2328430f868707d607f41448ba3288a2a2465790b321123b6a144c05b003a12ac2cb932303922d2a0fec3690d0e3284310805b003a28bc0ed83731511034e2a6827902ee0f54069858d0f41034e02d801d0c3e188413c83d50df6452c0698ca103fa1a1c4c28b9b288107f613c827f107a215c1d081b784c6070a069c27f04f205dc310861f00b60af466781b1164a1534597809b1a32381c1b0838d036e33dc1eb80d3159106de0fe890883071d6410282ca82ef0a5c8c1827925be18841f883fb04a2426400a8011230e016c14481770e8a1d0c3b88687195e2a2446983d50fc6330468f887d149505de14b9183230e4264008801507f64b7c128828904fe09e40098ca100b6007461683eb06d2100c0db81d103a60d7c0c18177074229ec39584f306aa2bf20c1c1d303a2188430f818307aa01ac6228add1b1e1afc85984af080106de14b9187213200441fd92df04a218841f8918304f200541448ca107d6100c616836904fe187c02d801d14fa06dc20e8a2f14f61cac5b484f30b991076310861f00b6007456e83a10d7e1e9c1358648880730b41b48ca10c42187c02d801d039207340fe8a7d00d60f5456e84750d7e363c46090b30803086c11642899942188430f805b003a1dd4991885718ce0fac0e481cd06d22b7453e86bf0512086c43184c287f70a5c8c391831942188430f805b003a09e41fd82671f1e17645088a8887f70a5c8c1827904b609fc84c80150026461c31083f125be328402d81c30eea0ce442b893317e20e341ee831908ee231c56e86bf095a38cc1de87cb173e257a14bc403052e0fec1258ca10c4209f420e84011501107630f805b003a28bc589897f082b1bfc0e144038c42187c20a844701061a1c65084030f4110561fd8cb10803016c9f087a107ff016c00e80ad11da0f747bc43fb80b610041ff81d51962016c20083ff03aa18847af83fb082d0ffe7af8b25057a10541ff84010c42107461687711501107659282bd1942187c02d801d0d0e16ec1b480052316107c20e84331746070a219cc47076a08b49228a78883b328413e4415964a0af46584401888e020c14b8415164a0af42dd8400882b111c34382970106188430f8b4d082a10062858400882b328402d9251082a100c85d441580b64944608827e88071afc46083ec8803111c3438ca10c42016c00e94410802173c35344018106188430f83ec87ff0a5c3108273157e2a021fdc06b15010a5e14b8278872f1d1c3428665072d0fe622584411efd0fde1eb827887eb188430f805b003a1bec517859287df38f43868e3a87d722c451543d7a29618fc17486ac8753013450542cb874a0b2a069c45f01a50e5e616868f28221fb21bdc43311f90be66058a3b17c627c42598be8857b1e841cb82bd0c422ad41268279045e09fc17c83f10d650be66c7837b05f10e5e15e8621156a09e40708397078d0dee1698ba326460e340e581cd105a143c1bd439797464c8c1c68a8903960734416850f05a60dee508821b0f150be602d801d1b1e2c9c02e866505a64bdc534826704c6238459e42d3a152247485942bd857a016c8e0801f057a4312160c05b23810af601c8621156a016c00e81ad034a066448b8a890e6602b46fb8277022a3ce45fd826713e9076e6c785bb06aa19ac0ed42978c3e17a401084470106328434388bf22950a3e3c08f6e84fb1914361424184663a52020c0410d7a1e82020c16f00821a8437c9083109e0b2400f91e304ed01060b78041051e01040b791fd048209bc35087450396082c5d888dc848305bc14b827d048209da14bc04102de0a3e078827e84fb05bc8fe826fa0f62d72120c16f23fa016c350820b179a4b44459833f040a2c4c31c875880bf017c1b4404182de1a8402089b9081e0be416081de80831a84120816f23fa016c10580c304de1b3413b833f20f60d141218bdb0081090642780c5048109be0b7827e8487007c15e8270840b0bec181825082df05bc1ca92d882df090c0b786bd288105be10286a10d8a0e5477d816e848742a41ca90d0842b090c4a642058d420e541648015192d0706413822881cf02ec0734189850202f4337400380060ea20b5c003220d04fe001887481b3000c06c413980061ec2099c7250e3e1d62097c25916e20952088c47715fd04367d38f1881ff3c5c1698e9880d70b548888345053201ac12a810d08de0e7c468827f016a06840d5801d10d62b1c012406b821a0e7c13f81ab016a09dc468884b0e3a1c8c2c880ff08de0074577815902220a34147806b11f61d6410b8752822308a40058110821b24441cf9111021a09dc7b78beb068a0cfc54f8f5e821b04341cf88b512224804149829720fa33f455b8f5f1edd04361cf80ff053222d4740846f222225c207fc299073e11bc88882d501fe09fc13b80b524360f5445a81c11d02194400e8345067e)) (q (ReplayFast.packedGroup 6 0x17a43ac80d304c63b8413b40d394b2034c46443739de23c841ce8f1a86db27b44ac8a1d0702283a1afc9fd06d10b2e2769214857b0af47278f50857b0b2c15e879706be3dba165c6af05950af615e8f6f1e9e3d1421e8e4c86bf485427692df1e923d0c7a6800d1e9d0b2e96085c50b7a0af490a92df0a0a0b2c07b80ef014a01c443f8f3b0d8e0d7c1b0cf630afa08b21afc06d11fe09e2165d2df006e1a0a15ed18301e6275215cc4591a310ad63468ce485433fa47b7429792ae3dba11dc2411c1504ae11d812b13ed0a567178f6e85130c3c5d180e0837709f40dd41bda0a61c3c82a41bb87ba025a09ac71d0e461d62057c1f723f2257405781bd026a06ea09cd211027109f6002868c84db3f5441a8fcc8257049c0958a3e8477049c0948ae8846308ec489422b800a09520fed1810bd21dc415041db84562bea0d0c1a106d219c40058ae48343016c0d08c1d06d21184136823113fe07f43a88079016202ac94888531532235c45541a184da06840ed426d834207f402d90ff26a21d1c03c8bed0c523dd4117826d149a085c9a885fd0ea2039a136c0d50f423ed471687f11f6508c60d0875100f2016c9a28bed0c5209b4128420591c6002a0fec05b28cd076e03c81ab817e09420d0c05b28b905469a281511555060e22e836882ef4454090cc47009e0ea207fca5709ba3ad202fc05d00a6017a073ca891ec64e24682404d809a11d2067cbb901ce271a002c0051edd023613f8279072606c46e48362810b0e941d040058c42187c0028085011a0af41f8843f136a033c07f8687246a2a244cd827881ff02140028369080e10c2067c085000a1a14332843f0862250c84c408d8c42187c02d801d0f422a240908a890f4203fc1258085000a188430f80cf2132004c04687450e861a1c2188d1904f209fc8a5863f07aa0ba446984f90bad02363d080ff019e426400a80130496093c042868f06d248d413c827f1946060c07f824b151231f40028caf011a0cfa07fc7a10c42187c02d801d151203fc090c751120a19949e940ff95121e8404280050c42187c02d801d019e4b7c84c8251002209e407f868702421764133863d132608b2090c8bf13a232ba07fc27914a62a2402d843110ae0f549108f1f1342051c4b240cf810a0014310861f087e26d43438b9b07d902163d08621214e02140358a89000a016c00e8df7142232bc36080cf15aa0ffc25840cf836606b4a0740858c42429c002861f00b600741da8caf27c2033c07f87710d0e12d4a0787ed0a4621f42a4808481ff016c1da93e1019e2a2431090a7072e001430f801d0d1e2e6c2ec80ff075e293426940ff95ba12d2067c621214e0e5c002861f00b600743ba88571736176404688c9071a358a046c0ff08f60e6c56e408581fe11ec78c8f2704e6112c7458d411e4500160028121019e05dc125827904fe0214344809b1a3218ec647408584fe09e4544824b1942021467685a903860ce442b8bf1195e11dc0ee8e5f207614c4746408584963284310861f00b6007454487a1010a070c7c786ff150902163ba885717e202341b485970a2e0212090c00504960f740e185a91ef1033e31090a7000a092c650805b003a033c03580b507ba02b4090801b166e070a090c025067e23cc6958ab301a610547c340d38a7e5102067c05b0242234405b802704ee0ed431090a701a60014125824f02ee328430f81a10eea0ce442b8ca923ce023418c83690392073406789bb08ea219c304862d155238542cb8707098a19d40d581db07fa310c65741db9c3e3a844658d7683571c1c26286751eb60ff47a941a181a6001412581771942188430f805b003a06840e18f8f0dfe176455982b4834300141258ca10c3e016c00e8771082a0ae2090c005049609cc86f81c3000a1dd419c83c118e232840bb80d30c42429c5ca85430b31034e0bb805b126a18841f8827901a619442a640d38c42001413f824b07e209e491a854d0c76070a046c05b003a2c2c14a8758800b05dc6508621000a20f40468b2d011a00146508857107a28dc06982050c42429c0bb8121034233dc4b686188343016c31090a7040a048430f801d0342165c15a84ad0bb2185c1b6826b04e626fc04e89d8834306cc16d8cae824316640d98cea811b001406982050c42429c02d808d0a0e13a42438493180502360028ca110ae20f4069820502ee188402d812104fa0244360852310fa10a42a4858d0dae02741d0808d1e7d04866508857107a429c02d865d10fa02366608e5d195d0016069862102ee328430f805b003a1a1c0fe8231011a22fc00281a1024219ac5178729188e2bcc12881db1ec608b2046c17701a608c40fe82050c42429c650805b003a141c0d58b0b011a09cc6249440835705dc069823103fa06ac102c05b057a075459241ab8c42429c0bb850707ea10620d0c17701a608c40fe86870c42328430f805b003a17641448121803a06840d581af0c3202d4056863d04ce1d6451a845504a230045e388d9040a0482118c6870c42328430f805b003a23042ec8231034206ac30c863d04ce1d6451a8b05180108c6650868703fa08c402d801d0c3e188446085d905130a2432082958df6165a144c27304ce0f1c0e142319182188430f805b003a28bc30b82730e5a13bc13e41fd8d0e328402d8a8b012209440ac836908be) (q (ReplayFast.packedGroup 6 0x7ec0888149069a0ce402991e103b90db618b8110805f00bc088434d88ee016c24880c710c10526088847703f608bc0178490822332bc20c81111a7a014c8f0834d0672338458c81dd029204941c4838d19b209fc74f86e901623daa1a6ccaf06da106469e805300b60c3c6708b1916ea0e241a68cba8833014c8f08ce286db0db48f0805b19cd0db62408d3d00a6016c1b6838916850db602981fb00b60db41c683cb04fe2af43a180b11d3e379c7b5836e86db0db408844158dde1eb463b436d882a0db402d8cbc882b016c58d436d80b6160c62e812503c6016c3778c770f56227c8968ce4869b191c3af86b106da21e433f873906990db6358873f0e762234373434d90ee1c52088ca8d00a725d4029811104fe0e642d64111816616b2029d1e100a60444203838d04fe027c1a68a9306da2a0a1a6c34d17bd101e03d8a6086db016c548898d151d04460fd8477006202ac18b83d7018e436c2488beb246a01ec1c6895d0b9609dc1b0896705d501ee2988c5e80a7478402d805317be14c43ed916880a72a4c1eb9168809f059c924404d87a2460201bc6510c7e1c1200cc03700321f047ac4019803207fa01bc01925be04441b48f5880334b042df80370032485413f80f3222a29ac857804f009a286c21440378ce202940058f16803300dc13f840700a61d443a3874d0cca19c485385eb082a006403d800b1486320c672401980322c8c31b813d146a0db220ad21504fe101c02990a70bd619c433284ed014a36ec0058a4319061bb469b405384fe2dbc01b895d258216fc20a8053064a00944748a6b018e0bac07885a521c910564ae8c17185e3082203d2ab04fd100e2f48318809b014c0264227844e1ebc19e413f8c5e04fa200c22f014a26621ffc05d0abd0ff626284e72292133a095c12b14590fee5cb81c287ef272c67282ad19150fd603f8ae71d390fc603f8e9c87db30d461c8485186d0f5e1a58a828763020c54c43618d8e03ac4364051840e00dc02882bd014a4b042de8acb18ae3d9c07b80ef10361b1c13c836116a60d521d7c3d1058901260248cae858f01548d641c78bd2043e301831880d3193402c810f00d20b1c0e38039060331447b741c7840e043c02c802500d246b413281c704f10b1e8d685eb007a01549ed8920838f081c01c8025170e20b2034c0690c9a071c7a8406980b2043c326824d058e4bd41038069004a00e411786af000a180c1d7806d17ca188c2ed8f411c36193472680dd0762304c18043af8c9a093411786b280d34bd4087805903b2072c0e88603075e1fbc1eb80691ec622da034c091049a001402c864d0396081c8c580691ede126432e43d78cd2363a1d7d2f5058e093432683af1c9a3164326822f049a4bd472682c7075e03747a083b18c9a393422186af0c9a137c4d68f4702fe41fa1d7ce4d01020c0670d8f4101ba179c26b42c78c9a3c520aac5eb063101261d7824d00b219340ec81cb03a2180c024830110da433416382c318020554352826323164f42034c6cd12f501261eb83af049a0ec411780590c9a180c78a8edb021e386c1f68e4d1e563d440248f43259a01b4593850d06aa3d2433884cb166e4b2c01e877f1e82201c50440499ea23cac76d804900d21e143c6882f101628247a085eb18d230147a484c5225d0fb670d83eb81ba39321d8c64d07ae3b6c08783b087af0ebc0e3c6030bd2071a1d8cedb217e41c20c4c189213d0ebe02c91ad0c9a015431443a98b8e16fc18c41418282273a1cbc8b306310e061c08687000a0e5c2f590970026460c02a8af90e7a09e21c0c381072f17ac1cb83190b920ea43608bed093d0ea68c1827f0bd60c6434388b300b62ad484b8013230609e46519235092d0e5e2f583970bd6460c1d483190bfa17fc099827e875317ac18c8bed075217ac84b80130632171c214918306d227f426043a99682127a1cec5eb072f180418c43818bd64b04553436d8aa64be45eb433386b626e2066c0cd10cd0c9696085bd25d10c0e181811a8297052c5b943198c4e071e00286228377016c3129159109d051e01d8acc81a749bc23640759b1e094202ac00500aa1dc43ba86870e8a199c02d8075171a49bc06981bb04f2098c12d803d014a016c32881c7028e1f8c4de41c7814a016c144885106663064683836c837706ec00c89888377029400e92910a22025c0a340d380aa1a1c0028075171a49bc3ba87450cce016c00e931100764a444298511038e1c6454c82a708fa02dc0dd8fb880eb00140528b2500aa1d1430180d3081200140528b2500aa1d1430180d300ea1e82069c9e3151101d600280a5164a2c9c00280a5164a017474880551ede01d4139828d04c61dc43ba868700b6007461483d50a8a488404e8853064a240203ac00500aa1dd43438f6f012e27ca02ac0050cce034c02a8035119d0156069831900b601d40688055164901d686380d300ea001409d8a410702286401c81a5130212f21c0c00507022a243d08f6f146613c43c043818702067218cc05b231a09e413b81cd03b22ab2069c075000a0c64592860301a63b7c1c0d0b31511034e03a80d30cce46e40028a8914b2067476d8cae863300141d840d3800a0ec42f4800511e101d6002866701a601d418c801b15762c9203ac0050cce016c03a40d3800a0ec459280050cce457c52083010606) (ReplayFast.packedGroup 6 0x289425e40cb835e00e4065833e835f02b405980af009a06b44ae81af034a00e48fc8c4f03aa0cfc4a7822b0935032e962857e815f02cc571849f009b0b740d6895d015e01347bc40779c5225c2026c0cb00ee092c01c81ad034a06bc16e91f907961d1c440806b067247a44ae802f07520f440268c331152219c1458c2120d6077a145c1ad12ba06640d288ed16de1ee2057c0ad11d901de0d681a5035e0b740cc8039051621ac05780768517032c16e898104a9077e35489e681970a2c16e81ad12ba077c01c81a5035e47e448d80cb23ce41aa145c1ad12ba00e40d281af05ba47e40ef891b0516022c476832306921e7c0b691e917de3c7a1a4c1ad12ba0b740ef808b11da0d0460592451b59077e0d2819903be512c1a04323834a06640d680390646077c4ae8341015a23ca191c2dd09ee06b44ae8039011623b42724303953a3c7a16ec03905a34b144499441035a00e4664890a856f31ac19f401f803e31fa150c8af17f10a562208ca481432574050404f86fa013a129c6a50605082e03c849e806311dc0184201800a1f1208cc02f15c1037e08c80de802b00540524121827a0482011c0231189078e02d8bca82e3007c0b8419b886a18c20b5c5e90cad0596016858e82af090474c414d8072119a0a1c2d105ba3a6a09fceaf1e7a0b3c76d40df8a2a3b6403640a1814236ea06bc7710cc21a3c050c6bb209102662bb916a80c7143c00787dc806f00bc7ba4027961e01fc0134035893e3c7a013c9231d39008623b8317182e26ba00bc0330122105c03c80eb00e203cc07880151b26094c01288cd002e0f5432880130b4a05344d840178de6005c680909e802f005c2e385cf10b624dc04c4017804a109c5698c17124a0d2200ac0f104160d82009c27312cd0046017833e801f0a5401c827f04f2014c01e8013001e0ea4008822f0c520d141e089330cce3e3c0108f6e8023003c14a8039002a2134002801107a201fc5158d3b03360cfc63594408023003c14a803906460054125800507a228ac262860f00a600f487f80350072009c0088e491e320f3c1f38801100e20147938d811c2e3bc47948f13105e21cc438844f04024d1c34b80df002e13c479185b320e6229c3b286550dba04fa00bc3731e4225cc966400f852a00e413f827900a600f419190ff006a009c00b8015002600442f782b71e52050c7248f250dbe2a44498892d163a2e040f180bf1396028c0508f191c2e3c9c01b83e5236a018c0ab80d70e121c2c4058d810be617d4007816502d5050e1178899068a0d04681838d07860bf42b2875923c60a3415040379e32050c7924021806e008215bc295007200d469d8b8f03370a5401c827f061e014c01e801700260044627819b03620ada191c053007a00e413f8ccf00423dba174c12f06890a56174803505a6094401c801500260e941618a2b042e0a52174c03505a60964128860300a6100c0db8cae85a7014c0c88f14858f0b1c59242b784f2096c0108393073201ac1ba82b7194637242e786b90ab20ff46488c65152e33bc0f68755076d0a5e01c8015002628ac1d282e90c4a34849234037887e00dc4da41b79e2a27e47944069800a0962029c1b703860b4c0348053036e2a92034c069006a08ac0db834505a501a60db82d3006a00f401c827f04f201a414b82d7064648d41ae86290ade02fc20e435d85a600d45c74323836e0b4c14b8aa500a50a5e0db81c2852b173c17441b785a6014c01c801300220ce414a827f04f218a41e1838d036e328c0e0946d0d562bec63e8852836f0b4c01c803d052a09fc1e083c300a60c8c0db8015002612641ae80d1246a0bf414b81de8543088c37d8a70852b0b4c0298339036e00f401c8015002609fc13c838d052a1a145838933054216a47b142a1871a0a547c783c10eea0bfc1468759104a0a5e53885510a960d8a14ac7750d162b14a3641b7806a00e407e82d300a600f4009827f04f20db414b81b1036e0f0c499807f218e0a8427882fd05fe51e20dbc27904fe06dc14b836d074209c414a87210e4e0d72169c03904f209fc02982d315110a5e31f829680a710a42198ca1077a014c19f443380720ef4219827f067e0e341cd8d3b12fa1da431581dc85431bfc91a849d054110ce191833e877b10a401a803d0072004412882590c0608b41de90cb149a0c021dec429006a0964002849f006a10a412c8005135e00e401a842904b209443018011045a09e4131825b000a0f4420180691e8e293463383bd14ee3e12214c011068200d44268ac3263d01a601a80391a7610cc2148068886700e469d84370866005c0098011189e00f401c827f269202341b68d21093910de01a803d007236fc0464433806a2724214cdbf038501a64e4803904fe004c01e8039036202341b18d19085200e401e808d04f2069c0cd8068885300d49c54069851a077c5268068883b126414a4419849602fc201833f125e010494e42cd9e4e392478e8f19059a226a0e7c1cf1edd08a620c8e09164a180c002805b188e0154114441998b23dba1b7c111093d0db62238f6e84d700141a240f990361fbc36380f88293387477b82331e2d0446017869c80a71dd4002868a805f044423b81fb0062044423b81fb02920d34055802f21b62fac1b69235083225741e5827706c2014c3a1826b144e0dba20cc38d00a7))))) (q (q (q (ReplayFast.packedGroup 6 0x81c68d890903321b0a0a9c0f304f201e443f802f067e05c40db86c31c9e0294038807301e603dc104817f02e639f45ea8c4f02a6026c1d8417f81de03dc484820900f221fc017833f036e148c052807100e603cc13f81e905ae02140128a271e7624920b8c1b70d8613bc49780a500e201cc07980ef01ee50f40e58beb06d205c468d8f750b2e1d143a1817b02fe156a0b8c27902e2026c47f82650a2e0d548a94171a87a00940b8822d05ae23ec544421b83d226a44798bd4839706dc36184ef00f221fc0178c8e82ff2a240bf895a836f02948f080ef01ee01ac484807100e603cc3d086bb0d7a06dc5f58041067e213c63e87c10e3e1ca4a1e8279072a3724744909717b906de3d086bd0d7602948f080ef00e603cc84b821b04fe09e43948395051e37247e1419986d2029403880730332108492f8024833303cc1ea827880330e8400c418b963625e41568b0082db098c38141598642016c14d4147828e09fa094c9d1218206da093d413024e04a457640d7833217a418c8ab50c0224bc06b8a890a4205b463e81cb221e0cfa06bc3a9033225742f483190bfa24bc0b5818b06d208d406b8f6f04fe051c0ac40d786d217a418c86cb125e06644ae80d6846b31ec02d802f0c524fb420c41998bd2066418c41fd801e1a420c5c5e9063201ac4974159a0d6422c1bd4077846e2182024c60306320086024824b15be0082024c0210bd616fc03b8159000a062c10b81fd04e63dbc8c5908b122a197402481a1234107f62f580770601062e01080770736070c78a41598c5201dc010839b1e2a01540e140b780b6311c163407780420e6c07040498e4e1c840ac849923162b62010c0210b7e01241258b3b04fe09dc4338217149a0124125802116760a642b38f3e8093012401085c100ee08d4657407784fe1cc413b8299215616fc0108867051a36ec103818b00ee07f424f407784fe17ac07a86cd17ce1e82024c2770b7e008413f88671b7620f403b88d1016e1cc43ab85eb053201240c5834523c21e648e086b507b2228c47a8f6e83171ed40ac91fd031501262df802104fe09dc43380b70eae17ac59d8f6f009219f413a831f0cb901261848097009102de3988dbb004217ac2e09327107a09dc59d90d11dde3dbc04b8f150cba13541ea858b13210086296839504fe180c12190790e6216fc6dd83911c0e18a40e1826d016e0082136c207093e03d407680b110b615240be805d1b09090e37c83950e5902de1258d8f25ee42cc02e8b2718ce081c13f82770752219c12187910d9a0a5c16d80b683cf01fc5028e9c809f059c19381e70706051415982f307761cd439b87eb009d093e78c847b1205093690f897c8033027400c402180423c7a105c4890c39080654d805b13a507561ca914083730fbc71c40938126026c23a417793ae24fc77781b7181503fe52b80ff1fa502de451830280eb11ac03a408f84da37a203bc2a500ee029403c8033049e24ac03c90ae80ef0a9401982c104164b7c03c808f0bd23c7c052824d049e07540bb81b900ee02da0dcc4931e3e06e49118a9c82ef07542498f1f153a48d415b408f854a01e4047817704ed06e613b8f1f0c32080415c839316662a72047c2a504160b0403c92df011e09cc4f483a903aa0c649ec8601146a06e410042a584160b040528f1f049e09347b7807925be255c15f8d1913e62fbc50182a4857f0afc4ab42c180f226ba136ca1304d90ade51a865104030dec7b74149800a01340a4820115822392100c04d029226c491a926f07fe1ebc15b4149800a0d140028c7300b61dd41e090a502920e344dc913305910526002834506821dd48528fda815f00145008200809b00141a080af000a0d041d488d104ee0bec0fe826b009a09c434386851ac20d92057c1fd000a31cc8c080af07b200141358c0b03e636b2026c8d104fe052402682c0829307f40028c73230209fc135805b05ba2804475832305a212c41a28775214a1d2411d814905be4d549fc42d186460b44196432380b63c7c4ce829c85bb0014472426b86461a1c16e8667000a09dc131826b19522ad499389a7015f09fc468800500b602bc8e043238f5e09aa16ec1fd0cce2e54002854e83fb001463981fd05ba0da20fec05b003a07f433042dd80d609fc02d88d1028e470413b83a90ee20b742f48e070eba25b443389fd246a0ffc4d342dd87520e5c55a86f9246a219a168c54f21490a2e02d84a711f2049419041db9c1e1baa0e7c9771419050e0ed81cf05161d5c0ed81cf1ede2a2436886d9195e0b4427d8c331e9e3d04220844f0286065472642d1995e04fc1ca82c4851716445b58f6f035e1ca427e8caf07923a74a2281251ca22a320e7c1db22ae1af40e7805b1ede125422d8915214e39d47a7843d1e89073e0ed91570d7a3dbc0e790a70891077e7df8fb31f76112c2fb41db95121b643a2942e835f016c9ae40e5871203920a1d3531e8d04fe76d8143027d04e60b38138817b0a0405e8941026506965be857915ad03963b080e524c5066649785ff0bfa04ca065c22f03b5029e05f80a7068902b69f08039834a06640568917035a25740658039189e0b42065c0cb015e02b412581a50492230c4cf833e819701340d691e9035a0dba056c04d035a02b41ee836e815b02b405980af009a06b44ae81a50072032c47788ed0456) (ReplayFast.packedGroup 6 0x49e07c87a10d7a049a029c057012e016c14581eb1d3a13dc4168053203e0a7a093c05b00964f6c07c87a10d76049c1b4414b95062c3c0928f96824f0d9c4a5410f8226147a025c10f00164fd407c805b024e012c68281131511049e00582588227002c0a8410f81f21d14005874b1612100c12c40f981f2015c07040f98f4225a402b944501f2043c1ba87310aba11dc02b856b0ede16bc42c87fd195e4fdc5b5410f81f2004423b8b350aba142c5d6800f026d03e607c8cba81f7053c0a540f981f201ac23440f981f2015c035856b0022016c07d8e9d105a286483f87810aba162c212845b180e337c6438b1919b20fec3c98383032503ee02b800b132903e603580570016265407940f78ce23682079c07f1d3a02b60938404805b00b41f340758022002c16980ac80af00bc34e838d1a36478403a8057001611dc12c833701e6296442940f3970214c45ad407580ae00bc38d405780b618a43d0800b01de015c2f48f750e8e1d0c6e2869d03f600440798d2f032a142c0ca800b01de00440d98cf7034601d40f140f3801603bc02b85e90d3a07ec0088d2f032a141a077c0d7017d015e005805b005e015a06fc671237502b6058803e814f207c2bd88f881271adc31a84a8811b2a4c4fb8a6f0e822a32041c0ab018206fc0f44073a04e3eec33c9028802301cc017800b132a004434d85cc80230044039c00b0702096438d884c80b30d5428c90a90a361b540e888b6803f007c7b0807100b20fcc53384c509f613d47ac92f500e6020c7d18fa11f3e3e6c36f85e30d2a177c44188850efa21c478f86790b6d020e1f98a6709f6131427a8f5900e64bd43988f1f0d1a020c82b90590cf2339a041c0731f0217e46ce86df1efa4d3c34a8a310c2901ce4fd81bc80b301cc53384f500b101ce0398beb07e602fc056827e80e70fcc6558083181501764ae86cd04fd007e7b0807100e6007c02e83f3010700f40b1405d98ae2a2464790a907820e34494839912f901665198852807b17ac087401f98ae00f400f808300b21e8427f85a700ba029c1ce868d1e3e3dfc04683c112522d22046cb8f17b1017601e808318ae1e842d38207035a069c92580fb0c1a01745c08f1f040a388c72b80dd14b6144202cc08300b22e046268c0480b32e0402c860d00ba13d427d84ff010600f46448355081a102c5488465011a33a48ab8023166d02360dc815f0ec5016627a803d003f2e041038f631512007c28c851b0e8a1d2c3a88059166e2b62041d2df1f024b7c78f8f830cf20ad2039c0711ec24bd40398f9f07e63e8c36f8c571f36132c62b8f9b0d2a3e8497a8f9f0b4e3e7478f90730cf2186a039c08318ae3df434a84cb1f0601cc36f83f31b3a17e497a8f1f269e18542d388691efe21cc839408387e63e12039d2f51f0101c67b0807108024b7c04183ab00e6315c20080d70bd608bc10386031542089c17b894509721a3a041c0711ec2020c200803d156208bc039840101ae00f4301864d01be1e7c62b8a33011a13ec123809281bf044c17b8f6b120e0cec15040938a4e293a041c0831ec1023697787308107100496f83aa80e73c7c11f92df047901c60388f6114a226641d58073045e1ebc5504073845e26646838a7f07563a9c71180d71f0a056c19e82e705ee01ca038cf61045e3a9c0388f8125be341c1d58e2314fe035c89a8f8505ce0bdc0ad8073a08a3cd2038c60f166226645f5823e80db084c3e7405180f206ac06b82508033287c3eb86ed15e1002e07982790016020c052807301e603bc07b8079003200bc1e280371a360e343a287470d223dbc02885ef0a9a33cc7964051814a03bc07b80730d220da40418477212e0af42de85c102a626e4859830725d2024a00cc01901360234657401981e601b413f80a500e6425c2de800b041201c407780f700f2014406f83a100320b5c4d4872e81bf425c2df85bd11f65124974835e811b03dc0778209014a01cc03880251e7621b407c8083191e04fa028c0df00a101b610480a500e203cc07780f700da03e44848265011901b61048083014a01c403980ef01ee01b40b880251e7605fa0b8c8ff0f42141c28a8a8880db01440418209014a01c403980ef01ee01b406fc265038501b60128f3b17ce29ca028c2090106029403880f301de03dc7b78051136a026c1ea80f914721e82028c083014a01cc07980ef01ee01e484b85c104fe01444eb817707262422028c0f304fe3dbc5f5801907262cbc7248f27087a3c7200cc00b0412029403980f3067e086c00c400b81de03dc03580a512120824041807100e6002c13280251e7605fc052800b23c20da491a8d21179e2934028400b82e603bc07b806b014a03cc4848209010601cc02d8dc903323cec86886c711fe01b40b880df1b0a002c4da88b9142d05c6262850b06d2162c22981711b0a002c166406da12e0b2c2de91ab00da36120ccc1731b9203bc07b806b014a03cc484808300e605fc84b92150b7e141413f8a2712a60da439087270a2e24648a9417f8a0e1e820b9c209014a01c403980ef01ee26a40ea8269182905c603685151275054e12d8a4d1b8a0f141c68c0f027e0be2041c1730f66054c5f58171036e148c4978e4f014a01cc07980ef01ee0a3c526936d0282020c513809b10b505ce0b88e4f01e60d8c07780f702a62fac0db8e4f02e2)) (q (ReplayFast.packedGroup 6 0x2ac0138013040e092401280299e76005a009c3df14a2006401380ab002a002478f807901aa34640098f811dfe0a0c7878f8300da0aba013c00911e9006600483df068500460048e22801703f4004ca890016015c00c8751004e1d140148b95132a01049fa800900221b6408986d10a361e8465782510a0e14040c692f7029a06c416b404195ca00a600c8057001604bc01380570082002c00c802905d21c6c36184c50012004406a809710a628cc10a4041801200643a8874b0e8a004400581f7016651946df9345266650f413f82790182030c57b83931b922bec02981b1007e28f476a88da8053015c00885ef00321d443a58745004e002c02d8345012e279402591bb16ae00a4020841117a6214a020c075199a015c0ca812905163a72004c02700ae002c23b805b008203b407a80b303fa017402f82590e36025c5bf8b8118620e1c5c98e9d130e00245ab864700e61ac4277902c80bf016c314802700321a8c8c0805d008203b407a8f3b016607f43a887450022002c9fa82511ae6094c10e813f0a8614ba02ec0190d46009c02b800b132a0d148c0812e8083009c02b800b008236fc16b404b80ae009c04e83a10016265404b8f3e8083015c00580410096265402e8097151226dc0e1845680bb01040058057132a012ca1e933300321a8c3a587450022095c58485ef0bb22c140138477219a22dc5a781f712f9012e02b80190c1e11dc02d804b149a251c19a93390db209fc1ba820f0e31012e020800b00ae2654572822f003200440058c510d66144c54c404180321a8c01391810016015c00c82e90082096404b4041804e1b0c2778011051d006600580410db60064013805700b6012c0c185970a8e1ddc3ac404b80ae012c0e18041004e015c16b404b808200444da8f6e80330104029804b0082002c00c94651b7e0304a24401980320174020802700ae004402d85ef04fe09e40d083a112a20f5202ec0190096010401380570016016c2f4827f04f20b5c04183a119460f5402e82550eee017c867405d808209e41ea8057004e09fc1d092a3068a009c02b82d700ea025c9638e9d05163c5200cc05d0032172401386c0803301fc1ea809b00ba1724025800b004e015c02d8019112a02fc138941512a1006603f83d5013601740058057132a17240058041004e015c02d80190cda0c7c031884f12922dfc78a8159110e029c64a406380ae009c16b831f044a143c09f81591e290066025800b00824d14013805700b60c141858063044609c41ac801902b223e4145818705b23a7a03fc04104f101760258041287a002c999802700ae176402e869f0aae0f54649827a80bb012c020943d0bb2002c999802700ae004402e90e307aa09ec1d08e8b279e018c284405d80160104013805700fe09fc04282d7132a017202fc45d0ce50176020800b268a004409f83090aea015c008805b152a2fdc5228be1063604c2029c01106c5012e020802700ae002c36d84108083012c2e780f501da009c059805700820e8413985bf0312174c38083ad0d9a017402980270a46012a02ec057004e0e84005859713be0604388811b11ee517a025c04104e6015c01380b3074203b407a81fd0022002c02585970b32277c0c08e2116ee03ec1d1811a809701041398057004e02cc1d080ed01ea0044005805b00ba4394025808d06b6017c1038f6f061a023c0f580ef133d023602b833e80bf009c059805700820e84139805d01da03d40fe80ab01620044479835b16ee15a40be8221043a07cc5ee81c30179017600581811c421c0c5bb80fb0cd9012e07680b301ea07f400890e500963dbc268891502ba142c2ba8a8680a702cc07680f503fa0044658404b804e02cc07680f503fa0044361940f17ba1714011810f00be1b32020c0410166009c02b864280833dbc01380b301da03d40fe8e9f00ae11dc020830f08d2285459a82ee808303b405980f503fa015c07080b3004e015c005847703b60232004c0090159009e02b801101f2009c19f834500a6010407380f3026604d417e821d04fe01740a68b7700960474281920e81cf015c0138b05067d01060938057004e0cfc079820701f2010407386bd12963f6a073c057004e0d1419f875101e6087c02980f900b6483c30280e6824f015c013833f01f21aec34f857e81e7009c02b834501f2035c005825480a7009c02b8345067e03e4020800b00a502f600880ff011e32d2056c0ad166a2b9a029c8911b42085c07d88de809702ac05880f9004e0104005813312ba03ec4f58b77043a05f461340279512014c02d80570096009c0f580f905aa025c09386bd11c21d440a183691b0a107c1fd40278096015c04b82d501f2009c35e80bd02a2002c02d89e5186102f616a804b00ae025c01380f908ee157427e8e9d08d22294a22402780ae11dc07983f5004e22942ae815080a7012c02b809705aa03e423b8053112202f42ae8135128203cc1fa8127114902f602988910096015c04b82d501f2052c0a88027017a25047d891bb107d052e02988910096015c04b82d501f2002c02d81270d7a02f44a081bb23764c7c5bf8a292009049e02b805b00fe079c1fa89911d3a0aa40e740538096015c04b82d501f2049c099813502960a2c02983f08297012c02b809702a20b540a7814b1d3905460088a46829f143c13b88ad04fd) (ReplayFast.packedGroup 6 0x80407b824b02f20fb400c87ff028a0bd462e4029801a00248d8811100b648d415c886102f210ba009c011003604440e1800d00b6004c91a835710c1004e008801b0222070c7b780b1004e0994133895d0042003400491b100b600941eb8821040211c44d8814104322b4c47483ed16b20c6c00982591202071c024809c804f004400d81110065006e00880090036070c018802717d603f41398028806700a40e14031a46a0092014d18b0049009e008801b03860024012918b04e6166c008800d01c240ac0d74025862e0032010c00d01be0c5a00dc011006e1d1c01781fb0012016c006834d073200c4055831710be0bac063810100521b1a008c0210022009400d807d07ba009c1e38c67071a0a74019803d046e2a241a99134807b080459040338d1a1c6c23b8b20804f0044013834f0035009e008804d004e008400d8011004a0e341e0803303b22c1c4a94033804e0044012827300360f041cd838d00420a7406b807d07ba07f401e834118e60ea419989530f96193456d8241024a1e1c06e8964804f00840088025003601f41ee867504ee0f0414e802703fa00cc346885701ae198c1a08c7302aa0ccc9d2946900de1f2c586863302c900f6008802500420a7400d83dd17064d9c75786b1170100ce008802500360f7413b83c1004e07f4010829d04f201f43ba8033007a035c34281d70f9608cc62391ad178608ea01ec77514be2bec62381c080670044012802100360a741cd838d06ea0f744c18b8316ce2e049b38acf03ca10540d28f6e804f006c008827900421dd41ee80270d16199401940278036004413b83c104f200843ba83dd01ae009c8528033988e307a013c1d900220094010801b04ee0a741c6827900fa1dd41ee867523061a141da90bf119201bc58694690c660e3c32584351272507c22f823880430044012801b00fa1dd41ee801d2412008456290c704d60e6c1e08b1704d60d04139802701a2308a013c667247204ec41281fd22be00f417f85fb007e05ec88b40218022009400d807d0eea0f741e39323039a46341398ac5218e0e040c893f907d608a200dc01b187e0044012884d054e511200dc011004a271c5be82a7190d004600d802107ee510c0084021804221349ae82ab27f1006e1d989c905464fe400d82170066098c013829105260dd40e991d480670ecc9fc82a31392006c10b82ad07ee0044294853719a9006e9fc82ad03e20ecc5bd83f70652272411782a3050230e4020804b06ee0acc0b0943b19ce1fe43fa806b00661f843f3818b255e50641a8801b0f7a096c2048ff480834fe415683b316f60a8c0138041070a339a020d0b7072a1be40e481d306d64764207872c80370ac4156831d187250dc1d983f7054600745bd90cd07064fdc01387f900960b1416187e102ce50642e485cf0b82006c08b804119aa102c6cd40278766013c013818a809f0ab4151921f198e0e4c0ba931301921c042158cdb1ede12641058412804f0ab4604943707660fdc19493f70ff21f640c282ad054614b467382d70d62027c1ed8cdb02da0ac401382e2806701ac0108025038614b4187818b00660042020d2352316083412d929505e100ce020804b006605145c58c2a8097314c1568c5c8083268c4d9804f1355009e0928010804b00840e180050d1a00946908368804b00840e18667000a007458892a514be1a3423b81c31cbe2a240138041004a0772020ca911d1a28fa013d1b904c6074c0ec8409020500965268a891cbe21742038025166a14c42ae85630f42234c66e402597e630ac0b08c8a804300840028aea80430084028804b00a6009401089c7186e338462d8041004d014e01092251175014690488ba809700846034025951a0086012849d20d625d401092252412012c5478a9114aa298474682b3152601ac1cd89f706fa290c1d78ff8809700849128c3b004a41ac4ba8021241201ec0f78145062a14c467289cb00662c740358e5f0dde0dfc04c8f6e806704941be80d8804b0094010921f1a42010460380331519010603581dc8067271c61b8c5b19c2009e1d38b18804b00848c5825b246a083490f8d2101a225d40198a550ed22984159802515224abc01387df13ee1fa41be8350806700cc29889ca80670084690921f24fa19c4068848b004a009c126839b0ee62fc446d849f27c22d52013c1f9073234ec5fc8039093e2d52012cc671a3625f2010c8bb273a14c457a401194de2a3c1568964801b0024006806101fa002478f8f6f01560034030805b002209cc0108999269e2dfc009825911ea00bc1b881c2804300240068061002209cc78f8f6f0156460c47a83710386002486d83a9194d00460048f1f1ede02ac05980b112ba3d64088801123063d840e182771f0623d4131826707f219443448d011c8a034c066809d02d600845fd4011822200247ac8f1f0166003403089990012485c0e181790021007e0288254803300245214013a556460c4c54011838628a485b8386801b3dbc008800d00123d8496f8f811f063c7c33c81ae801b002c00480111c4600247b090a70b8a176c2de91cb098a460c95580ab00e2007c07880a501d600543638f1f274a041479d8f81269e3e0c7538f8513c23df436f800d0126343c7b685390bf20c94997865300b23bfa008c3df00223dbc00c803301e20294075813d0166))) (q (q (ReplayFast.packedGroup 6 0x4b40118f1d0e9e0bb45314023886a365c88e83470c9e18448b483e2800700a474c80a51c2e09cc006801f00062bec01180331e32106c6378f1280473c9457d808b01960b9c17b90a11e25000e79386af014a00a474c82731e0e005c00f8031004e02040488f1d0006460c016400387a6385c77880471d3200ac3198203013e009478c8023086a000a013c0a51c2e007c00b82731e0e00a474c80311de2011c357802b1e4e18cc101809f00663c6401183cf005a00d478e84350112000e6cb887b161e200440680270ef2258c091806703ca021c3dd8483000500d658392ea805b3c641e786af1c2e008c7788f270bc618cc1018f210d2a00b43e487b704221f4478e82b90a0e2eca016cf191c2e202401640318c1e3c9c319855d061e08348d6855f157609141408f1305ce1f0c15d87f30faa1f4c41b87c70fa2097c12e8f1d0de2020435a810b0a823c82011c157115613ac7944017814a00a41398011002e00c40118f271e463c7421c8f6e806303fc0868f231e4e385c7838f191d32112c319815b161e32d484d838b0a1615ec06b81b507c5005e00880a50052005c0d28e1700623a6200bc0111e450026004801680670024170402f8012105a014c00927c1008e0048bd6803f0024623401580124452006c0090769002e33287a48013016c9ae800d062e002400a80fd018e00540048e55001600bc006805b1042007c65d876b013e003454185ab006a2c3a00fc00b005e00343fb830f00220d2c52e87f50f9a1fec3d5876d090a00a40118bb90cb6016c0068c25069607b404f801e8047016c0068029184a027c00880df2316316c3d1827306f211147e4401f803e316c1bc81670065007e02d800d184a0d2c04f801f072a008a00fc0150022002c017827704b60a1c106801f068900ce234818e8017002c00680150012016c34e81fb21de436c1cd839921ce485c1e68083018e030c0588745127a2a8c4c781250066025474e832f24d100ce006801500b630045b0807680530054581400b801a016c9ae800b013e02cc1eb8c2510421db40148033197616ac01ac19717fd00ce02d935d0eda00340598c2507ae027c2428c0708d217540cb8e9d02d2059c2ae90c519b2316c08a92a28053003402d882107ae4d741938b911089008e50a8197180d008600a83e8803b004478a4019800a4d72007c00f07ba0062007c0050022003400e8b7d138e338403e8a8d00ca14a466986d908d238343d0800f004604da00ec5ad003200740108013147e004433287a5150603945498c6707360132010c01d000a003403e80110a622e046058065024a38340078137022a173200ec00d27f10066a2280190766006e00283448033001400c8011001a01f45be89c7151a0cc48ba401980220084452855d00360014006801d003201ac01486672356170c45a816f03e65102014c7710eb21bdc01f40198042006c36c88e71532277400c40218766001404b401b9cbe0ecc0028011012e0c447b7401980d62c52002c02907660384002805b002200cc00c868d08ee006c321803d05ae1fec04f80212336271c8758b18804328547b7401b8066006472f80050d1a11dc01483b301c2004400d8ce1062232fa00dc03300361d0c3ad80050d1a11dc01483b301c2016c008802103e20efc3fc87e1006a02e40e2813b0f7e08349478c37062230d201ac0290066006c3ad83b301c200440f883bf0ff61e54002868d08ee03a4030938c806700cc01a4021938e265c35885250042381455789c2806b010402d80290766038401b8375007a1fec42a800500220e4c1cf8a5f006a07d402580490a2200844e6930125362712025c1f5177a2e645da8bbf174a14ac94d816117662edc9108ba080931fd43e687fb0f2a01248ef403580520ecc3b3805b01c200dc1ba803d0fea1f343fd8795002200d44e38bb90093027c05d884704f2018412d82850455010601b827d08ee0dd401483b301c2001402d80110ece2ca43b88f6f142a466c01a89c701462c6201fc5611edd00de01b80111e2d00de13f827d04ee00149528a5f11a200a41d98037007e190c05a8a6d008209bc034404191de222a01fc00514be09fc13e80290766016c008806b22a23a047798147014227fc5688b510256036a01bc0290766219c2b3803710b900f600883b9076e07c44e540379de6038c8a840358022033a014d44500b600a2019c00508ee1a3200bc9af0069002e0058015802a0034008807900b600da00ac00d002201e401e80b3014a03c407592ab045e0054124803303fa043200ac03d014a02ac00a92ab027a03ac07880b3001a004403c8d931e2a3c6478986cd14ca3cec74c8017059e3c742168bfe807b00340ff8009018e2ebc07080091c9e00f44f98f6e807b0294124827904fe00bc647833f05ca2a2201bcf251e523c9c36f888e80673c947788f271e3219dc14a403182b62a0a014c005069d004e18b83690025009e02281070ef1009627692dc8043272c4e3852b1381006e00291768033001464d40139e3e00460088013045e00640e1802f02321c6a00cc0110012004c11780a527da02a405880ab001a0c5c91a918b08e249bc4d8867d04ce43946d286d909761472009c01b04fe0044013825b003604440e18021001a031400491b100b63dbc009830f16d600a41068beb0202078401283d71042) (ReplayFast.packedGroup 4 0x1b02015c43521ca3c7200bc0030042009c12a8011001a007c7938001002d0096013801100520092013c0110006035c1258029004208bc74c8f191e52385c7788b1f121d00967928d2d049d008e7928e171e2645b47944001850209cc8c5800304aa00940088d39005204341178375013e3c647838e991e4a3c4c70b87bb1e3a108c84585bf0b9e000401187070d82106c79440018c663a646c0844b1e46150423f8000804b00a4008810d04e600347938d8d0b9e422c78c8f070f763c7200bcd8b16f1000600083e0800f000c139801100520434383801704aa0bfc00380231e323c9c220844b1e3e27fc5ce8f22804704347938f191442426a003c707021a001a00bc02f000f3c9c7838f191e3a18cc40a40038022000c0528029003e385c74c800701ae3ca48c18f19002e3bc42af841b1e25005e78c8e17008e035c794853b121d001e0528e1700523a6401582731e0e000c00b809f1e4a001c01d90c31e52056c118916d22723bc478990fb1e35001e70b8f1909c23c647938f250bba18cc6c0855d06ea225c000c80b0f1a200484e815b0dc22e140008007008601140f2813904c1000e00b80a5005209cc006801f1e4e385c7838e990056000c79480d725c634e457d8f251e3231bc0ad8a2309c23c4c400880502124274417887122aa)) (q (ReplayFast.packedGroup 3 0x4a940068b250f42131400286750022003c0ce8e911f663efc544819b0a1a14644f18fb703be171c975400d8022460c4019183007600145c08c97127d002600880088003004400080090d1a001e23b80038cea003c00c83408003000401c800301ae06cc6584003a30600040cf81b3007206a438b92ab0a0a000c003865f0001001e0358255000a3c9c08f847b1819000e0908014800300340148003002200840009183214e09542e08d8d23064aac0118e988003004479380270022005c012800304e6000419c80070742148c78c870300560caa000c0270042000c00b80250002095400f822d282e16f42e4860b0266) (q (ReplayFast.packedGroup 2 0x34189400b802210c2003c00f000e004c0028055002a02bc0059134802b00340038b24801f003400380051c61002e23b800e800f004c003800b0035001e00381488027194413c80018002003600280a4800300340008013009a0032009c0150016004a00ac01b001b0014006801d051202da006c68d08ee) (ReplayFast.packedGroup 1 0x24000868d08ee000c00240019ede001c000800d0702002a006c0011ede001c2a64005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30123 : (runProg 6 (evenMask 217) (s30123,get4 s30123 0) p30123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7636,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2623 113),(R Z6695 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨Z1129,(R Z5011 u76 76),Z1129,Z1129⟩,⟨Z2039,(R (R Z5709 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2883,Z6993,Z2883,Z2883⟩⟩,⟨⟨(R Z404 u88 88),(R Z4434 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1381,(R (R Z5138 u36 36) u100 100),Z1381,Z1381⟩,⟨(R Z2183 u108 108),(R (R (R Z5812 u102 102) u112 112) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4770 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1510,Z1510⟩,⟨Z2367,(R (R (R Z6177 u18 18) u82 82) u88 88),Z2367,Z2367⟩,⟨Z3327,(R (R Z7275 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7671 u118 118),(R u65 Z29 65)⟩,⟨Z960,(R Z4953 u76 76),Z960,Z960⟩,⟨Z1912,(R (R Z5577 u90 90) u112 112),Z1912,Z1912⟩,⟨Z2686,(R (R Z6756 u18 18) u82 82),Z2686,Z2686⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1190,(R (R Z5028 u76 76) u102 102),Z1190,Z1190⟩,⟨Z2083,(R Z5739 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,(R (R (R Z4554 u36 36) u100 100) u102 102),Z455,Z455⟩,⟨Z1403,(R Z5158 u102 102),Z1403,Z1403⟩,⟨Z2241,(R Z5853 u112 112),Z2241,Z2241⟩,⟨Z3213,(R (R (R Z7209 u18 18) u82 82) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z706,Z4827,Z706,Z706⟩,⟨(R Z1549 u90 90),(R (R Z5433 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6218 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R Z7381 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7752 u118 118),Z88⟩,⟨Z989,(R (R (R Z4970 u76 76) u90 90) u102 102),Z989,Z989⟩,⟨Z1936,(R Z5628 u112 112),Z1936,Z1936⟩,⟨(R Z2750 u118 118),(R Z6887 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4022,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,(R (R Z5053 u76 76) u112 112),Z1277,Z1277⟩,⟨Z2134,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2134,Z2134⟩,⟨(R (R Z3013 u90 90) u124 124),Z7095,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4630,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5186,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2326,(R (R Z5962 u18 18) u82 82),Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4861 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1644,(R Z5473 u102 102),Z1644,Z1644⟩,⟨(R u113 Z2527 113),Z6411,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3510,(R Z7511 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨(R Z1048 u22 22),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2009,(R (R Z5671 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u127 Z2834 127),(R Z6947 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z369,(R (R Z4106 u76 76) u112 112),Z369,Z369⟩,⟨(R Z1310 u18 18),(R Z5100 u124 124),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2151 44),(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3086,Z7155,Z3086,Z3086⟩⟩,⟨⟨Z586,(R Z4739 u76 76),Z586,Z586⟩,⟨Z1482,(R Z5243 u112 112),Z1482,Z1482⟩,⟨Z2350,(R Z6095 u118 118),Z2350,Z2350⟩,⟨(R u63 Z3267 63),(R (R Z7250 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,(R Z4896 u124 124),Z758,Z758⟩,⟨(R Z1733 u36 36),(R Z5514 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2544 49),Z6579,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,(R Z7548 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7642,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6719,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1153,Z1153⟩,⟨Z2046,(R (R Z5714 u36 36) u100 100),Z2046,Z2046⟩,⟨(R Z2906 u118 118),Z7009,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,Z5145,Z1390,Z1390⟩,⟨Z2187,(R Z5819 u112 112),Z2187,Z2187⟩,⟨Z3182,(R (R Z7189 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z689,(R Z4780 u112 112),Z689,Z689⟩,⟨Z1519,(R (R Z5283 u102 102) u124 124),Z1519,Z1519⟩,⟨Z2371,(R (R Z6183 u18 18) u82 82),Z2371,Z2371⟩,⟨Z3355,(R (R Z7287 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R Z7683 u118 118),(R u1 Z36 1)⟩,⟨Z966,(R (R Z4957 u76 76) u102 102),Z966,Z966⟩,⟨(R Z1922 u102 102),(R Z5594 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6763 u18 18) u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨Z1200,(R Z5035 u76 76),Z1200,Z1200⟩,⟨Z2108,(R Z5747 u112 112),Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z475,(R (R (R Z4576 u36 36) u100 100) u112 112),Z475,Z475⟩,⟨Z1407,(R Z5164 u102 102),Z1407,Z1407⟩,⟨(R u44 Z2252 44),(R Z5860 u124 124),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3222,(R (R (R Z7214 u18 18) u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z711,(R Z4836 u124 124),Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5454 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,Z7470,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,Z7765,(R u1 Z92 1)⟩,⟨Z1004,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1004,Z1004⟩,⟨Z1940,(R Z5647 u112 112),Z1940,Z1940⟩,⟨(R Z2775 u22 22),(R (R (R Z6903 u18 18) u82 82) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z4038,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),Z5058,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3018,Z7108,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R Z4658 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R Z5192 u124 124),Z1452,Z1452⟩,⟨Z2330,Z5991,Z2330,Z2330⟩,⟨(R u127 Z3252 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4865 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1655,(R Z5486 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2531 113),Z6446,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7520 u88 88) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3797,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1057 86),(R (R Z4998 u76 76) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2019,(R Z5683 u112 112),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R Z6952 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z378,Z4194,Z378,Z378⟩,⟨Z1355,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1355,Z1355⟩,⟨Z2155,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2155,Z2155⟩,⟨(R u63 Z3125 63),(R Z7168 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4743 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R Z5254 u112 112),Z1493,Z1493⟩,⟨Z2355,Z6119,Z2355,Z2355⟩,⟨(R u63 Z3271 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4901 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1737,(R Z5520 u90 90),Z1737,Z1737⟩,⟨(R u113 Z2569 113),Z6607,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3591,(R Z7561 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7648,(R u65 Z19 65)⟩,⟨Z924,(R Z4926 u76 76),Z924,Z924⟩,⟨Z1871,(R (R (R Z5555 u90 90) u102 102) u112 112),Z1871,Z1871⟩,⟨Z2665,Z6741,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2053 u36 36),(R Z5718 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7020 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R (R Z5149 u36 36) u100 100),Z1395,Z1395⟩,⟨(R u44 Z2197 44),(R (R Z5833 u112 112) u124 124),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3196,(R (R Z7201 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z693,(R Z4811 u124 124),Z693,Z693⟩,⟨Z1530,(R Z5309 u112 112),Z1530,Z1530⟩,⟨Z2393,(R (R Z6195 u18 18) u82 82),Z2393,Z2393⟩,⟨Z3380,(R (R Z7291 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,Z7705,(R u1 Z44 1)⟩,⟨Z975,(R (R Z4962 u76 76) u112 112),Z975,Z975⟩,⟨Z1928,Z5605,Z1928,Z1928⟩,⟨(R u49 Z2706 49),Z6819,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3994 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1235,(R (R Z5043 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2113,(R Z5752 u124 124),Z2113,Z2113⟩,⟨Z2978,(R Z7083 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z484,(R (R (R Z4583 u36 36) u100 100) u124 124),Z484,Z484⟩,⟨Z1411,(R Z5174 u112 112),Z1411,Z1411⟩,⟨(R u44 Z2261 44),(R (R Z5869 u112 112) u124 124),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3228 u118 118),(R (R Z7218 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z716,(R Z4847 u124 124),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z6246,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,(R Z7501 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,Z7827,(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4979 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1944,(R Z5652 u124 124),Z1944,Z1944⟩,⟨(R Z2779 u22 22),(R (R Z6907 u18 18) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4062 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1292,Z5066,Z1292,Z1292⟩,⟨Z2142,(R (R Z5774 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u127 Z3056 127),Z7127,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4710 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1468,Z5221,Z1468,Z1468⟩,⟨Z2341,Z6007,Z2341,Z2341⟩,⟨(R u127 Z3257 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4874 u102 102) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R Z7525 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z173,Z3813,Z173,Z173⟩,⟨Z1075,(R (R Z5003 u76 76) u102 102),Z1075,Z1075⟩,⟨Z2027,(R Z5696 u124 124),Z2027,Z2027⟩,⟨(R u127 Z2852 127),Z6971,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z4242,Z390,Z390⟩,⟨Z1363,(R Z5114 u90 90),Z1363,Z1363⟩,⟨Z2169,(R (R Z5798 u102 102) u112 112),Z2169,Z2169⟩,⟨(R u63 Z3140 63),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4748 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,Z5267,Z1497,Z1497⟩,⟨Z2359,Z6139,Z2359,Z2359⟩,⟨(R u127 Z3292 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4907 u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5531 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2594,Z6631,Z2594,Z2594⟩,⟨Z3604,(R (R Z7566 u88 88) u118 118),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z7663,(R u65 Z24 65)⟩,⟨Z949,(R Z4934 u76 76),Z949,Z949⟩,⟨Z1894,(R (R Z5568 u90 90) u112 112),Z1894,Z1894⟩,⟨(R Z2671 u36 36),(R (R Z6751 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R (R Z5023 u76 76) u102 102),Z1181,Z1181⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5728 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4538 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1399,Z1399⟩,⟨(R Z2236 u108 108),(R Z5839 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3201,(R (R (R Z7205 u18 18) u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z702,(R (R Z4817 u90 90) u102 102),Z702,Z702⟩,⟨(R u86 Z1540 86),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6203 u18 18) u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3413,Z7340,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,Z7741,(R u65 Z66 65)⟩,⟨Z979,(R (R Z4966 u76 76) u90 90),Z979,Z979⟩,⟨Z1932,(R (R Z5614 u36 36) u100 100),Z1932,Z1932⟩,⟨(R u113 Z2739 113),Z6865,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,(R (R Z4010 u36 36) u100 100),Z300,Z300⟩,⟨Z1254,(R (R Z5049 u76 76) u124 124),Z1254,Z1254⟩,⟨Z2121,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2121,Z2121⟩,⟨Z2990,(R Z7088 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u76 76),(R Z4593 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1425,(R Z5179 u112 112),Z1425,Z1425⟩,⟨Z2295,Z5915,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,(R Z4855 u112 112),Z720,Z720⟩,⟨Z1628,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1628,Z1628⟩,⟨(R u49 Z2515 49),Z6311,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R Z7505 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R Z7832 u118 118),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4987 u76 76) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2002,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R (R Z6913 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z356,(R Z4070 u76 76),Z356,Z356⟩,⟨Z1300,Z5072,Z1300,Z1300⟩,⟨(R u44 Z2147 44),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3063 127),(R Z7135 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R Z4734 u76 76),Z579,Z579⟩,⟨Z1478,(R Z5228 u90 90),Z1478,Z1478⟩,⟨Z2345,Z6031,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R (R Z7241 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4887 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6555,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3566,(R Z7539 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3829,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5007 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2032,(R (R Z5703 u112 112) u124 124),Z2032,Z2032⟩,⟨Z2872,Z6978,Z2872,Z2872⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2179,(R (R Z5807 u102 102) u112 112),Z2179,Z2179⟩,⟨(R u127 Z3154 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4758 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,(R (R Z5271 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2363,Z6155,Z2363,Z2363⟩,⟨Z3317,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4912 u76 76) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1786 u36 36),(R (R Z5538 u90 90) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),Z6659,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,Z7581,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7639,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4917 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2624 113),(R Z6703 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1130,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1130,Z1130⟩,⟨Z2040,(R (R Z5710 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2884,Z6994,Z2884,Z2884⟩⟩,⟨⟨(R Z405 u88 88),Z4438,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1382,(R Z5139 u102 102),Z1382,Z1382⟩,⟨(R Z2184 u108 108),(R (R Z5814 u102 102) u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3166 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R (R Z4774 u36 36) u100 100),Z669,Z669⟩,⟨Z1512,(R (R Z5276 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2368,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2368,Z2368⟩,⟨Z3328,(R (R (R Z7276 u18 18) u82 82) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7672,(R u65 Z31 65)⟩,⟨Z961,(R Z4954 u76 76),Z961,Z961⟩,⟨(R Z1918 u102 102),(R (R Z5581 u90 90) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6757 u18 18) u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,⟨Z1191,(R (R Z5032 u76 76) u112 112),Z1191,Z1191⟩,⟨Z2104,(R Z5741 u124 124),Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z465,(R (R Z4561 u36 36) u100 100),Z465,Z465⟩,⟨Z1404,(R Z5160 u102 102),Z1404,Z1404⟩,⟨(R u44 Z2246 44),(R Z5857 u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3215,(R (R (R Z7211 u18 18) u82 82) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z707,(R (R Z4828 u36 36) u100 100),Z707,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5441 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6219 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,Z7382,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3732,(R Z7757 u118 118),(R u1 Z89 1)⟩,⟨Z990,(R (R Z4971 u76 76) u90 90),Z990,Z990⟩,⟨Z1937,(R Z5634 u112 112),Z1937,Z1937⟩,⟨Z2755,Z6889,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z331 79),Z4026,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R (R Z5054 u76 76) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,(R (R Z5762 u36 36) u100 100),Z2135,Z2135⟩,⟨(R (R Z3014 u90 90) u124 124),Z7096,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z512,(R Z4634 u112 112),Z512,Z512⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5187 u112 112),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2327,(R (R Z5963 u18 18) u82 82),Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4862 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1645,(R (R Z5477 u102 102) u112 112),Z1645,Z1645⟩,⟨(R u113 Z2528 113),Z6423,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3514,(R Z7515 u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z146,Z3793,Z146,Z146⟩,⟨(R u86 Z1051 86),(R (R Z4993 u76 76) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2010,(R Z5672 u102 102),Z2010,Z2010⟩,⟨(R u127 Z2837 127),(R Z6948 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z372,(R Z4110 u76 76),Z372,Z372⟩,⟨Z1311,Z5101,Z1311,Z1311⟩,⟨(R u44 Z2152 44),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3087 44),(R Z7156 u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z618,(R Z4740 u76 76),Z618,Z618⟩,⟨Z1490,(R Z5245 u124 124),Z1490,Z1490⟩,⟨Z2351,(R (R Z6102 u18 18) u82 82),Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4898 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1734 u36 36),(R (R Z5517 u90 90) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2546 49),Z6587,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,(R (R Z7550 u88 88) u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,Z7644,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4922 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1154,Z1154⟩,⟨Z2050,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),Z7012,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4474 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R Z5146 u124 124),Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z5823,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3188,(R (R Z7190 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨Z690,(R Z4799 u90 90),Z690,Z690⟩,⟨(R Z1526 u22 22),(R Z5288 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2380,(R (R Z6186 u18 18) u82 82),Z2380,Z2380⟩,⟨Z3357,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7685 u118 118),(R u1 Z37 1)⟩,⟨Z967,(R Z4958 u76 76),Z967,Z967⟩,⟨Z1923,(R (R Z5598 u36 36) u100 100),Z1923,Z1923⟩,⟨(R (R Z2699 u100 100) u124 124),Z6767,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u86 Z276 86),Z3886,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1201,(R (R Z5038 u76 76) u112 112),Z1201,Z1201⟩,⟨Z2109,(R (R Z5748 u112 112) u124 124),Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,(R (R Z4578 u36 36) u100 100),Z478,Z478⟩,⟨Z1408,(R Z5168 u112 112),Z1408,Z1408⟩,⟨(R u44 Z2254 44),(R Z5862 u124 124),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3224 u118 118),(R (R Z7215 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z712,(R (R Z4839 u36 36) u100 100),Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5460 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u44 Z2465 44),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3456,(R Z7489 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7799,(R u1 Z104 1)⟩,⟨Z1005,(R (R Z4976 u76 76) u90 90),Z1005,Z1005⟩,⟨Z1941,(R (R Z5648 u112 112) u124 124),Z1941,Z1941⟩,⟨(R Z2776 u22 22),(R (R Z6904 u18 18) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4042 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z5059 u90 90),Z1287,Z1287⟩,⟨(R u44 Z2139 44),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3025 63),Z7112,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4682,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R Z5208 u90 90),Z1464,Z1464⟩,⟨Z2331,Z5995,Z2331,Z2331⟩,⟨(R u127 Z3253 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),(R Z5490 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2532 113),(R Z6487 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R Z7521 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3799,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1058 86),(R Z4999 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2022,(R Z5689 u112 112),Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R Z6955 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z380,Z4210,Z380,Z380⟩,⟨Z1356,(R (R Z5106 u90 90) u102 102),Z1356,Z1356⟩,⟨Z2156,(R (R Z5794 u102 102) u124 124),Z2156,Z2156⟩,⟨(R u63 Z3126 63),Z7169,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4745 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1494,(R (R Z5258 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2356,Z6123,Z2356,Z2356⟩,⟨(R u63 Z3272 63),(R (R Z7257 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4903 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1758,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2570 113),Z6615,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3593,(R (R Z7562 u88 88) u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7650 u118 118),(R u65 Z20 65)⟩,⟨Z940,(R (R (R Z4927 u36 36) u76 76) u100 100),Z940,Z940⟩,⟨Z1873,(R (R Z5556 u90 90) u102 102),Z1873,Z1873⟩,⟨(R Z2668 u36 36),(R (R Z6748 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2066,(R (R Z5721 u102 102) u112 112),Z2066,Z2066⟩,⟨Z2912,(R Z7032 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4514 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R (R Z5150 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2229,(R Z5834 u112 112),Z2229,Z2229⟩,⟨Z3197,(R (R (R Z7202 u18 18) u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z694,(R Z4813 u90 90),Z694,Z694⟩,⟨(R u86 Z1534 86),(R Z5312 u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6198 u18 18) u82 82),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3395,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,Z7715,(R u65 Z62 65)⟩,⟨Z976,(R Z4963 u76 76),Z976,Z976⟩,⟨Z1929,(R Z5606 u124 124),Z1929,Z1929⟩,⟨(R u49 Z2707 49),Z6822,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3998,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1236,(R Z5044 u76 76),Z1236,Z1236⟩,⟨Z2115,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2115,Z2115⟩,⟨Z2984,(R Z7084 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z492,(R (R (R Z4584 u36 36) u100 100) u124 124),Z492,Z492⟩,⟨Z1412,Z5175,Z1412,Z1412⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5870 u112 112),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3229 u118 118),(R (R Z7219 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z717,(R (R Z4849 u36 36) u100 100),Z717,Z717⟩,⟨Z1606,(R (R Z5466 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6255,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3463,(R Z7502 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R Z7828 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4980 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1977,(R (R Z5653 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2806,(R (R Z6908 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z349,(R (R Z4065 u76 76) u90 90),Z349,Z349⟩,⟨Z1294,(R Z5069 u112 112),Z1294,Z1294⟩,⟨Z2144,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7129,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4714 u112 112) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,(R Z5222 u90 90),Z1469,Z1469⟩,⟨Z2342,Z6015,Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4879 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5503 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6539,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3557,(R Z7527 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,⟨(R u86 Z1110 86),(R Z5004 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2028,(R Z5698 u112 112),Z2028,Z2028⟩,⟨Z2855,Z6972,Z2855,Z2855⟩⟩,⟨⟨Z392,(R (R Z4330 u36 36) u100 100),Z392,Z392⟩,⟨Z1364,Z5116,Z1364,Z1364⟩,⟨Z2170,(R Z5801 u102 102),Z2170,Z2170⟩,⟨(R u127 Z3151 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4749 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1499,Z1499⟩,⟨Z2360,Z6143,Z2360,Z2360⟩,⟨(R u127 Z3294 127),(R (R Z7265 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4908 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2595 49),Z6639,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3613,Z7567,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7665 u118 118),(R u65 Z25 65)⟩,⟨Z950,(R (R Z4935 u76 76) u124 124),Z950,Z950⟩,⟨Z1896,(R Z5569 u90 90),Z1896,Z1896⟩,⟨(R Z2672 u36 36),(R (R Z6752 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1187,Z1187⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5730 u124 124),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2940 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4542,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R (R Z5154 u36 36) u100 100),Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R Z5841 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3203,(R (R (R Z7206 u18 18) u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z703,(R (R Z4822 u90 90) u112 112),Z703,Z703⟩,⟨(R u86 Z1541 86),(R Z5424 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2401,(R (R Z6207 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3417,Z7377,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,Z7744,(R u65 Z68 65)⟩,⟨Z980,(R (R Z4967 u76 76) u90 90),Z980,Z980⟩,⟨Z1933,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1933,Z1933⟩,⟨(R u113 Z2743 113),(R Z6867 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4012 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1259,(R Z5050 u76 76),Z1259,Z1259⟩,⟨Z2122,(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),Z2122,Z2122⟩,⟨Z2997,(R Z7091 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4606 u102 102) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5181 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2303,(R Z5947 u118 118),Z2303,Z2303⟩,⟨(R u63 Z3238 63),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,(R Z4857 u124 124),Z721,Z721⟩,⟨Z1629,(R (R Z5470 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6346,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7508 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,(R Z4988 u76 76),Z1023,Z1023⟩,⟨Z2004,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R (R Z6914 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z359,(R Z4078 u76 76),Z359,Z359⟩,⟨Z1301,Z5091,Z1301,Z1301⟩,⟨(R u44 Z2148 44),(R (R Z5780 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3068 u124 124),Z7136,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4736 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1479,(R (R Z5231 u90 90) u112 112),Z1479,Z1479⟩,⟨Z2347,(R (R Z6034 u18 18) u82 82),Z2347,Z2347⟩,⟨Z3264,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),(R Z4890 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5508 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6559,Z2541,Z2541⟩,⟨Z3569,(R Z7542 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3830,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5008 u76 76) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2033,(R Z5704 u112 112),Z2033,Z2033⟩,⟨Z2875,(R Z6980 u118 118),Z2875,Z2875⟩⟩,⟨⟨Z401,(R (R Z4406 u90 90) u112 112),Z401,Z401⟩,⟨Z1371,(R (R Z5128 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2180,(R Z5808 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4764 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5272 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2364,Z6159,Z2364,Z2364⟩,⟨Z3318,(R (R Z7271 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z792 79),(R Z4913 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R Z5539 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z6663,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3618,Z7587,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7640,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R Z6710 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3845,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1150,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1150,Z1150⟩,⟨Z2044,(R (R Z5711 u36 36) u100 100),Z2044,Z2044⟩,⟨Z2891,Z6997,Z2891,Z2891⟩⟩,⟨⟨Z406,(R Z4454 u112 112),Z406,Z406⟩,⟨Z1388,Z5141,Z1388,Z1388⟩,⟨(R Z2185 u108 108),(R Z5815 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3175,(R (R Z7187 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4775 u102 102),Z671,Z671⟩,⟨Z1513,(R Z5277 u102 102),Z1513,Z1513⟩,⟨Z2369,(R (R (R Z6179 u18 18) u82 82) u88 88),Z2369,Z2369⟩,⟨Z3351,(R (R Z7277 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7677,(R u65 Z34 65)⟩,⟨Z964,(R Z4955 u76 76),Z964,Z964⟩,⟨(R Z1919 u102 102),(R (R Z5583 u90 90) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2695 u124 124),(R (R Z6761 u18 18) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z270 u22 22),Z3881,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1192,(R Z5033 u76 76),Z1192,Z1192⟩,⟨Z2105,(R Z5743 u112 112),Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,(R (R Z4566 u36 36) u100 100),Z471,Z471⟩,⟨Z1405,(R (R Z5161 u102 102) u112 112),Z1405,Z1405⟩,⟨(R u44 Z2248 44),(R (R Z5858 u112 112) u124 124),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3216,(R (R (R Z7212 u18 18) u82 82) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z708,(R Z4829 u102 102),Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5444 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6222 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R Z7404 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7758,(R u1 Z90 1)⟩,⟨(R Z992 u18 18),(R (R Z4972 u76 76) u90 90),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z1938,(R Z5639 u112 112),Z1938,Z1938⟩,⟨Z2756,(R (R Z6901 u18 18) u82 82),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z334 79),Z4030,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R Z5055 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2136,Z2136⟩,⟨(R (R Z3015 u90 90) u124 124),Z7100,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4638,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5188 u112 112) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2328,Z5967,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4863 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),(R (R Z5479 u102 102) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2529 113),Z6435,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,(R Z7518 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨(R u86 Z1052 86),(R Z4994 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2015,(R Z5673 u102 102),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z6949 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,(R (R Z4150 u36 36) u100 100),Z375,Z375⟩,⟨(R Z1314 u18 18),(R Z5103 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2153,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2153,Z2153⟩,⟨(R u44 Z3091 44),Z7157,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1491,Z5247,Z1491,Z1491⟩,⟨Z2352,(R (R Z6103 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4899 u112 112) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1735 u36 36),(R Z5518 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2547 49),(R Z6595 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,(R Z7553 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z7645,(R u1 Z15 1)⟩,⟨Z917,(R (R Z4923 u76 76) u90 90),Z917,Z917⟩,⟨(R Z1815 u100 100),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6734 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1167,Z1167⟩,⟨(R Z2051 u36 36),(R (R Z5716 u36 36) u100 100),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7014 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4482,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5147,Z1393,Z1393⟩,⟨Z2189,(R Z5824 u112 112),Z2189,Z2189⟩,⟨Z3194,(R (R Z7193 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z691,(R (R Z4803 u36 36) u100 100),Z691,Z691⟩,⟨(R u86 Z1528 86),(R Z5307 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2381,(R (R Z6190 u18 18) u82 82),Z2381,Z2381⟩,⟨Z3359,(R (R Z7289 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7687 u118 118),(R u1 Z39 1)⟩,⟨Z969,(R Z4959 u76 76),Z969,Z969⟩,⟨Z1925,(R Z5599 u102 102),Z1925,Z1925⟩,⟨Z2700,(R Z6794 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z281 86),(R Z3974 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1202,(R Z5039 u76 76),Z1202,Z1202⟩,⟨Z2110,(R Z5749 u112 112),Z2110,Z2110⟩,⟨Z2961,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z481,(R (R (R Z4581 u36 36) u100 100) u124 124),Z481,Z481⟩,⟨Z1409,(R Z5170 u124 124),Z1409,Z1409⟩,⟨(R u44 Z2255 44),(R (R Z5864 u112 112) u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3225 u118 118),(R (R Z7216 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z714,(R Z4840 u102 102),Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5462 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u44 Z2466 44),(R (R Z6230 u18 18) u82 82),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3458,(R Z7494 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7801 u118 118),(R u65 Z115 65)⟩,⟨Z1006,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1006,Z1006⟩,⟨Z1942,(R Z5649 u112 112),Z1942,Z1942⟩,⟨(R Z2777 u22 22),(R (R Z6905 u18 18) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4044 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,Z5062,Z1289,Z1289⟩,⟨(R u44 Z2140 44),(R (R Z5771 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3036 63),Z7114,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4688 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R (R Z5212 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2338,Z5999,Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4867 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),(R Z5495 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2533 113),Z6495,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3536,(R Z7523 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3800,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u86 Z1059 86),(R (R Z5000 u76 76) u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2024,(R Z5691 u124 124),Z2024,Z2024⟩,⟨(R u127 Z2849 127),(R Z6956 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,(R (R Z4214 u36 36) u100 100),Z383,Z383⟩,⟨Z1361,(R (R Z5111 u90 90) u112 112),Z1361,Z1361⟩,⟨Z2167,(R Z5795 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3127 63),(R Z7170 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4746 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1495,(R Z5259 u102 102),Z1495,Z1495⟩,⟨Z2357,Z6131,Z2357,Z2357⟩,⟨(R u63 Z3273 63),(R (R Z7258 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4904 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5523 u90 90) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R Z6622 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3595,(R Z7563 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7651,(R u65 Z21 65)⟩,⟨Z941,(R (R Z4928 u76 76) u102 102),Z941,Z941⟩,⟨Z1892,(R (R Z5558 u90 90) u102 102),Z1892,Z1892⟩,⟨Z2669,(R (R Z6749 u18 18) u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R (R Z5021 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5722 u102 102),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4518 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,(R (R Z5151 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2230,(R Z5835 u124 124),Z2230,Z2230⟩,⟨Z3199,(R (R (R Z7203 u18 18) u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z695,(R Z4815 u90 90),Z695,Z695⟩,⟨(R u86 Z1535 86),(R Z5418 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6199 u18 18) u82 82),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3397,(R Z7308 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R Z7716 u118 118),(R u65 Z63 65)⟩,⟨Z977,(R (R Z4964 u76 76) u124 124),Z977,Z977⟩,⟨Z1930,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1930,Z1930⟩,⟨(R u49 Z2719 49),Z6826,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),Z4002,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1248,(R Z5046 u76 76),Z1248,Z1248⟩,⟨Z2116,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2116,Z2116⟩,⟨Z2986,(R Z7085 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z503,(R (R Z4586 u36 36) u100 100),Z503,Z503⟩,⟨Z1413,(R Z5176 u124 124),Z1413,Z1413⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5871 u112 112) u124 124),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3232 63),(R (R Z7220 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z718,(R Z4850 u102 102),Z718,Z718⟩,⟨Z1617,(R (R Z5467 u36 36) u100 100),Z1617,Z1617⟩,⟨(R u49 Z2511 49),Z6279,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,(R Z7503 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7829,(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z4981 u36 36) u76 76) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1978,(R Z5654 u102 102),Z1978,Z1978⟩,⟨(R u63 Z2808 63),(R (R Z6909 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z353,(R (R Z4066 u76 76) u90 90),Z353,Z353⟩,⟨Z1295,Z5070,Z1295,Z1295⟩,⟨Z2145,(R (R Z5776 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7131,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4718 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,(R Z5224 u90 90),Z1470,Z1470⟩,⟨Z2343,Z6019,Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4881 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5504 u112 112) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6543,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,(R (R Z7529 u88 88) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3826,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5005 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2029,(R Z5700 u124 124),Z2029,Z2029⟩,⟨Z2859,Z6974,Z2859,Z2859⟩⟩,⟨⟨Z394,(R Z4362 u124 124),Z394,Z394⟩,⟨Z1366,(R Z5123 u112 112),Z1366,Z1366⟩,⟨Z2171,(R (R Z5803 u102 102) u112 112),Z2171,Z2171⟩,⟨(R u127 Z3152 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,(R (R Z5269 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2361,Z6147,Z2361,Z2361⟩,⟨(R u127 Z3299 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4910 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1763 u102 102),(R (R Z5533 u90 90) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2596 49),Z6643,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3614,Z7569,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,Z7669,(R u65 Z26 65)⟩,⟨Z951,(R Z4936 u76 76),Z951,Z951⟩,⟨Z1897,(R (R Z5573 u90 90) u112 112),Z1897,Z1897⟩,⟨(R Z2673 u36 36),(R (R Z6753 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1188,(R (R Z5026 u76 76) u102 102),Z1188,Z1188⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5734 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2943 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4546 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z5843 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3209,(R (R (R Z7207 u18 18) u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z704,(R Z4823 u90 90),Z704,Z704⟩,⟨Z1542,(R (R Z5427 u90 90) u112 112),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6210 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,Z7379,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R Z7746 u118 118),(R u65 Z70 65)⟩,⟨Z987,(R (R Z4968 u76 76) u90 90),Z987,Z987⟩,⟨Z1934,(R (R Z5621 u102 102) u112 112),Z1934,Z1934⟩,⟨(R u113 Z2744 113),Z6868,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4014 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R (R Z5051 u76 76) u112 112),Z1273,Z1273⟩,⟨Z2125,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2125,Z2125⟩,⟨Z3008,(R (R Z7093 u88 88) u118 118),Z3008,Z3008⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4610 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5183 u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2304,Z5955,Z2304,Z2304⟩,⟨(R u63 Z3239 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,(R (R (R Z4859 u36 36) u100 100) u102 102),Z722,Z722⟩,⟨Z1630,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2525 113),(R Z6354 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R Z7509 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1045 u22 22),(R (R Z4989 u76 76) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2006,(R (R Z5669 u36 36) u100 100),Z2006,Z2006⟩,⟨(R u63 Z2824 63),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z365,(R (R (R Z4082 u36 36) u76 76) u100 100),Z365,Z365⟩,⟨Z1304,(R Z5098 u112 112),Z1304,Z1304⟩,⟨(R u44 Z2149 44),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3074 44),Z7148,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4737 u76 76) u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1480,(R Z5232 u90 90),Z1480,Z1480⟩,⟨Z2348,(R (R Z6035 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4892 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5510 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6563 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,(R Z7543 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3831,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5009 u76 76),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2034,(R Z5707 u124 124),Z2034,Z2034⟩,⟨Z2878,Z6981,Z2878,Z2878⟩⟩,⟨⟨(R Z402 u88 88),Z4426,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1375,(R Z5129 u102 102),Z1375,Z1375⟩,⟨Z2181,(R Z5810 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3163 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R (R (R Z5273 u36 36) u100 100) u112 112),Z1506,Z1506⟩,⟨Z2365,(R Z6163 u118 118),Z2365,Z2365⟩,⟨Z3320,(R (R Z7272 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4914 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1788 u36 36),(R (R Z5540 u90 90) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6667 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3619,Z7617,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z7641 u118 118),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4919 u76 76) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1151,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1151,Z1151⟩,⟨Z2045,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2045,Z2045⟩,⟨Z2902,(R Z6999 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z408 1),Z4458,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R Z5144 u112 112),Z1389,Z1389⟩,⟨(R Z2186 u108 108),(R (R Z5816 u102 102) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3177,(R (R (R Z7188 u18 18) u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z688,Z4776,Z688,Z688⟩,⟨Z1516,(R (R Z5281 u102 102) u112 112),Z1516,Z1516⟩,⟨Z2370,(R (R Z6182 u18 18) u82 82),Z2370,Z2370⟩,⟨Z3352,(R (R Z7282 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7682,Z35⟩,⟨Z965,(R (R (R Z4956 u36 36) u76 76) u100 100),Z965,Z965⟩,⟨(R Z1920 u102 102),(R Z5589 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R (R Z6762 u18 18) u82 82) u118 118),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R Z272 u22 22),Z3882,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1199,(R (R Z5034 u76 76) u124 124),Z1199,Z1199⟩,⟨Z2107,(R Z5745 u124 124),Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R (R Z7046 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,(R (R (R Z4574 u36 36) u100 100) u112 112),Z472,Z472⟩,⟨Z1406,(R (R Z5163 u102 102) u124 124),Z1406,Z1406⟩,⟨(R u44 Z2249 44),(R Z5859 u112 112),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3219,(R (R (R (R Z7213 u18 18) u82 82) u88 88) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z709,(R Z4834 u112 112),Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5450 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6223 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,Z7416,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7764 u118 118),(R u1 Z91 1)⟩,⟨Z995,(R (R Z4973 u76 76) u90 90),Z995,Z995⟩,⟨Z1939,(R Z5643 u112 112),Z1939,Z1939⟩,⟨Z2767,(R (R Z6902 u18 18) u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z335 79),(R Z4034 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R (R Z5056 u76 76) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),(R (R Z5765 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3017 u90 90) u124 124),Z7107,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4646,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z5189 u112 112),Z1447,Z1447⟩,⟨Z2329,Z5983,Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R (R Z7231 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),(R Z5484 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6443 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,(R Z7519 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3795,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 Z1053 86),(R Z4997 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2016,(R (R Z5676 u102 102) u112 112),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z6951 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z377,Z4158,Z377,Z377⟩,⟨Z1341,(R Z5104 u90 90),Z1341,Z1341⟩,⟨Z2154,(R (R Z5787 u36 36) u100 100),Z2154,Z2154⟩,⟨Z3093,(R Z7161 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4742 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,(R (R Z5248 u36 36) u100 100),Z1492,Z1492⟩,⟨Z2353,Z6107,Z2353,Z2353⟩,⟨(R u63 Z3270 63),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4900 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1736 u36 36),(R (R Z5519 u90 90) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2549 49),Z6603,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,(R Z7556 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7646,(R u1 Z18 1)⟩,⟨Z922,(R Z4925 u76 76),Z922,Z922⟩,⟨Z1817,(R (R Z5552 u90 90) u102 102),Z1817,Z1817⟩,⟨Z2647,Z6737,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨(R Z2052 u36 36),(R Z5717 u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7018,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4498 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1394,Z1394⟩,⟨(R u44 Z2191 44),(R Z5828 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3195,(R (R Z7195 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z692,(R Z4809 u112 112),Z692,Z692⟩,⟨Z1529,(R (R Z5308 u112 112) u124 124),Z1529,Z1529⟩,⟨Z2384,(R (R Z6194 u18 18) u82 82),Z2384,Z2384⟩,⟨Z3372,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z7690,(R u1 Z42 1)⟩,⟨Z970,(R Z4960 u76 76),Z970,Z970⟩,⟨Z1927,(R Z5604 u112 112),Z1927,Z1927⟩,⟨(R u49 Z2705 49),Z6818,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z284,Z3978,Z284,Z284⟩,⟨(R Z1205 u22 22),(R Z5041 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2112,(R Z5750 u124 124),Z2112,Z2112⟩,⟨Z2965,(R (R Z7052 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z483,(R (R (R Z4582 u36 36) u100 100) u124 124),Z483,Z483⟩,⟨Z1410,Z5173,Z1410,Z1410⟩,⟨(R u44 Z2258 44),(R Z5868 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3227 u118 118),(R (R Z7217 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z715,(R Z4845 u112 112),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5463,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,(R (R Z6231 u18 18) u82 82),Z2478,Z2478⟩,⟨Z3460,(R Z7497 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7813 u118 118),(R u65 Z116 65)⟩,⟨Z1016,(R (R Z4978 u76 76) u90 90),Z1016,Z1016⟩,⟨Z1943,(R Z5650 u124 124),Z1943,Z1943⟩,⟨(R Z2778 u22 22),(R (R Z6906 u18 18) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z4046,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,(R (R Z5063 u36 36) u100 100),Z1291,Z1291⟩,⟨Z2141,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z7117,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4698,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1467,(R Z5218 u112 112),Z1467,Z1467⟩,⟨Z2340,Z6003,Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4872 u102 102) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5497 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6519,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3545,(R Z7524 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3810,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1063,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1063,Z1063⟩,⟨Z2025,(R Z5694 u112 112),Z2025,Z2025⟩,⟨(R u127 Z2850 127),(R (R Z6957 u88 88) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z386,(R Z4238 u112 112),Z386,Z386⟩,⟨Z1362,(R Z5112 u90 90),Z1362,Z1362⟩,⟨Z2168,(R Z5797 u102 102),Z2168,Z2168⟩,⟨(R u63 Z3128 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4747 u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R Z5264 u112 112),Z1496,Z1496⟩,⟨Z2358,Z6135,Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4906 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5528 u90 90) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6623 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3596,(R Z7565 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7660,(R u65 Z22 65)⟩,⟨Z948,(R (R Z4933 u76 76) u112 112),Z948,Z948⟩,⟨Z1893,(R (R Z5562 u90 90) u112 112),Z1893,Z1893⟩,⟨(R Z2670 u36 36),(R (R (R Z6750 u18 18) u82 82) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R (R Z5022 u76 76) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5723 u102 102) u124 124),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2921 49),(R (R Z7038 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5152 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2235,(R Z5837 u124 124),Z2235,Z2235⟩,⟨Z3200,(R (R (R Z7204 u18 18) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z697,(R (R (R Z4816 u36 36) u90 90) u100 100),Z697,Z697⟩,⟨Z1536,(R Z5420 u90 90),Z1536,Z1536⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6202 u18 18) u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3412,(R Z7313 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R Z7730 u118 118),(R u65 Z65 65)⟩,⟨Z978,(R Z4965 u76 76),Z978,Z978⟩,⟨Z1931,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R Z6827 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4006,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1251,(R (R Z5047 u76 76) u112 112),Z1251,Z1251⟩,⟨Z2119,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2119,Z2119⟩,⟨Z2989,(R Z7087 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4590 u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1414,Z5177,Z1414,Z1414⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5872 u124 124),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3233 63),(R (R Z7223 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z719,Z4851,Z719,Z719⟩,⟨Z1627,(R (R Z5468 u36 36) u100 100),Z1627,Z1627⟩,⟨(R u49 Z2514 49),(R Z6287 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z7504 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7831,(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),(R (R Z4982 u76 76) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2001,(R Z5659 u112 112),Z2001,Z2001⟩,⟨(R u63 Z2811 63),(R (R Z6910 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,(R (R Z4067 u76 76) u90 90),Z354,Z354⟩,⟨Z1298,(R Z5071 u124 124),Z1298,Z1298⟩,⟨Z2146,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7133,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4733 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1471,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1471,Z1471⟩,⟨Z2344,(R Z6023 u118 118),Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4885 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5505 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6547,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3563,(R Z7530 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3827,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5006 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2030,(R Z5702 u112 112),Z2030,Z2030⟩,⟨Z2871,Z6975,Z2871,Z2871⟩⟩,⟨⟨Z397,(R Z4378 u90 90),Z397,Z397⟩,⟨Z1369,(R Z5125 u124 124),Z1369,Z1369⟩,⟨Z2172,(R (R Z5805 u102 102) u124 124),Z2172,Z2172⟩,⟨(R u127 Z3153 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4754 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1501,(R (R Z5270 u36 36) u100 100),Z1501,Z1501⟩,⟨Z2362,Z6154,Z2362,Z2362⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7269 u18 18) u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,(R Z5535 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R Z6647 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,Z7577,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,Z7670,(R u65 Z28 65)⟩,⟨Z952,(R (R Z4952 u76 76) u90 90),Z952,Z952⟩,⟨Z1911,(R Z5576 u90 90),Z1911,Z1911⟩,⟨Z2680,(R (R Z6754 u18 18) u82 82),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1189,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1189,Z1189⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5736 u124 124),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2946 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4550,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R (R Z5156 u36 36) u100 100),Z1402,Z1402⟩,⟨(R Z2240 u108 108),(R Z5852 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3210,(R (R (R Z7208 u18 18) u82 82) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z705,(R Z4825 u90 90),Z705,Z705⟩,⟨(R u86 Z1546 86),(R Z5428 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6211 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,Z7380,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3727,Z7750,(R Z87 u82 82)⟩,⟨Z988,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z988,Z988⟩,⟨Z1935,(R (R Z5623 u102 102) u124 124),Z1935,Z1935⟩,⟨(R u113 Z2745 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4018,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1274,Z1274⟩,⟨Z2133,(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),Z2133,Z2133⟩,⟨(R Z3012 u124 124),(R Z7094 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4618 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5185 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2319,Z5959,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z723,(R (R Z4860 u36 36) u100 100),Z723,Z723⟩,⟨Z1631,(R (R Z5472 u36 36) u100 100),Z1631,Z1631⟩,⟨(R u113 Z2526 113),(R Z6387 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R (R Z7510 u88 88) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨(R Z1046 u22 22),(R Z4991 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2007,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2007,Z2007⟩,⟨(R u63 Z2826 63),(R (R Z6916 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,(R (R (R Z4084 u36 36) u76 76) u100 100),Z366,Z366⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨(R u44 Z2150 44),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3085 44),(R Z7150 u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4738 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1481,(R (R Z5237 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2349,Z6087,Z2349,Z2349⟩,⟨(R u63 Z3266 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4894 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6571,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3574,(R (R Z7544 u88 88) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3832,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5010 u76 76) u124 124),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2038,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2038,Z2038⟩,⟨Z2880,Z6991,Z2880,Z2880⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4430 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨Z2182,(R (R Z5811 u102 102) u112 112),Z2182,Z2182⟩,⟨(R u127 Z3164 127),(R (R Z7181 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R (R Z5274 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2366,(R (R Z6174 u18 18) u82 82),Z2366,Z2366⟩,⟨Z3324,(R (R Z7274 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z811,(R Z4915 u76 76),Z811,Z811⟩,⟨(R Z1789 u36 36),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),Z6691,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3620,Z7633,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30123 ok30123)
