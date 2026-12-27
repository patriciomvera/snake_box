import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31102 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522881) (lf 7453331383668640809016) (lf 155653)) (node (lf 319523) (lf 1008892084880785436) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 1117010363386036310) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 909808493555515400) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3375473) (lf 1062960575887786052) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 900812291967615016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465169) (lf 129755191017484) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163082014898) (lf 7453223273088327909388) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 86321931657349) (lf 13087146030) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777896962130068) (lf 1135030259721961516) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12618104422856248672278) (lf 891817741525762098) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558077) (lf 7305793440084505690132) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127537679366701088780) (lf 9298122862643030704144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064438813) (lf 1135017065582231616) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 108864469893190) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 8117414160427787976742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3375437) (lf 1062960575082479672) (lf 1335435)) (node (lf 1368103) (lf 963856087936139292) (lf 1368103) (lf 1368103)) (node (lf 127557309112518) (lf 105014366601224) (lf 127557309112518) (lf 127557309112518)) (node (lf 1049465172316979368) (lf 1044928579017981960) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 85771370446980) (lf 3539321) (lf 1062977068562448452) (lf 85771370446980)) (node (lf 33538124849165) (lf 837769590141796396) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573265) (lf 936830092729516052) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986667575) (lf 6936804511016068513804) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 1008922875703066708) (lf 10268893331) (lf 10268893331)) (node (lf 135801968320663) (lf 7516717102) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 14966784056) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 15838904340) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730829) (lf 83567179038744) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 119854284357696) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 990906273606893648) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 6936777505910978658346) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 7674728343549600366652) (lf 13221601413)) (node (lf 31338833174565) (lf 8265123215508996046876) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432453) (lf 1826824) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 990899676335603720) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817677) (lf 954852740864573456) (lf 114362765934666) (lf 114909770817677)) (node (lf 7583686673) (lf 1116994970222805036) (lf 7583686673) (lf 7583686673)) (node (lf 118211795902611) (lf 945860936114782244) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306077753) (lf 8560199054298754662412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338296188937) (lf 702640709660016656) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511308769138242404392) (lf 138546787516462) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8389369947) (lf 1044940129527726140) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 1062952877158793252) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 837753097870065688) (lf 1319067) (lf 1319067)) (node (lf 5704851525) (lf 9298140907827865796680) (lf 5704851525) (lf 5704851525)) (node (lf 1892547) (lf 14967079004) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 846770196219133994) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 127555966140476) (lf 22541666230281)) (node (lf 57728185999369) (lf 92366493286440) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 860288693293219852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 14093533192) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 13086605356) (lf 15839412306) (lf 12013723795)) (node (lf 16308953267) (lf 1008919572671741996) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 860290894329774122) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 7231889370199221420052) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550643867) (lf 963849490866372624) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 9298276005921082507318) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 1044942872669577284) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 120957285662756) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830105) (lf 756690503600504860) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821732469624815622) (lf 1008919573745631310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 127556167565416) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 1062977066817617962) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 8560136028093227171896) (lf 286727)) (node (lf 1368227) (lf 9297978754052024352796) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 9298167939321234718810) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 81371645247496) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3506545) (lf 8560226106682844512324) (lf 1155085)) (node (lf 128655344099490) (lf 100059182383148) (lf 128655344099490) (lf 128655344099490)) (node (lf 53331750412305) (lf 738671709124853780) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 1062939681408450572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 102265521045562) (lf 10537312389) (lf 10537312389)) (node (lf 103366039732372) (lf 100059853537326) (lf 103366039732372) (lf 103366039732372)) (node (lf 135804116164759) (lf 11946156082) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227422780) (lf 8117450179329202356244) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736230924) (lf 6715317487938654404632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311917) (lf 113257214492736) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 1062957275339587622) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1062963873617412152) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1134992876326354972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7181295691) (lf 122607492284424) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 12348489736) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3391869) (lf 1062960576022003782) (lf 5301985295)) (node (lf 3154436111) (lf 963870381587218476) (lf 3154436111) (lf 3154436111)) (node (lf 114912791167120) (lf 9932890132) (lf 114912791167120) (lf 114912791167120)) (node (lf 16712130743) (lf 101164465455116) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 117660831318102) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 954876376337989678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 105015709433912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 91270471270436) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939724) (lf 1008889885857513496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 138546787516480) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 129757339058256) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 7231952432688632627242) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3359063) (lf 7453376421863937851452) (lf 1105927)) (node (lf 7046766631) (lf 1008892085954936860) (lf 7046766631) (lf 7046766631)) (node (lf 5033730061) (lf 15839256584) (lf 5033730061) (lf 5033730061)) (node (lf 15906717924) (lf 936857579513495560) (lf 15906717924) (lf 15906717924))) (node (node (lf 936836693155233932) (lf 107212048302096) (lf 15839346762) (lf 936836693155233932)) (node (lf 7583834157) (lf 116553870213164) (lf 7583834157) (lf 7583834157)) (node (lf 120410953375891) (lf 14966620196) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259417144) (lf 127552744914956) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 87971199107220) (lf 837748699420786704) (lf 87971199107220) (lf 87971199107220)) (node (lf 12416639129) (lf 900819985864589366) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057749) (lf 129757338894396) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 8560172045895129923620) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 83570400428056) (lf 1826977) (lf 1826977)) (node (lf 125908377182341) (lf 8043735292514105196622) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 1933503) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 108863060230186) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869320014209028) (lf 3539297) (lf 1062970470955712572) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 900812289283047464) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967751) (lf 891817738975625228) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323209296) (lf 1933320) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161436819) (lf 109962102112300) (lf 127558113624156) (lf 14161436819)) (node (lf 133603213631667) (lf 1008922871206674476) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 909832139498405930) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 7231952420594004721684) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 900799097828081680) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 1008908577555349562) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 107764958265412) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657838145) (lf 1062970469345099812) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214797329) (lf 85766202294300) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 1135020364117442638) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 765688905285599240) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 103366038880306) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 107764488110136) (lf 1138821)) (node (lf 10773096719422698307588) (lf 7822257242551085383708) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101532530700077023300) (lf 105012756471820) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751456828358694338600) (lf 846767993437601800) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020038157) (lf 3309941) (lf 945863681672626244) (lf 3020038157)) (node (lf 4094009387) (lf 113254932529196) (lf 4094009387) (lf 4094009387)) (node (lf 5436416017) (lf 860288693830090772) (lf 5436416017) (lf 5436416017)) (node (lf 13724918087124272316500) (lf 6789167508031340363788) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7822122132367603810436) (lf 13087146048) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 1008908577555300398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 122607492825138) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067049149) (lf 114359142055956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 9150287705672744402968) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 981901273039798336) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695200) (lf 129755929632842) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 1062958374851231782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 127555697705016) (lf 4630585349)) (node (lf 127005875314855) (lf 7896161312436369653788) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 107764957872136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 1044938474622779400) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706443) (lf 3359103) (lf 115462009143366) (lf 13892706443)) (node (lf 3154485289) (lf 1135007169977434156) (lf 3154485289) (lf 3154485289)) (node (lf 1728595) (lf 129757338566676) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 103363488743436) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1117015863829921888) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 1135020364117164078) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1004413780195098684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 93469494558756) (lf 974959) (lf 974959))) (node (node (lf 270359) (lf 819738698689396760) (lf 270359) (lf 270359)) (node (lf 581699) (lf 927851481917931592) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 990907379560972370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1062950678538158122) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 8117477222917199183932) (lf 4765048839)) (node (lf 3825541157) (lf 92362064101416) (lf 3825541157) (lf 3825541157)) (node (lf 6241787917) (lf 14966226952) (lf 6241787917) (lf 6241787917)) (node (lf 1957999) (lf 13556596744) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 1008895937198424092) (lf 115462680232016) (lf 3422724115)) (node (lf 11216124835161132302352) (lf 7516717100) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 8929206032956583854226) (lf 1044925280483532836) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477928) (lf 1062977064804352012) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 101165808427156) (lf 79172353753104) (lf 101165808427156) (lf 101165808427156)) (node (lf 12416524441) (lf 100063074844726) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 909834883244310596) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 1062958374717014052) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 8265069170114444247064) (lf 1826971) (lf 1826971)) (node (lf 8412670170696942895236) (lf 8265105228598277226574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 950367) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 114360618450986) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033287691) (lf 3342691) (lf 7674737355146901635140) (lf 5033287691)) (node (lf 1044936279962468516) (lf 9297978760649094119464) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8191291231262545068174) (lf 945860934504169484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 6272559594774731063308) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981044251920580612) (lf 123156241842220) (lf 15570206824) (lf 10182981044251920580612)) (node (lf 12416606357) (lf 1008923970718318636) (lf 12416606357) (lf 12416606357)) (node (lf 117112149942421) (lf 12819185706) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 1062950677061763092) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 8265069165716397735952) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 8265069188806141919290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008927827197329564) (lf 13289119814) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304157634784) (lf 93469628776486) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6510092321) (lf 963856087935975452) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 8265123246295321624660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 909804095508938760) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 107764085456946) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 108863999754296) (lf 1138823)) (node (lf 10773348923200854310916) (lf 9297996768450533867548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 127556167467103) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 882798990016725000) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321394720901) (lf 3408249) (lf 13154287684) (lf 86321394720901)) (node (lf 33538124898317) (lf 123151745138732) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192777) (lf 891817739512496148) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 8117333081340843999244) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 109964249923656) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 116553870213166) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 936849883938816056) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 8117513229723985657876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682637) (lf 9150341748868272947224) (lf 121506840682637) (lf 121506840682637)) (node (lf 138551150198940) (lf 981902372551442496) (lf 138551150198940) (lf 138551150198940)) (node (lf 123709890896033) (lf 945870277333106768) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293461) (lf 120957419880486) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 990893080876646456) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 9150539909450900865052) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 115455096930312) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 909834881834975240) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3506559) (lf 13288505414) (lf 44531361882121)) (node (lf 4362461225) (lf 954865381221548076) (lf 4362461225) (lf 4362461225)) (node (lf 102158438002440724053245970) (lf 891817740586237988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393833) (lf 8560172032700990390284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301641) (lf 684626311284719632) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 119854284357678) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057755) (lf 12616982588) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 6936804524210208047140) (lf 2105591) (lf 2105591))) (node (node (lf 778267) (lf 7379517368183718068248) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 963880278936961096) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 129756465717330) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 7674692304856976687146) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 8560226102284798001212) (lf 13355901063)) (node (lf 57727112224777) (lf 900812289283031080) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495245659191148556) (lf 738667311078342668) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7584210991) (lf 13959299080) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 92369916002344) (lf 13959594064) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 1008916274136809516) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045651) (lf 12819152934) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315186360) (lf 7231871355800711905300) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959644179) (lf 963849490866225168) (lf 3959644179) (lf 3959644179)) (node (lf 1116994424628641944) (lf 8043708257722201391158) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389369885) (lf 13154902084) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 114360215797796) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 1008889886931681304) (lf 1564815) (lf 1564815)) (node (lf 56630687883271) (lf 8265123242996786741326) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778560549) (lf 129757136805980) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 15839084586) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476770955) (lf 3260777) (lf 8560181070686570725444) (lf 11476770955)) (node (lf 32438747504683) (lf 954855485616947240) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 14966423564) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 6789140486433576091660) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 10939269166) (lf 10268876947) (lf 10268876947)) (node (lf 12685090981) (lf 1008926169741606956) (lf 12685090981) (lf 12685090981)) (node (lf 117112082825364) (lf 1044928579018416170) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846119099) (lf 103364025614356) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477269) (lf 8043744265628499492880) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 981886980865081402) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1044943978019749958) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 7231970444888118886438) (lf 3219847) (lf 3219847))) (node (node (lf 10805780625) (lf 1134992876326191132) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489704943750) (lf 8265123247394833252438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 765693303332175880) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 15839150130) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7674692312553558081592) (lf 286725)) (node (lf 352291) (lf 85769423536156) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 1135024762163953750) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 945837291111350280) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3441009) (lf 7748569367438147846212) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 8265069178910537269288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412361) (lf 129751768096780) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528306159701) (lf 90169349013516) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537345173) (lf 1008906383028650038) (lf 10537345173) (lf 10537345173)) (node (lf 103366442500260) (lf 136347495825452) (lf 103366442500260) (lf 103366442500260)) (node (lf 12618104422856248573974) (lf 909832140035276850) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329235005) (lf 7674728321559367811092) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 8265123208911926280208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 954876376337989696) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 936859779543466058) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 1062952877293010982) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3391821) (lf 7748569360841078079544) (lf 1597579)) (node (lf 30239724216359) (lf 1008892084880932892) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557309112516) (lf 90166329114632) (lf 127557309112516) (lf 127557309112516)) (node (lf 9150634525732254580904) (lf 129753780928520) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 85771571798148) (lf 3187075) (lf 1044942873474957380) (lf 85771571798148)) (node (lf 11068316684945203691532) (lf 100059853537324) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123709085524113) (lf 945860935041040404) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130803) (lf 7231952416195958210572) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 116561319690324) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 136347495432238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 1044940129259290680) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548160517701820) (lf 9933062164) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6936696433977169445004) (lf 900803493190008856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 123152819290176) (lf 516143) (lf 516143)) (node (lf 9445746397716005126304) (lf 1044949469739343952) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522841) (lf 97867943788586) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 107764756545596) (lf 11074183301)) (node (lf 22542605918217) (lf 981870488190664732) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787979) (lf 120959097602056) (lf 6241787979) (lf 6241787979)) (node (lf 9224444023324234301610) (lf 1044942872669356040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87970662170764) (lf 954870333050617872) (lf 8117504252211544850506) (lf 87970662170764)) (node (lf 4362444841) (lf 1135009369000722476) (lf 4362444841) (lf 4362444841)) (node (lf 133605361361107) (lf 945846088077295652) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515496) (lf 1062960572129689612) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330428900450345598996) (lf 7895909104260166680592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511308765289750265880) (lf 837769590544482358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6241869853) (lf 129754989060156) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 7453367401470543560740) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 900803493190172696) (lf 1319063) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 1008916275210747976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 15570821224) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 107763548586026) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 15839232060) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 1116985074618040360) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300615) (lf 846753702135431180) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407344877774) (lf 115456506216456) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161207443) (lf 10939269164) (lf 14093811794) (lf 14161207443)) (node (lf 12550824083) (lf 113257214492716) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045637) (lf 1004406082405629994) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 7453250299084138692628) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 79172353916944) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 900822184887844922) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 129755525972031) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034753) (lf 127554355527716) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 85764994334748) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 9150593980134220103758) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 15839256692) (lf 15906676901) (lf 15906676901)) (node (lf 3309875) (lf 129753781534762) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 1062952878500970552) (lf 548871)) (node (lf 1400995) (lf 837755296893321244) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 1135026961187209306) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 765702099425329160) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1946263563) (lf 3178869) (lf 1062963874422718532) (lf 1946263563)) (node (lf 128654337392778) (lf 102258474074156) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843434513) (lf 860280997248581652) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329300565) (lf 738667312487628812) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117108525670533) (lf 107214866874426) (lf 117108525670533) (lf 117108525670533)) (node (lf 103366442385556) (lf 954863182198259758) (lf 103366442385556) (lf 103366442385556)) (node (lf 135804116066455) (lf 14966734898) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498824769596) (lf 8560172037099036901396) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 86322065875085) (lf 702645109048705048) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 1117005965339246656) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 14966931530) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 882796794214907942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3408207) (lf 936849885348102200) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 9298059818845317169180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214667) (lf 105015708942344) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 129754720567304) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956875) (lf 3416479) (lf 114362497499206) (lf 9731956875)) (node (lf 7449468967) (lf 1008906378532012076) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751184) (lf 14966489108) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880279) (lf 8117396131735627300876) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 119859854573658) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 981897974504865838) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 882810542942093372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 6789167521225479897124) (lf 1007735) (lf 1007735))) (node (node (lf 8117414155484147122316) (lf 83570400264216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 1135043453861691456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 14094426194) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 7453313361573549899818) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 108864268189756) (lf 1006706695)) (node (lf 31338833174537) (lf 9150593952646429409308) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241738765) (lf 15838470152) (lf 6241738765) (lf 6241738765)) (node (lf 16913375466) (lf 13288128520) (lf 16913375466) (lf 16913375466))) (node (node (lf 114359947894926) (lf 89620398571544) (lf 8560280153176907939914) (lf 114359947894926)) (node (lf 7583670289) (lf 117653516058668) (lf 7583670289) (lf 7583670289)) (node (lf 8929206034056162730178) (lf 990896932388569124) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710125199416) (lf 15838838796) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 828750302635278484) (lf 79169132527632) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622839) (lf 954863182198341686) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767837) (lf 105015977869372) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 1062957275205369892) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 1116976278525181976) (lf 1269911) (lf 1269911)) (node (lf 1026937276696404162) (lf 8265096221399022469198) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8929278100447367282850) (lf 1933407) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 1062958375119667242) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3162467) (lf 990895279899902012) (lf 1138699)) (node (lf 101166412513444) (lf 92366493302824) (lf 101166412513444) (lf 101166412513444)) (node (lf 131405532717255) (lf 909832137485139980) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 950280) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 109964249595948) (lf 15839494236) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 116555749425196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509879316) (lf 936842187357421610) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599019) (lf 7674674278363839266836) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 7822347307946563190800) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 102262098100282) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 122608700784708) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 1062977066414964772) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346521) (lf 900805692213264412) (lf 4362346521) (lf 4362346521)) (node (lf 118210990497927) (lf 8265105231896812109908) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 828739301008310280) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 8117414167024857743410) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 8117450199120411656248) (lf 1204357)) (node (lf 10773348923201055662114) (lf 8264979100320919928860) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 114912455614661) (lf 108864469721158) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 11140382728) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3020136461) (lf 3342709) (lf 120959433146436) (lf 3020136461)) (node (lf 3020251149) (lf 116553870065708) (lf 3020251149) (lf 3020251149)) (node (lf 7584096337) (lf 860290892853379092) (lf 7584096337) (lf 7584096337)) (node (lf 13724936101522781798484) (lf 6936741460621285212172) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237015) (lf 138549404860480) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 102262098051118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 860290895269298232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224653533) (lf 8117504222524730900500) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521223348365) (lf 756688303235072024) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091067) (lf 116555749425216) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095471648) (lf 129755928846410) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195157) (lf 114360350015526) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 15839199288) (lf 1409392645)) (node (lf 819747502366670982) (lf 8043735265026314502172) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 129207314800843) (lf 108864469516296) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 129754989035528) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3383707) (lf 120959567364166) (lf 13892706439)) (node (lf 4362461229) (lf 102258876825644) (lf 4362461229) (lf 4362461229)) (node (lf 50033618231379) (lf 765702102982148132) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 8560136003903971360780) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 1117015865977405536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 116555749425198) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 936852082962071612) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 8560054952304818077732) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 83567179055128) (lf 778273) (lf 778273)) (node (lf 614467) (lf 8043735289215570313288) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1044950575089516626) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 7231970447087142141994) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 1062960575350915132) (lf 11208351879)) (node (lf 2751766537) (lf 819747494782402600) (lf 2751766537) (lf 2751766537)) (node (lf 6241689613) (lf 860268902083624972) (lf 6241689613) (lf 6241689613)) (node (lf 7584211051) (lf 990902974870536200) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570207763) (lf 107212853608476) (lf 120960238452816) (lf 5570207763)) (node (lf 1466419) (lf 136347495432236) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 129755191214116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315186360) (lf 129751768268812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269787) (lf 1116971880478507024) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 1116992771199598646) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 936856481008582724) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 111061680865316) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 927825093638864920) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 963883577471844430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 1826932) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 1062963872677888042) (lf 3260715) (lf 3260715)))) (node (node (node (lf 5033517067) (lf 3424615) (lf 7748524331441874059332) (lf 5033517067)) (node (lf 127555698237606) (lf 837761893963087912) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092566125297806) (lf 945832893937762316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 81373255860236) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046450943836164) (lf 10939662380) (lf 1933428) (lf 10182981046450943836164)) (node (lf 12685041829) (lf 117655261069356) (lf 12685041829) (lf 12685041829)) (node (lf 121510330671253) (lf 11409285162) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 828743703081713684) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 9150512881256066826256) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 9150539925943575281722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520860) (lf 13288333382) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 1062942981688213542) (lf 3162371) (lf 3162371))) (node (node (lf 10805813401) (lf 1008892084880769052) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 981901274516242516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118569510) (lf 9395339272) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3506491) (lf 108863597101106) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1062958376059191352) (lf 1204359)) (node (lf 11342749829) (lf 900805692213428252) (lf 11342749829) (lf 11342749829)) (node (lf 114362699792580) (lf 105012755791880) (lf 114362699792580) (lf 114362699792580)) (node (lf 136904835670185) (lf 909820588183601160) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 702640716170477700) (lf 3424633) (lf 8560280149878373056580) (lf 702640716170477700)) (node (lf 4094009381) (lf 7516569644) (lf 4094009381) (lf 4094009381)) (node (lf 62128917192721) (lf 909832138022010900) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 8560054939110678544396) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 1008919577168183374) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669479) (lf 117653516058670) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 945860937456959544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910172) (lf 945837293393559572) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 103914386137229) (lf 83565971079192) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 117655261069376) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 13960208464) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326229) (lf 127554489745446) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 1062977067757142072) (lf 4630814725)) (node (lf 1035927981061849222) (lf 9298113862040845713436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 122609640030216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 936856480001851400) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957261) (lf 3539327) (lf 1062970471626801222) (lf 5435957261)) (node (lf 7583686697) (lf 981886979388424236) (lf 7583686697) (lf 7583686697)) (node (lf 102158438020455122562727954) (lf 909832139095752740) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393785) (lf 1062957273594757132) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 18143619751945) (lf 684626312492679184) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023593) (lf 1135026961187029038) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 12819333180) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 101166076067876) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 819738702581776408) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 8265123239698251857992) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 115461539659858) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 103365502009386) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 1062963873885847612) (lf 13356032135)) (node (lf 3825541129) (lf 927833887449907240) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 860280996711710732) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 990906273405468680) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403094675) (lf 107213658521640) (lf 1062977069367754832) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 109958679560236) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995624981) (lf 14966636582) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200363192) (lf 7748380189865518874644) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 6107389979) (lf 79172353769488) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 954863184077553718) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 13154115652) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067553) (lf 8117504231320823922724) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 1116976278525575192) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768226848834) (lf 981897975981359182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906709733) (lf 129757339156572) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 11409457194) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13624254603) (lf 3309929) (lf 891820486144081988) (lf 13624254603)) (node (lf 32438747488267) (lf 92366493450280) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436465225) (lf 990896930777956364) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 6936714439023520940044) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 13086752814) (lf 10537312403) (lf 10537312403)) (node (lf 12685090965) (lf 119854284357676) (lf 12685090965) (lf 12685090965)) (node (lf 990909030104334484) (lf 129755191263274) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298289549712696230074) (lf 8560136008302017871892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 8265105194513416765456) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 1135009369001164858) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 129755660206143) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 7305757421183091310630) (lf 3260675) (lf 3260675))) (node (node (lf 15100813465) (lf 837755296490569756) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 981902374027870294) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 846758097832804360) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 11946328114) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 103366441533496) (lf 90119)) (node (lf 417827) (lf 819740898383806492) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 1008926170815397978) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 9932275720) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3457393) (lf 114362363281476) (lf 13624500363)) (node (lf 129205167022219) (lf 1116985074618597416) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434569) (lf 105012756643852) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329415253) (lf 8117306059743079727116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268876933) (lf 102265520652346) (lf 10268876933) (lf 10268876933)) (node (lf 103366442500244) (lf 138546787516460) (lf 103366442500244) (lf 103366442500244)) (node (lf 135804116164807) (lf 945860937054306354) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619420) (lf 7748515297854340235284) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736280076) (lf 981863891120898064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 981897974504865856) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 945866978798223434) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 7748515307749944885286) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3457357) (lf 114361557975096) (lf 1597587)) (node (lf 30239724199943) (lf 85769423683612) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 105014769303560) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 11945787400) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171471) (lf 3219847) (lf 129755526365252) (lf 1171471)) (node (lf 3154468903) (lf 900819985864507436) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751240) (lf 945837291984273428) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130791) (lf 7305739392490930634764) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 1008923975214694486) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 138546787123246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 129755191377976) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060608667254972) (lf 1062970468271357972) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8117288054694580748428) (lf 927825091356885016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 1135030259721961536) (lf 1564859) (lf 1564859)) (node (lf 1153045214564843680) (lf 129756331376703) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375389) (lf 1062947380003225642) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 8117450201319434911804) (lf 13221666949)) (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436432397) (lf 127556167467016) (lf 5436432397) (lf 5436432397)) (node (lf 138554371817700) (lf 129755525971976) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936836693155233932) (lf 1008895936393117712) (lf 115462277578826) (lf 936836693155233932)) (node (lf 7583670313) (lf 109955995140140) (lf 7583670313) (lf 7583670313)) (node (lf 120410819158163) (lf 12819136548) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259515448) (lf 1062963870664622092) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598984) (lf 756683905188560912) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11511308769138242289688) (lf 7822257256844736544822) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725718605853) (lf 129755191410748) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 107763145932836) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 954846689523925016) (lf 1319055) (lf 1319055)) (node (lf 125908377215173) (lf 1117002666804641864) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 15570108511) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 1062957275608023082) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 12617416764) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 1134999473395957800) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967755) (lf 882810539720867852) (lf 131405666967755) (lf 131405666967755)) (node (lf 8657969257) (lf 14764703752) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013756563) (lf 4496818220) (lf 990907374527807570) (lf 12013756563)) (node (lf 16308986035) (lf 1117005965339246636) (lf 16308986035) (lf 16308986035)) (node (lf 51132995510293) (lf 882810541734133802) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 8117333085738890510356) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 8043681215233716191248) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 927843783054721082) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 129755526979652) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 15839035428) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 819740897712635932) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 9298167932724164952142) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369543845) (lf 15839518836) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 101167015591986) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 7453367412465659838520) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 7379535384781250838556) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1117015860944175200) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 11006148616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3020005387) (lf 3195253) (lf 115461874925636) (lf 3020005387)) (node (lf 1053944578863022218) (lf 4295344172) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510223433) (lf 765693306889125908) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187077582389332) (lf 6936723446222775697420) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295474325) (lf 123156241842240) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 100063074762798) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1044940128856637490) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180253) (lf 882786898610257940) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 8043483061248158040088) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 1135020364117164096) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695248) (lf 990902975072010314) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326217) (lf 7674737338654227218470) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 115461069619256) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 8043708243428550230044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181393995) (lf 105015977410568) (lf 7181393995) (lf 7181393995)) (node (lf 8255266859) (lf 936852081955274760) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731956871) (lf 3506557) (lf 8560226107782356140102) (lf 9731956871)) (node (lf 25841409253391) (lf 100063074762796) (lf 25841409253391) (lf 25841409253391)) (node (lf 1008921229322158224) (lf 1044940126843371540) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880247) (lf 1062950676524892172) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 123156241973344) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 113257214492718) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 891817742196850748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 6936741473815424745508) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615890572) (lf 1116976278525018136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 8043708267617806041160) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 14093639762) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 101166478721066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 7674755365147364638780) (lf 2617319431)) (node (lf 57728185999399) (lf 9298167905236374257692) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241787973) (lf 15839518728) (lf 6241787973) (lf 6241787973)) (node (lf 138554371817700) (lf 1044943972181000200) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114359947894924) (lf 954870333587488792) (lf 1062977068965101642) (lf 114359947894924)) (node (lf 7583834153) (lf 119852807749676) (lf 7583834153) (lf 7583834153)) (node (lf 8043744303020015894674) (lf 990882084351082532) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775456441) (lf 8560280119092047478796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165338640532) (lf 927820693310373904) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107875993) (lf 963870381587300406) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 122608163913788) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 882795694703280164) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 9150485864056349065240) (lf 1269903) (lf 1269903)) (node (lf 954873085387358340) (lf 954876378217087054) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 1933535) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 1062960574142955562) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885787659) (lf 3195235) (lf 1062977068025577532) (lf 2885787659)) (node (lf 1044936279962468516) (lf 819747495453573160) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 113813078204559) (lf 909804096918732812) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986913395) (lf 129757136781320) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 113260637044780) (lf 14764900444) (lf 1220629)) (node (lf 12685090995) (lf 1117009263874179116) (lf 12685090995) (lf 12685090995)) (node (lf 121510330785989) (lf 945860936517435434) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599003) (lf 101165002326036) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 7896134284241535614992) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 1116994970222854202) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 909835989198389318) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050849) (lf 1044925281288912932) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830169) (lf 927827290380140572) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 963886876006727764) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 846753699786227720) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 8560136024794692288562) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1062957276547547192) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 837755300114546716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 115461539487826) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 129753512460296) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 127556503011396) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 117653515911212) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223377) (lf 882810540257738772) (lf 6510223377) (lf 6510223377)) (node (lf 13724936103172250566740) (lf 7305676342096147333132) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1677910035) (lf 981894680869027912) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957927) (lf 109955995140142) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 882810542673657912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 1062963871201493012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506840682645) (lf 6715371531134182948888) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021021) (lf 1117009263874179136) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 129757339009098) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227925) (lf 1062963872409452582) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 12348981304) (lf 2483134469)) (node (lf 1035927981128999074) (lf 8265096193911231774748) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 120410416439435) (lf 111063492804616) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 103361878130696) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3408255) (lf 127556637229126) (lf 1187857)) (node (lf 3154485265) (lf 900822184887795756) (lf 3154485265) (lf 3154485265)) (node (lf 63227757764691) (lf 846766896274964516) (lf 63227757764691) (lf 63227757764691)) (node (lf 9150697582724241866934) (lf 1062952875548180492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 136352529055856) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 1008923970718318638) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 945860937725395004) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 1062942981553995812) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221207) (lf 83570400280600) (lf 221207) (lf 221207)) (node (lf 680003) (lf 8043744296414825070664) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1044950569250971730) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 7305757423382114566186) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 114361826410556) (lf 13355835527)) (node (lf 7046766629) (lf 837761893560320040) (lf 7046766629) (lf 7046766629)) (node (lf 1495245659191197764) (lf 666609717040283660) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7584211047) (lf 1044946171204288520) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 92369915838504) (lf 127557308317776) (lf 3422740499)) (node (lf 32439284424723) (lf 138546787123244) (lf 32439284424723) (lf 32439284424723)) (node (lf 1744981) (lf 105014367256612) (lf 1744981) (lf 1744981)) (node (lf 140754200477880) (lf 1062939681945321492) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3959660571) (lf 819734300642885648) (lf 3959660571) (lf 3959660571)) (node (lf 16711622809) (lf 1135007169977516086) (lf 16711622809) (lf 16711622809)) (node (lf 6241820701) (lf 1004417079266902084) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 8117477209723059650596) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 7896161310237346398232) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1044956066809110620) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 120957688315946) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597722763) (lf 3178857) (lf 108864805060676) (lf 9597722763)) (node (lf 127555698237604) (lf 7822257249148155150376) (lf 127555698237604) (lf 127555698237604)) (node (lf 8781650092566125265038) (lf 12818939916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 1062930885315297292) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187332) (lf 13087146028) (lf 129757136978012) (lf 10182981046451145187332)) (node (lf 12685041813) (lf 1117010363385823276) (lf 12685041813) (lf 12685041813)) (node (lf 120960574963908) (lf 14966669354) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846250203) (lf 7231970434992514236436) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 9298086833846011674640) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 9298113878533520130106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763703452) (lf 14966898758) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3187075) (lf 101166210285606) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 85769423519772) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 9298167936022699835476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 129751767416840) (lf 16040927463) (lf 16040927463)) (node (lf 3178813) (lf 114361155321906) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 111063023042616) (lf 1597575)) (node (lf 15369314469) (lf 927827290380304412) (lf 15369314469) (lf 15369314469)) (node (lf 1044949476249747652) (lf 76972189384712) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 11408850952) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79174300680324) (lf 3449251) (lf 1062970471492583492) (lf 79174300680324)) (node (lf 3020201997) (lf 136347495284780) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461298454544) (lf 909808494965243924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 1062942979943383052) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 1008919579315667022) (lf 5838659603) (lf 5838659603)) (node (lf 100617327796375) (lf 119852807749678) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 12819300408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910140) (lf 120956211920916) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 121506572181645) (lf 819738698689380376) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 1117010363385823296) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 13959422032) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375385) (lf 15839051814) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 129754721058872) (lf 10000375941)) (node (lf 1384489) (lf 8043744272225569259548) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 1564680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 945863679390810120) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957257) (lf 89619861700624) (lf 1062977068696666182) (lf 5435957257)) (node (lf 4362461201) (lf 1008908577555300396) (lf 4362461201) (lf 4362461201)) (node (lf 120410953392339) (lf 909817291058266148) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926621122665) (lf 108861046964236) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31338296188949) (lf 7895891089861657165840) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524816023577) (lf 123152819290158) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241869909) (lf 12617244732) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 1062950678135504932) (lf 2105567) (lf 2105567))) (node (node (lf 778263) (lf 9150404799263056248856) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 981894677446475848) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 14765514844) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 8560136020396645777450) (lf 3227941) (lf 3227941)))) (node (node (node (lf 891803995751956615) (lf 3375457) (lf 936852084371357756) (lf 891803995751956615)) (node (lf 7046897705) (lf 981877083783659560) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139655) (lf 765688908842614796) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 1044949469739221000) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 107213658914856) (lf 129756331671632) (lf 12013707411)) (node (lf 12550856883) (lf 1117002666804314156) (lf 12550856883) (lf 12550856883)) (node (lf 64327135158341) (lf 860285396771553322) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 747678909788897300) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 819734301314039824) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 963870383332311094) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 14966882372) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 1062963872275234852) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 9298275989428408090648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98530627489893313900199942) (lf 9150566958536455831630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 120959097798748) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 1062970469747753002) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11476787339) (lf 3342697) (lf 111063828348996) (lf 11476787339)) (node (lf 58827831894059) (lf 1116985074618204200) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223439) (lf 1044940126306500620) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 7231862344203410636812) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670547) (lf 109964249595950) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416491669) (lf 123152819290156) (lf 12416491669) (lf 12416491669)) (node (lf 120960574849172) (lf 105014769909802) (lf 120960574849172) (lf 120960574849172)) (node (lf 2072701) (lf 1062952876085051412) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 963849492611383312) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 109958679560256) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 129755661197382) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 7674692302657953431590) (lf 3285391) (lf 3285391))) (node (node (lf 15100813457) (lf 85766202310684) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 1008923971792142422) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 882786895388639240) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 7231970454783723536440) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 8117414170323392626744) (lf 155655)) (node (lf 1351843) (lf 9150404801462079504412) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 9150593986731289870426) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 129752304353288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 8117504248913009967172) (lf 7453250302387237781643)) (node (lf 102266058326154) (lf 1134999473396514856) (lf 102266058326154) (lf 102266058326154)) (node (lf 62128917192783) (lf 860277698713649172) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867109) (lf 8560027917512914272268) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295441557) (lf 1008908582051905594) (lf 14295441557) (lf 14295441557)) (node (lf 101167016476820) (lf 1135043453861691436) (lf 101167016476820) (lf 101167016476820)) (node (lf 118211661586583) (lf 12819251250) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 107762072190996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663780156267462668) (lf 702645107706527768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221912093) (lf 1008919572671742016) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 13557555274) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 107763280150566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 8117504242315940200504) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1116978477548437532) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 105015306240008) (lf 6107553867) (lf 6107553867)) (node (lf 1117020815994978472) (lf 846777889042399240) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5301739535) (lf 3375485) (lf 111063962566726) (lf 5301739535)) (node (lf 3154468879) (lf 954863182198259756) (lf 3154468879) (lf 3154468879)) (node (lf 1008921229322158224) (lf 12819005460) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130775) (lf 7453313345080875483148) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 117658683834454) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 109958679560238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 129757338861624) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 990873289667346452) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939732) (lf 954846689523761176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 136347495825472) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 129756331499600) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 6936804527508742930474) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 1062957276815982652) (lf 13221798021)) (node (lf 2751782921) (lf 9298140883638609985564) (lf 2751782921) (lf 2751782921)) (node (lf 6241738821) (lf 127550328922120) (lf 6241738821) (lf 6241738821)) (node (lf 138554371817700) (lf 107759924707336) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114358941237388) (lf 89619862257680) (lf 120959835799626) (lf 114358941237388)) (node (lf 4362444817) (lf 113254932676652) (lf 4362444817) (lf 4362444817)) (node (lf 133605361377491) (lf 11006631972) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872496543863466164280) (lf 120955675049996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828750302635278484) (lf 79167924568080) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416639145) (lf 9297996782744185028662) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 129754989322300) (lf 6510321749) (lf 6510321749)) (node (lf 2056383) (lf 8117450188125295378468) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 1008889885857677336) (lf 1564833) (lf 1564833)) (node (lf 117111478853765) (lf 7896161339924160348238) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 15571083368) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 882798993238163498) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 8560280145480326545468) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 92363272077352) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 882782499154460684) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584161873) (lf 15570108424) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161240211) (lf 13086752812) (lf 129756465889362) (lf 14161240211)) (node (lf 102816619585683) (lf 1135020364117164076) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 891817740988891178) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 1062942980480253972) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 8265042144118633463824) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 954865381221597242) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218709) (lf 129755526193220) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969217) (lf 11006804004) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 837755296490553372) (lf 6509830173) (lf 6509830173)) (node (lf 113812943986823) (lf 1117005965339525198) (lf 113812943986823) (lf 113812943986823)) (node (lf 1062977070777794724) (lf 738667307118723080) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3359031) (lf 7305757427780161077298) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 7674728341350577111096) (lf 1106053)) (node (lf 1351717) (lf 7600896313666168111132) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1135030259722092640) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 129753378226184) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1946296333) (lf 3277173) (lf 8117513256112264724548) (lf 1946296333)) (node (lf 3020251173) (lf 109955994992684) (lf 3020251173) (lf 3020251173)) (node (lf 7583965257) (lf 860285395295158292) (lf 7583965257) (lf 7583965257)) (node (lf 13724936103172250681428) (lf 1062940780920094732) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14295408773) (lf 10939662400) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 102258876825646) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 129755191328818) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067180221) (lf 108861583835156) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 8264843990133075312664) (lf 103914386186381) (lf 103914386186381)) (node (lf 11658900736126696767532) (lf 963886874261880896) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 12986944728738600452128) (lf 1044946171204460618) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244301) (lf 108862791794726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 120958627840056) (lf 2483101701)) (node (lf 100616656707719) (lf 8265069172313467502620) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181262859) (lf 122608163454984) (lf 7181262859) (lf 7181262859)) (node (lf 7181262891) (lf 12616957960) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3539325) (lf 1062963874556936262) (lf 13892722831)) (node (lf 91277957943849737030778894) (lf 1116992771199516716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329702032) (lf 1044916484390510612) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781975) (lf 7231970430594467725324) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 123158389456992) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558553) (lf 1117005965339246638) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1004411581171810364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 7305676355290286866468) (lf 1007711) (lf 1007711))) (node (node (lf 270363) (lf 1134990677302935576) (lf 270363) (lf 270363)) (node (lf 565315) (lf 8265069196502723313736) (lf 565315) (lf 565315)) (node (lf 942183) (lf 14966997074) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 8117396148228301717546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 111063291478076) (lf 4764803079)) (node (lf 57727112241161) (lf 1134992876326748188) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436383245) (lf 12818743304) (lf 5436383245) (lf 5436383245)) (node (lf 16913375460) (lf 129755660206088) (lf 16913375460) (lf 16913375460))) (node (node (lf 1204243) (lf 89620667170844) (lf 129755929018442) (lf 1204243)) (node (lf 7583834129) (lf 123151745286188) (lf 7583834129) (lf 7583834129)) (node (lf 8929188018558074372242) (lf 1044940127917113380) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303956185273) (lf 1062970467734487052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808427158) (lf 1008885487811002384) (lf 101165808427158) (lf 101165808427158)) (node (lf 136901614297257) (lf 981884780365217846) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321693) (lf 891820491177246788) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 108862657576996) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 8043708241229526974488) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 8043744299713359953998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 1564788) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 909820591002435626) (lf 3195179) (lf 3195179)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 129754989494332) (lf 5033271307)) (node (lf 127554691580068) (lf 9150404808059149271080) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125297862) (lf 1004417075508805644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255348851) (lf 129757942185992) (lf 8255348851) (lf 8255348851))) (node (node (lf 46731190542357) (lf 119857706909740) (lf 15839592552) (lf 46731190542357)) (node (lf 12416606373) (lf 1135023662652096556) (lf 12416606373) (lf 12416606373)) (node (lf 121510330785941) (lf 11409023018) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 8117396136133673811988) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 8043708236831480463376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 1135009369000771642) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520916) (lf 945864786217418822) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018081) (lf 129753378881572) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830161) (lf 954848888547016732) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 9298122900026426048596) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927719) (lf 882782497342062600) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 1062952878098317362) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 882806689819557944) (lf 1597573)) (node (lf 10773348921001831055364) (lf 9150422815860589019164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035271) (lf 1564767) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 846770192460890120) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321394720907) (lf 3375481) (lf 15839297604) (lf 86321394720907)) (node (lf 24741897609229) (lf 119852807602220) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 882786897200971796) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 93467883945996) (lf 2023543) (lf 2023543))) (node (node (lf 1677910023) (lf 1008916278633300040) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669491) (lf 113254932676654) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 891817741928415288) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 115458653700116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914654638221) (lf 756688304577249304) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091037) (lf 1135023662652096576) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 111063493148746) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 945847188998209574) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 1062970470687277112) (lf 2483200005)) (node (lf 1035920284480454790) (lf 954848890426392604) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 129207314768011) (lf 115461539381256) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 891820483057057800) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957193) (lf 3441023) (lf 15839313990) (lf 1140957193)) (node (lf 7583686701) (lf 927843783054671916) (lf 7583686701) (lf 7583686701)) (node (lf 102158438020456222141603906) (lf 882810541331480612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 107761535320076) (lf 2039929) (lf 2039929))) (node (node (lf 31337759301653) (lf 138551552344176) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136281) (lf 117655261069358) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 1004418178241675324) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 97867541135396) (lf 2105595) (lf 2105595))) (node (node (lf 221199) (lf 819738699360550936) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 8265105225299742343240) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 129756466503762) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 7453331375972059414570) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 8117504244514963456060) (lf 11208417415)) (node (lf 31338833158153) (lf 92363272060968) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495245659191197708) (lf 860277698176778252) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7584211023) (lf 129755928674312) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 107213658357800) (lf 15839395920) (lf 5570453523)) (node (lf 11289920815357227327522) (lf 954873077803057196) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51132995625029) (lf 122606553301028) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708339384) (lf 6936723450620822208532) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6107144219) (lf 79169132544016) (lf 6107144219) (lf 6107144219)) (node (lf 136901614182553) (lf 9150485880549023481910) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725718556701) (lf 945863680263340100) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 1062960573740302372) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 9150539907251877609496) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 9298122896727891165262) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 129757137592412) (lf 7852564517) (lf 7852564517)) (node (lf 3506477) (lf 127554758180906) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10403029131) (lf 3211625) (lf 8117459212916736180292) (lf 10403029131)) (node (lf 1400875) (lf 837761897184313384) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 9396019212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 6272631652368769122316) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 136350381572140) (lf 129757942284392) (lf 86321931657363)) (node (lf 12013838485) (lf 1135024762163740716) (lf 12013838485) (lf 12013838485)) (node (lf 120960574963860) (lf 1044940128319766570) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846250171) (lf 7674692292762348781588) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 7896161305839299887120) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 8265105217603160948794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471708) (lf 990900782491205702) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195139) (lf 1062950678269722662) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 1116978477548273692) (lf 15100813469) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 1117009263874408532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 738671705165299720) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 115460666966066) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 8117477220718175928376) (lf 1204363)) (node (lf 1026913085091496068) (lf 954848888547180572) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127556839325892) (lf 105013292728328) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117020816129425576) (lf 990885382684229640) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 85771571798154) (lf 3506553) (lf 990899677946413124) (lf 85771571798154)) (node (lf 4094009357) (lf 138546786975788) (lf 4094009357) (lf 4094009357)) (node (lf 114912858284177) (lf 936853735786283028) (lf 114912858284177) (lf 114912858284177)) (node (lf 7986798679) (lf 1062947377989959692) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 113262784806990) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 123151745286190) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 12348809272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 127553281785876) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730837) (lf 837753097467297816) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 1008926169741606976) (lf 516155) (lf 516155)) (node (lf 1013431976714698912) (lf 14966980688) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424537) (lf 1062970469479317542) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3227987) (lf 7453367414664683094076) (lf 11074117765)) (node (lf 2751782949) (lf 8265105201110486532124) (lf 2751782949) (lf 2751782949)) (node (lf 1053962173196812426) (lf 778248) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 13153894408) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 89619861864464) (lf 129755660582982) (lf 114908697059469)) (node (lf 7583834159) (lf 102262098051116) (lf 7583834159) (lf 7583834159)) (node (lf 133605092925651) (lf 936838888822538276) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926621122617) (lf 111060070252556) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 31337759285257) (lf 684626315713904656) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 136347495825454) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398294557) (lf 14966816828) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 103365099356196) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 9297978751853001097240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 9150566955237920948296) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 14764728412) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 1062952877561446442) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 120958896275516) (lf 40133852209159)) (node (lf 7046766601) (lf 1008898681950535720) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929465358) (lf 860285394758287372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 129756331376648) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 10939121708) (lf 120960372670546) (lf 14161191059)) (node (lf 12282388627) (lf 1135017065582231596) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 860288695306485802) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 6936741465019331723284) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361547) (lf 819734304535265296) (lf 10537361547) (lf 10537361547)) (node (lf 67624059232299) (lf 1116992771199991862) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977949) (lf 1044942878508122180) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 115459727441956) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 756690502258327580) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 9298140911126400680014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 129757942186079) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 990885384295252010) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624270987) (lf 3285391) (lf 8560199085085080240196) (lf 13624270987)) (node (lf 90067113590792198824411146) (lf 1134999473396121640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965263) (lf 1044912086343999500) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 7305649320498383061004) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 10939662382) (lf 14295408787) (lf 14295408787)) (node (lf 12684927125) (lf 1117015860944044076) (lf 12684927125) (lf 12684927125)) (node (lf 1761367) (lf 882810542271004722) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 846758101591228436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51131384569877) (lf 9150548910053085855760) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 1117002666804314176) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 129755660410950) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 103365233573926) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 954848888547033116) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 9298167937122211463254) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 891794094777597960) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 7305757431078695960632) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p31102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2db61c0838716d928e651c8b7306fa2e528e5c3bd01be133a8e4c6ef06e5471e1de84cea38b178c05151c38bd6013c3088067238321ec3c5c85b0f1546fe2e586310e3946f610485fb04690dd61d28374a3770e943778374a37305840d44e9d9d6a0a4474e510d853e44328dbc5d10c2109fe101806d04fd46d68da9095080e41d28dac40d080242d28d9cea9027e39ca8d8cecf1d86111c75d51af881a17441e151ad840e098c193823aa357049c28851a98896112484e4283840601cc141480b90b6202a8d3c1c10396053a420c0d3006e13848a1913901e11e6642d8798842f175c0ff8841107621fc45187bf1116085c19f8690a34b20343cdc7f70f35468e02380a28df716f42df86faa22b181488a51a18bb617ec8bb44738b0612840578472a33f1d741d5519d8f9a1ee28cdc5df0bb63d2a8ccc0cd0f21465e8bb876b0ea546561dc85890b0e0fe2367c6cd0d9e1d4a3eec0730501033645187dc818f03340e280c6a32702bc06241519e96175c852414d829a070c0a8519181d2134a188c3a10621463e3bc8806a31b177c051518b8bbe462601f80a2a30f01ec21d518582c6057c21d51838b0e04ac013815d03b91f6645987d8a303071c0ec80c4a2ff15ec2c9818122fb217c8bdc8ab0f4d45e6093814ea2ef1bac37485ca843f18e433140a3840e087a04fc09f0022028a11bc209046d45d603d843ca22b082488a51738c7a10f421c80210de2172a8b8c1570a3d45be03d843ea2db1bc4261852ca2d7176c8b4c6350c91459e3ff886590ce21928b1c03d2262009a8adc6e702b60d8a8aac5830ad216820d6c045079d06ae0d581c10359454e27480d101e545462e98216a27b17c402883e090ef07e40a747c5842a1e1e03287818f761de645287868eeb1dd481885db20651dd62e68e2922a2454c79d81ff04b21e047ba9163202245243ba87c5042e10343dd87790f0e21dc8aa4fe5894616923c0d1630f01203e0b885170dfa15d23c0ce2922a63cec12c81ff22a2173410b915b1c5240442069151227a40741d990350b9a1f043c0880b0786112422384d509d213744078ea9205e3bb4816805b007a06747f285070222053c0fc80a2a2b738a4808840d22a244f480e83b3206a17342dc85b7101e016c8ad87c10f02202c1e184d509d21374776902d1fca133a8adce2922a63cec12c81ff22a2173410b480f9c52404420691531e7609640ff91510b9a406402791490eea203c05a80650f0e1de43dd8216a29307fc3dc8216901f38a480c804f0c12107c808840d22a244f480e83b3101e449422d845d2291455610085ed049e013411580650db70b0430746d78db61ce436b51538bc640ca8a8c031005e456c808513da27a0ebc8a8513da27a45468b19010a29b07fc10b514b833a028289ed13d205e40d48a68e29081a45444028775101e16e42da843d22a61134812513da06a452c8a68e29081a454440387790f0e20143ba883b101e16e42da91550a2e148489e902d1dda19c425d8007087a454c812844f1d5240cc01e819d0136178c05a8f3b04b201928aad14d0b7216d421f514b89d2138c26e8eed205e40b406f914aa2a317342dc85b50786138c26e9151087d453671490350b9a007c03d8ea90056458c80883af081a45341e19155229640ba8a6ce2900f63aa401580851f5a45342e6880b0f021f0481985e31e76459612c8214a2c71784819515588a6111c8aa514b8b7216dc26a84dd2295457638c864a9fcb033c3e0878110161ee43ba883b075e40d42e680dd01be3f94816867309ba12e41e184ff22b945860b880f2a2bf07fc14a8218a2bb16e42d983fb07fe0fdc80c515b8bca3cea8acc2a51f59455e12a8214a2ab407403d8ea8a2a7116c23190190bd6013c1ef5151a05e1484816477d8efa223c349514f8d6604c4193514d852e40cc2f18f3aa29740b429084d0a29312a48125147804600441e7514589c2034c07951438bae08628a0c6b30262144289fc1e7037e16443d888b310b944f628b8521205a0ed433880d3097544ee07991398f7e1e5e43f8796a26f01041e7513582361a6c0a286c922671e84433889ea25f0e8408c869d06261b243f388b3112d16962c185a49dff0eec77f43198bf6099c18c805704713bfe320808508793bce77f82f91de5000e37b83708003000c000912ea263036c06c81dca2531f74451888a8e4b44a43e247238e461cdc392512f8ce60b62896c58908e5205642d88149033228c40c512b8eea203a88fc0030002447a894c8a310e9209644388248f9b228c3e651278efa2102892c5eb07bd448e30891218ef221da88ec5dd2239447e1ae867305b51f863be87e08f8f22943e3511d876e10641e747cf8f8e22943e7511b91461f123e8c7df0c9f22543e8412b825604bc013464b8c9e16d43255119825a04a401341218246048401351178dda058c296511580b608e2889c7f11166229a888c29d051e3a72887c209050d44361498fbea217199c81d501f8386072c0d4500da01a404c224901ea01b112c229900ca213057c0b1843ea20f40842249014a20b07140e681a8a2070ffc2068e4a842b07fc10a42e9841216fc174823aa0db199c8364969a202440c5e1849512d1440e246849108f625c2880c48f092611fc5d750ff80a6015c0ee50fd80820f4a87dcecb08a643aa87cc1f10755) (ReplayFast.packedGroup 6 0x11827f2c1fb1fc948460fe85a0a3ef128c8f1c1fd0b49470e3d087fea35f07dc2d051ad82ae1b8c259851ca34317741e5519fa24e20228bfc1d3029d45ce3849171911e217a3eac7d50f6d457e436885ca2a71e0c42e47b58efe1ed28a8c5db0c3d450e0df8870a27f17548fb512f87c6144a892c75b0aa2483287cc089018d1e9e0f387a69f0b14fc8f14999a35a08da45dc57b227d212e34d884a9173101c8e148b783ce45fa2c8c7610b2122d619b912e9167160c7c248b1806246ba455c335133122a610491a0873b0e748cf484183fe21023eec62f0fb922962be917091470ec4892489d806e450a44ac5d722bd221e0ff915090cf0eec8b9485b8072454a42bc76b0e3d08460ff82108503080c1404431876610c22c9c57b0b250f6e1d883da87c30ec41f0431387420c4a116c201045908ae100822a8453080411442af87460aba109c1ff042508660ff821885b7081416d42d7840a0b5a401c39d21f10eae1ce83aa89730ed425c43dd87620f721efc3b107bd12de1da84b68a3f15f428f445f8b02117a28dc57d0a351ece40187b29003200c40047ed90061fb23d1c8030f4506fe43381be8f5b219c3d6483190ce20c23fbc86710ad1e8643387a0801b1fdc00647c38fee1f0a3c6c7f70f191f963fb87e48eff216c3bf484390b6210a442c887110920be443882e8be722742f94847913a211a426c89d1099205e44e8816911f22ac454485591562152411c8ab104521b6459886c8f0722cc3c148539166214a424c8b3109120a645988288fe322cc3f847e791661f9a43fc87f111d1fbe43f87ee906f225441b481b912a206a3edc8950fb51e3e44a878e906b229441a486b914621aa3b9c8a30ee520ee451883a8e6b22ec39a4873916a1cd2438c8b90e6921be45b873490db22c439a45f390e617ca2d8c86d0b6121ae43585b08f6f21c42d847b590de16c20dfc7b5037d1ece3db81be8f631ecc0df47838f6206fa006c78300191dfe3bf800c8ef71dec00647778eee00323b9c7730019483e02284f307a50d8e1cf836286cb0e7c1b2451d8afa1472280c57f0a01140e2bf850288c3160423044bb876a12ea906c57b0b2116362bd858c8b1f15ec2c751f3876e47ca8f3c1f123cd4636132918ca3b30e948ec4b538b062d4a8e7c743239d43f61db90fca3ab0edc8ea51ab8b0e46aa5b6c20b16d947261d291c8a3a30ef48e8519b8bba466a141c62f050546161dd9184a30f0eec8c351918cfe46428b7c3bb22dd45560fb9154a2b70e7c8ad5175877645d289ec3b1227906b61db81aca26f0edc89b516d8b0a45b2001c3a50005445e2b2911688ef162423b428784160a1a145c20b05150a261058288a4170eec87e43d1876e0f421e7c3b7079d14a62c28528879b0edc1e643d3876e0f4a1e5c3b7079510ee1dd843a88730eec21c44718b1211c2237c58908dd11d62c48474864b0e9c1924329874e0ca2265c3bd09950dde1d2837686e30e941b8436f874a0dba11cc209047108d610482348477082411d510f80fa443a269c3bd09a513361de84cc8467082411943f787720fda28ac5870a29144e2c385128a23161c2884323874e0c8a193c3a7064d0bae10682ea851b082c14643f987720fe21fac3b907e90fc61dc83f087e70ee41f9443d877610f221fc3bb087d13461de84d08a1b161c286450f8b0e143a2d0c5830b4114c62c285308a5b1614296452b8b0a14aa297c5850a5d44261dd91088b3f160c2cf459d8b0616722d1c5830b4547be1dc91eea413178c8c451cd877a47328a0c5872281453e1d3914ea40f010488e431984120c62902c0cb00a608da3d3c57b0b22217c45587a7073e055489f8185014a0224061520382864806430879f913a1e7a8ffc039078547f607991a50785214643388508fd322743f451fb80a607728fcc1f9019547de34883c31dbb202c4484ed99db23b728fac799112147ce2f083d2a3e3016c20f51ef80b618141fc51ed841a1bbc37482ea87870ebc1e151eb802e16e405151e98b82007411b51e78af61da42c84f858ace168278bc7690a9603bc4ca917d23b93b6e76d84e109ba3c1a76dcf1709d24232267c3bd099d3b6676c8edb09d23e1276cc4e109ba3b628f2c1271f1547862d980a2a31b081c2fd918d001e08e28eec1e506fa05540c1508f89c2423a425c7610afe4774259885310aa22cc455885d109647842c851e382aa15fc8ee84b310a6215445988ab0f4a212c0c191e1836214028efc7610a9626540f3886903061ebe40187aea3bb056c37384b30a39476e0fc8146a3b31bbc1b845958af616528d1c1e70a9615ec3b085910d8629b6430889b913a226a4cac57b03ce152c2c84335866a29b44cb8331132929b619e833714d90cd619f8335067626da872c5fb0c3d427e2f291a29f2f3c9c84f84df21c929be1d7803901e246941e144cf8cfe133a4ccca6f13312b061de83b709f1285e5608a27142e0dec4fb4f8b8b0e1abc1f485129dbb3b747cb84df1f15133e07484ce96db0eec32085ca95832db4569837d15810dce1d28372a3af07040e5814696a707ec2d047d58fee1f52537cb5306720cbc5374b5394fa0ccc5a951d5808e0f4a4ccc9bd13320cb44e551d396e607cc0e581a6a3a3037c26851cf8e7618c439051cd8b0a161c2654b958c0617fc3a942d9840a0b625b9c1f3028d)) (q (ReplayFast.packedGroup 6 0x341c66281ff01a2022c443914d0bae3782045c7b90f821dcc3cc808b01e5316e1d2828d18fa31a460d8c5718b6101c027843d110e116c3dc912b114502469a783a5074e47541e983cb001e00440098029008a0104119823b047a16f42df85e90c2a0a3463a874d03aa144c8e383a5074e0bac6b883b1012232b460f8c871916323c65185d3009e07fc14b806d01ae4cec10a409199e20ec403680911879326e42187c081230fec662804f074a0e9c17581ff012244ac3b983e101a6034427f91c71a0902463c287b900ca024497d4c6ba69e0e943a881d9074e11e423a918123aa0f4c1e5800f0022004c0148045008208cc11d823d0b7a16fc30a828d087a0bac62d8445193635b46748c351976340c1d88203052e01b402780d126764bea62dcc7d18a631a462f8c6b1836315c62d83b1040a03440278073110e4cee3bf87c0a30311e40ec8751269e11d439f81c7267601041e391810b4a25a299dc479269e0e941d383cf267a4cec9a59349237a09942fd82670476006400d843d0b8a0bac183534b879e4d2c6de84431b0d4d3e1d3934d8c0a016c11d534ba67611e499e83fb03aa0e9c3a684ed0a2247bc9a491bd04ca17ec133823b0092373c61e8ca71a3a331409f8256a69311e421053479a3a373c3608dc2a67711e499e8747039e483c278852d268a36f42288443268e4cec6355347888636429a2c3a7268710e421d93418b7a4cfe00c823aa67b1d440ec83a708ea0f941f3823aa677110c0e787470a5a361c99cc63522dd4cde3a3873f0dfa1c6c34985e109aa0f4a99ac4631dfd4cce93e821887b717ac1ed53318a4245ba437c65910dd4cbe38c81a107314cb60b88398a65705c437e8398a6531fac3d08142a64f0e9c584833713654c961cb89e8a6470e941d3932181d219fc175531f8c6a191298ecba7066e2d424e0c3a5138226cc13c89a0a6370e949865319874a285c98b810313594c5e1d3931595a60cbc557494181860a7c05b8940a6270e94931531186620cbc07891f50d214c3e1ab8876a61b01e4143530b83aa071c0a75139806e03c489c914ca6130ffc2f591b6a60f1cfc3a686d4a60b0864348930390fe1efa980c6730d214bfe39f874d0da1495e1cf86e510d91fe63f387f88cfb495c10a46798cfa19e297ec6e50e114bee01b821083c7023c0f18184a5f318dc32252f7839614c2939c0a924e5095e01782570bae019c3c0914ca5eb1dac36a52f38ede1b52978c0ab015a009a8d7c5690ede46ba977c1550dca0d8a29cc75b0a72164a976c537084e11f486152eb8d42047c18952e9871a09e493252e782361a6c28052e58ab248ea971c2d3061148ee1c2923aa5c32184431889b110a1b24398866890d316548d487ed10d14b7e88c802705be0c9a96ec2e306e54b6e00780a0a2c701e41059162a5b301e405052d783ce055c29d921fa43e4832313c1e70c4d039e19b80e6a3632ab48d4c33702321a7418950fba36246a487d907ca5ab3d9414e8ecaa5a704c428a52d183da0512967c69b0d894b3608c811b1551039e08c92be81c7039c07181dca59743247658449212d291e2a6854f0a6e291a964c4bd0a194b1e23b84a4a58b03fc01352c3a1f6424a960c54d0a9e151c51d52bf8ec248060f69200a57b003c95dc01901414ae60b0839103454ade0fb85690b3d4ad61d2816103b930360b083748fe71fcc60652b380f24ac631b828aa4f30e5493c47f388fa2f9a313c1550dce14ec1b287f30309189631285b30c4d4abe25e8510a2a715ec08d91530b294ab6026822ca55718fc14652a98dc61c223d4c7a903114a9e3f98182a54b20bc43152a18a9207b495052a38262144a950d20d22e21c1a94fc7ed0e6945ce3ad9172a53b0ef41dd852aa4b705840d3482da4b620b2419c7b310654a6e39b873b0a5e4a660e6912ca52f22bc0c247f38f5a1fca91dc1550dca48ec0c25295873e1fc43c1836302260b4c1935293839a14ba948d1210b614a3e3048272a51b01048f9528ba2e24832944c1cd01954a1e30083f6a50b05b41b9528383fa1db42d25281830a49fe3d687fea4fb495c1e152318eda48c2910c84910ba16528c1c76d2441045e04c9182822b045c08a82d90fc21dea0afc15d02be009a93dc22104e520ae42a882aa4f305848dd52778d561d4a93ac42724e7197422f46798cf21d4a938c7ff10ca1652937c6f706e949b60f9814ea4d71bb42ae8720a4d305541be8184a4cf15443ad8592a4cb05543728364a4c718dc14452618e12497e44787faa4bb040407b8026a4b7213428152018b2a48040a2525980820f3292bc7c3101949560fc924303a6051a929c55d0b41494637384270a3d470e1d591c30289493e88c8328a49b02a4230524b8df214c2924c0ef0285491e1eb92458d42047c281524383f2030a920c125064d48fe05680caa47b02a43c152258eb215640ab86e3084e1c24912851e8f531ea43cf8142a4771c24457c7af115d48e60ad86e706c948de1f285caa2e745cc2c952358bf608da919c5e1079548c60fb856b0b4548be0fb85a4a45b058c297508389c2420a915c60507ed48a60e680c4a44f055c2a286e30a3d48963fb88ac90b303bc0c147a38f462162911c1e70b2548862b591aea43f45f40c2521da2ce164a90dc125029548660aa8184a42f01ec05052158dda14ba909c65707ae) (ReplayFast.packedGroup 6 0x2d404e8019047616cc2de86491a4921f69a7933d04fa08cc13184b50f6200c41d7823d03d20e941d3882f19ce080c43e806700d2012405a80b7047631a42df85e9013a007c03d8d8105d635b43608d010c5e46dc339929090fb1cfc3a6813f19321b4c6c086c105fe4c5c1488d2c905f1cfc3a6804f1af201943698135074e20bc98b884f866e0cf4551482f858e0ad49938b228f63086c11943e19a2e31840278ce884670e9c119800f07c112d6615873f074e1d343698c4f1a1a12d4007821b046512d625a81e9184a4bec9a7933d07c208f48db887b10160f0c2748c1f05fe30b41489318896b07a461292fb269e4cf40148039183e0f8411e91b710ea033417b82ff184e447c61643e1874e478411a427d8f1a21f413e803100724bec60f82fd1856343412e91b684fb07a49a7882f0f6208f4131878d101a0f0c1d2873f0e9a1b4c13e88a307c2360436084e309d235dc64c82ff033a285c69643e18f1a20341e188a309aa21f43c2912b075e17ac98486c11a1a33f4027820307c2213c27f8c130c9218bc03985c510d61dcc25a80cf1975228e43e83af1a52345c66f8d250bd64c2410186830f6e18a4324427d90fa0ebc1d281d9038e030c4518d291856345c66f8c610bd64c241018293016e1a0c4a4894704fa1eda451c1d9038e030c4518449109e304c6c08c3319ce1b0414980b712a5304e98486c122d2365a417c3a7105d213e6f1884f1af9228e6348c85109f1b04984482f8b66087411a47b1874e08cc00780a283d30e941d3828926820a1a0ddc1bb1abe17546f041bb8ba2173c6b44091811602440dd85d30ba232da0ddcd5f0bb2333a048c0911b8504763f487b081ab16f4322409199b2022c66281ff194604740dd83af007602448a687b90f821eec89580cd0f16202c8908c3d081a22c426a84e909c613740f488a3236e183c35c86bd0d0621ac32980d5009e35e41ef83e100ca11fc21480a725ce117c3f6c82f109d03561958cd9269e0e6c60993131932339c17882fb0c5a3404696873506ba1fb416d82d701aa0c4a451d34f074e17a42f58235047632646bb8351001e012400d811100ca02dc0ce8c6883d310349a783a703d217a42f5823b1a2e32646bb8d6f001e012400d8257264604d4181819f022107a62069347236d024601d83af03fe0e941d3823d04b208cc11a809125f6003c00c85b30b7a309c1468673184a07a43dc912b10d618bc45141e9874a0a346128895043230b414b864d18360e5c050411d99b2022c08e93531ab104760458cc503d2047443e87c3229a00ec6b44d0f99ca0a5469541e984b2313a08ec11d0377022c6ac411d99b24d3c6c08cc5007645343e0880b07861ee489583af03fe17ac687860f03d2137c6c8832b023a013c627411d8ebe0f7c1f0865708fe1a6c967889f10a220c428081bb023a117c215877e9b2333640458ca3074e4d846c841e9998a343c2f5803b229a1f043c587b9225607a462753618b664d7e2de8648a6bb0e941d3935b81ba0baa0f4c75f009e35e403283e1026a07a41609359067a4c9a9acc11b259e44ce8998142a68b0b3c1608b18a2931c0c3494dd78c6a45d26c8c2750469343e01d8d0f229935e602780669a1b313c3608c2a99d302dc0324ca39aca378c6868ca31b86334c6748c489a1f1eec890930899d300ec1ff85eb0ce608141d7804f04b24524674912b10d60f0c1ef84e309ba116c2148dd71b6e364429093449a1b378c9a78d0f1af2333c686803b264602446d9823d09ba45343e0880b078610046224d0fa69e35f41ff8d0f2646024411e8cd31b6e00ec26e9357a4fa4532048c3a5074e08cc11a801b01214d56027813f00cd4d4e9a7933ca6a31f043cc80f1027e31129a5c07905194d26890860ea67b0ffc6b848a3a69e0e9c1198235009200642de8c33186a10f41ff845b11454bee9a785eb186546062de823a99d300bc6745149805e1ee44434d05874a340e3208085051933a6635880c9977471c6dd408b99b24d3c04585cd0bca17742f083a70b6608d411e823b074a16d400c85b700360bac62480491b8635c41d2828d19e23314203802f1b9e080c2f583b11976221c3dc912b10d6228c317845b087a364265dc6731a0d323e00783d298d71f0c443468d80260f4a254c773229102462df82ea8117336439f83a70e9a31ac048808b079e366c20c8c8f0d1a12a436c88ab1a391a3666c8cbb187a31ac048808b079e366c20c868d194e00b4027823d07f6370c6e785eb19d2173c43e86110c1e4d1c1318cc5110e1f043c5806505960b041678a8c99d300b411e878d0f86019c09f8d1d04c6221c6624813a24e204a65dccd919474d3c6b8468d98d6024404583cf07f613549a7920f09e230f46b881c70e7e16840e787470a5a1d34368823d1b86373c6de8dab0bd6173c338868d268e098c17d8cc51a7600bc44387030efa1efa346c5cf0c2221e443f868d0a9a15046034c9f805e221a647c1d5038e041c0a447818f020852254c73f074e1d342544c7d86c60a0a62dc581015206fa254c6d106b1022e9a783a5074e003c0088013005201140238041078e08cc11d823d0b7a16fc2f485fb05d6316c6b883a5051a022c6568c9f183e321c64585d3080e013c14b82150f721f04895878b07be019422d80b50951022e61e83b1074a0e9c175804f09aa))) (q (q (ReplayFast.packedGroup 6 0x137c274882e823b007c009809c81eb00ec991811d037e04ec8a687c10f32027c0b8914501ea346c09f8c3682eb006404e413b837e00ec107808b04420e941d384b5229a1f043cc880b01e60f0c0b883fb026a0bac2df85b710f904d6009801f013504766e7832b00764c8c169808b074a0e6c1d388a50b5e19ac338866d05d6305406782ed1a6a04d411e914d186e1ee43e0804d22361e64116822b01e203cc08c8311055204ec0ba811c826b00ec04583a706b204d407887970f7e30dc121914c914b0cac01d932301160e9c4528359026a0bb411f83a5229a25243e087bf1a6a1e6443f80f50d260e141c58a72914b0cac01d9323047a45344a487c1186e202c1e183fb080235bc2fc88871b6d0cd60338ca7114a3564045803b016a09048a687c10f160cd461e4953803e02821b1c337067a0d8c1c28b4286c74c8c16983a5074e0cdc19e8b431696055427d8533030a1e943f8836325de19bc34948a59ab2019c1f081bf114925268a687b91076034c45186710afe12e2452cca7264600ec6e78c171b56228e038914c910f176c30e41bf847e022a038c67109c2034c1da808b04020e6c3dc87c10f7e20ec3cc887f097212ec8a280f10d221a4c34d811b0dc615140ab81e10eae1b2489a889f009a1fdc0df877300e2147a19ac04d027e018a033c3e126ba171417882f500ce319468a8d2b066a339414a833519ca34ac045887b854a10b61d48a8c80cf022c01d806711261f0c1a2c23f2299019e0338c74866b0e949a54067807a00ec17a82f126ba16dc33585bf01ba4c8c19a914d00ce1efc3f7842d10f6135444384dd09c634d41a28db0910f21ec26a803b066a45343df87ef007a36ec6a584d71bba0d160ce8111026a0ea41a2487b80760cd48a687c110161cfc3a683c30d22378436a88a2885b0bc49ae866b1a5210b43484335811609041218c2a80cf1adc01d83a705ea0bc49ae85b70cd616fc1079323011608848a687c10f16202c19a88a3078610b443d804d00ce04d413588aa866b022c11083a5074e36cc6f08d231a8209c426e8693066a221c083837f14e9228e0458221041e0fec43e4887874e0cd40838a7890fb09ac311487b986e1374627442d85e24c8c69484dd1a350f86991808b048a17b41f0803b085a4d7433582f1110e1ee43e087bf0f76446c3c5887f224221ec026840d0db7019436d822a90f730dc6278d0d09ba1a423d1c6c10d2110b665383e100760ebc04585ed048a4c8c10088870f721f043df8799101621fc43d84e9116236ac41d80d30ce24514078886b097212ec348869303c2046c21686e30a86229436087a3028921ee01d808b048a221c9918dab0f82202c1d784df1162313a1f0cc65011609141f08887042600dc64a931b05ea343a1f0cc310f72446c632808b0bda0914026822b1aca0b1c1528ce4858f0e9431b934a84af0ad41638b2083770b0416789b281230cbc544408b99b20e9c0458091237a099412b81bb1ab20f8401d803118410f861d391bd04ca33542ec83a7237a08f48a687c110161e2c1d385fb047601248de823d269e21ec61e83e100cd21ee61e8135074e17ec11d801b0092003c8de823d04ce09949a78d81080201941e180b709aa3214088819d0336377418184d7105d09f65a4833716fd06ee12b81bb04fa356225ac0d3105d09f61d391bd04ce17ec11d80190092003c11e8265269e09f4653803b0bb245343e087990f1612d443e80f101ea03440698171105e21ec61344b589be20bc25a887d827e30f2417d3231b7512d601d85d9229a1f043c584e5105e30f425a887b03420c0243dc4b500c602d404d482f9aee310c2008d7884fb0e9c8de82651989095e0dd83a70bf608ec00c8049001e46f411e8265269e095c13e85d5105e32e46108c87080200c409f84e91af2463c1e1482f905e30f409f8ca6905f175401d914d0f821e2c3cc882f016a018c60f84e901e203440698c27264630da417c5d5007645343e0878b0f3230f403384b50802026c64c817109d203d213eccb7186232542eb802f027e45343e0878b00c602d405b809d18c9095e0dd8d59074e17ec11d801b0032012400791bd047a099c132934f0baa09f441784d509c613746658c431aee36c401d84012646453412b87c1026a1e2c0888065060602dc0cd8c7a905f1754417803110f60f0c3ea880d016a1f0c04e914d016e315a43dc4011aee111c6b6916b1af920be6218447186a45ac62447b18bb6192213ec5d5074e17ec11d801b0032012400791bd047a099c132934f04fa1ec40ce809b016a30f41f087d580621f523d8c5d50f6232e46108c570062100405b87d58786463c03247b18baa00ec8a687c110160f0c61e83e1880235c213ec5d509aa13741f0827d033e1f5401d914d0f821e2c41787b1186d20be181932318e235bc05b840100c912d625a80668fab33043d8d323060509f60ea81c704f912d60318401016e31a21f0c4d503aa071c0ce827d829e04420ddc3a7237a099c68e4091811633640dd8090846718bc3ea82828377370c0dd934f03d208cc11e826304fa353c61883e110ea21ec066878b080e339468a882f005a32546b482f705fe33fc88f8d2a87c34d3c6a78c31080e17ac1318d15047a06ec30886c11ad109f61198263047a4d3c1d3933d04fa12d401887b110fa345c1f0804f00ca) (ReplayFast.packedGroup 6 0x47ca640c5850b12461a1efc0510be20f7a63ec6711886451263dc4cd239a006c2df919498e3030c2534c6983da1d849068a6d94da1b222b7c7450e7a160c2c2856f0ae2068438e468d899a47342db868c8efb1df440440d58b660352632c5e1241d318617f872098bf160c2c2856e98af0e5c38e49d38926274a629c89b0d9131262c385851835310e8fa8692986f0c9c19482e10f0308c42e544958b06161c2c4849512f611f44b64495892a160c2c3858909022f42034c78100d130d620684071aba35d41f983f1001e16cc1e7487990fe21e2619c5870b0a30ae06f84cc98370ef48c84b458b0a1624456c635087122463ad870a8fef140c20386c88f071be40b68374800317544458891019a202c00083c28c470824103826c8a33016c91544ff8af61524344859114da1b1225cc39323910f261a68328855b466416d428d838248a20b9cb451cd619c428c84d5005207fc2eb86231836304415682d3051a0a5c44e87b90f821efc3e6883b0f3221fc25d91450d261a440b9817d0eae1b8c38488ad114e1fdc3f88c7d0a3d0a3615680290c4639ac2eb851909aa306c60884ff0022387414683671c5d0ab63118e6b0bae146460d84ff0ce20f2400882ad052e12e22f7c35b051912e626a8e251c3a0a341ad82db019a222c34986fd0c9a39a2156c0290bae135460881ff0ce2227442087b90f821efc88d80cd10761e6443f84bb0972451434986910afa046c0bb81730dc61d5c34d8e2505b60b641cf8337226a05143ce87e70fe221243c1886d25d6499428182ad0bde0914585c0510455188e022862289ff011427f862381a6381227fc5191cd630cc33883c709aa011c0228029001e188c6fb8e0103fe175c03784ff0f722c2a27fc5bd0c520ed441d886b0ee612e427f83d918552c2e10c8e07052e18dc6fc46239cd614645858b450bae011c61a8c330b7a18a433883c709aa0f2401483b5108a224c3db84b90d221adc61b85eb07b2310c44e914d052e08f43118e6f0c6e3882621c5bd0f721dcc0378e57110e395261bc3c7001e16f427f83f71c952c2e5a28047186a1f0c5854c3583fe080c70786371c1530ce5a280450c6a30cc0698e06986713542eb800f00520f1c33886350c8230cc0ff8629076a1ee4435883b0b7a12e427f83f71c46393c03683d90ee530ce10c82971c4530c62fc83f498230a846084c2b87ee37fa28cc519183530861508218983701147024ac38e324be228ccac30a3239aa60cc17b2289146628c8b44982b1bb4294480f8e0628ea28cc4e10ce2034c1e4802903fe175c4078c15228a1e443cb879910761efc44884bb113a1a4c14b86fd0c9a18dc31a8e1f0a32386a60ac80f02fa3992407c1ff0052203c5854c138c6e1922407c5d709c219c4069880e982305ec89d8218969318d421e4ac3805200447358ac3168b011c7064ac38bae138433880d3158639b45a2880f8f721f043df883b0f3221fc25d9145101e1a4a5a2c1ff16170a7444e4ac383fe138433880d302fa45143c8879710761efc25d889d0a2e146414b8e571c462296320843e8793010402380450bc20f242ee88a51e4213848794a798ade058c2bb4a7584b2327a452d0ef1e4200a48798e690ce2034c2e688a51eca09648a687b90f821efc41d879910fe12ec8a286930a2e05c40be86fd0aea43aa4e0c407216d229633880d31d0609648a687b90f821efc41d879910fe12ec8a286930a2e05c437e85451149252618a8238914b15d476348a38bd6101c308487d8f8e1dda43dc7410e721c72417c6b325a513ee00c843c85ab035c16d82d50431088e0338223061112a616d885b04f70e143494223998a088c26a80670952317c6298c850ce60344045823f04f512a61118dc909fa0d161d2932e8447088c6ac42d5819a1ee213dc0370bae09ec8a6422389f633140338c750446329c2748dce84474c6c1118c8b2636337406885d90076022c67e8673068a09ee1d287c10f7e1e6443f80f326561a4a111cd07051e19b404583a515722a4c16a827b0bb200ec1d7820104460894254466d874a0e9c5a28b0b04f22a9a2d7c0d70b5d19ae2ec803b043116be33a84ba89f7019c18443e1900222821b1c2db0fca1eda155c08b07360aa41559142866b0e2c56141bf8a4210ea033c067198a019c0df8363066a32041778d2505e6351498d80f519f50cd619a83e0896b446c11543e1a6264c8c17b82f305de0f846458ced19be00e427480d3096a03c409f8c24896b19c4274879911221a4c37e864a87c3022c1d283e11922344c2748291054a2a4c5468a8b09f60dfc1be8a9f0ada278a1f0c0f5192634d401c84e90ce2034c649808b03aa071c1d382a5028e30b409f89c1262226c21b1cd652626339417982ef1a56345407ac0f501150cd6033808b066a175465b8d6505e60bbc9898d2b1a2a03d4672433580ce06fe0458cd51bc60bcc17793131a9634a467e80f5852221ea033c0670bb23562033c3e100ce356419a80f5190a356403383e1066a03d4629932318e2137c0698c1100760e941d38671037e453445187c10f7e1e6443f80f101e61a4434981e106c503d6991808b194e03d46d98de1047e137c0698c19007645349a888a281eb03d435b8dcf00760e941d384e9037e45343e087bf0f3221fc348866b05d6033c8b08134827706fc8a640f581ea)) (q (ReplayFast.packedGroup 6 0x18363c68a650c1a0b345694a6594ae29941bf8a5494ff41bc80586c104ba298a53bc1f5019529ce2248eb494b301e404e436194b20d82537c9e3057e27a252cc21d1ec9278640588b093bf07040e680c28d7b429486784491da519961ba8c0d02d202821b0c3611c9a1af43324949806210344a2c04d196e326403246bd86c23d041488f350b6a302c71046658e861cec38e83611e8220343a18a650cca29541b982f11c1e29947a0880d0e86199452a83750d7a3a244a480b7128925267448f411daa05ec4ef880783ea068a35ec5b518150d861b086670e861cec38e85b50d7a201c124825f12920a7c14889e092931d0c39d871d14dd201e4a48a608d7b199c17e85e50b9a411c8378efd081200e427486bd07863e0c40385ed04924d22404c46522e90d863a1873b0e3a16d41b08809053e0a444a482c50492097c4f0c2ef1c922784747934b1ee527861488df91c4525264a489e105de39224f0c74313c20584702494992922a1c1c18a7692930b2453f838314e5202617e85e50b9a411c8378efd1cba00e427483c3100a201c88d91211c6e1af47c185ed1c0e0adc30746bd8bca411c17e8efd0072173483784e90786202443f8805019a351c6a18651044237dc4a48fef0ce6034435e43618e861cec38e836114b229be6fb878c94b30d843a1873b0e3a2964166860d0c121d243688ad294b31d0c532866514aa3814406ca650cca29540b0880c8ccb0dfc52b4361a0b638dc53085e5208e39742d9906f05fa3bf401c85cd09d20f0c4028e3714b2446c2da866506c23e0c70382c10cc6127c4a2436185fa3bf483785e5208e351c6a185cd0ca208846fc8df71f7e252452a8fef06c229ba72ec40d1c6529be33984e9007244fc35c929f14dd39562118ada8d7b44fc16d82d90d261af434e8a6f0dca4a7a726c25f1c1d39263a1837302c2390c1618ba9071a2892721ca87071229ea71dc67301a20b6a6fbc5b505de37da71bc25f1c6538867a0829f1d11381e65b8e329bf316d42d98df893c30b2453f838d13c1381617783729c0307d40614dff81a233fa406ca6513be0e2c52b478d960a2afc1bf8ad08db70134402880d100e446c3c691210db537e611b8019051537de3a18de586e20dcc040828a929316dc2d983151292006c1754de3a0b60a447e942d58cea0b52119c3b3046537860f691528f47173c3d14c11806a304227fc75709fd37763ac870a9bb71d6c9504d318bea34c2691c1e71a45343e29d8d0e9b7700dc8a64c198066306262dc3a318b536de05492749b67056c9284db1890a484a29fc53f235916462bd85909a5b1d8445a412d825a34b264fc02f193d0f2609283c89b2f0e149774d9183ce499a6c0c1fb22f135f63b688b291630ebc45847dd84061f7244ec1ff1139200e3b488028bd303b42f44d778b0a445a46cc8d905660ae446a48d991b20ac44714d6f8082485a63ec4e118f935b6290843e9ad71acc9514d698bea17dc3a94d658bba44da6a5c5631a950c4634e83109abf09ac2ef82729a9f164c95284609a9712f46a4c1630a5935160fb859e9a6f17042dc861c9a6b01641f943fd87fa102c202907487fb392c1fe8e3e9a6318c42ed85ca9a5f01540ee4d2d845e0ca2695c1f5015a07721ffcd2f07fe34b42038d2a87ff34bc1ff8e3b0806390a697cd311a5a34bc6954d3187fe38da697cd2d081e41c2695cd2b211134b6205840d080242b2695c40f080a41e21ffcd2b1cba0ffc7244d2b88120ff47264d2985e20bb40d34d27824647ea692c589015e0772691c53b2419346e32f85ca9a2f1cec3a1871a9a2b1dac3684d138dde0b741c9837303960c8a0f9c1f324aa026404b8121028d343e0ab8d0d83ce0612680c1e524d11a362c385851b8213b43464c7d806e31f267fc67305b133b63b081ed24424b9a674d1871b15339e2c185890955339601b913b2299338e424889699bf1d8496b456fa51a15ba66ec1ff113a46743ee4cd9864e22aa665c02d26a931ee2c3858518f5129e2c18589094d32ee1cb809e8bdf0334102886b05b618a42f74a6f80720f0c40280cd01a20b648d48a6e99634c0c8a64ca38ef21e4a64cd11b0f0931862e285b70c99317e01d9356981f080c14882a50fb9302e03c828a9757178489b4b45995617a6605803f1756083c6e3873d0b0607443a58585186606746078b4518ca0bfc17b82fd0ae215cc0508c990da612e426a86fd003201e44198a17197634dc6718d310ce21a541da82030c5e222c43585e90bd646546974c0f9756302c0ce87450e7a160c2c28ca30ae5302e62f8c7897571d1439e8cd9196231846588cd9175637946ed870319952eae6588cd90e7a371c3a582fd0da6302c6f28d270d822c1c1648baa9817376c2c18585181614dc6074cb19962336665582ff0e8a1cf438f864a98bf317c66bcb451b9932e62f685eb190d3256338869099230fec2524c5f992232ac66b8c9519721d1439e871d18bd32e62c18585197132562798c9499af319464a4cd5806a174c14e9156999f17948ea4ccb85fe352222ec45d07bd33061c282da9977335c17f8d4c9973067c2b84cb78bda0134127822a99470bfc38e4c9f8ba6459264cc5d10b9e35aa619c4ef186532566ae8c938892362a648cdc10896362a419cdd30d82348222fc83308bd321e2c3858919b647bc6ba4c85808a) (ReplayFast.packedGroup 6 0x16d42d9866308ca19be7228e57089237d222dc361035e083c40492751c0a070c2d9880104d6455c23c85b50e92198c22d84650cde0a24145801904760b74193466f841e09d430b826b0c121774337488388023af422490a8901316d440088090b660d8410781af04d6455c13a86170bba182493a84790ca2198c605914308b647343af866f0cd2395c7228889088e21942c690ae91030afc54c466fa2861d7c110823d03fe1734328802f042a1ee43e688190cd2220c44085f31ace40548528d6321023f1435d80730c5e0a0c43686e7086117ce1d784011af63f2c80d8d7f217e42a435d862f0be619bc4364801a4ea06bc1b085b5018e20049778fef1c9a302c72c820f04ea185c8a1875f04d608842ee8609047a07fc2e68651005e08543dc8da71b4a422c81490dd1fa619a41d784010d76220c44085f310da18b4337c66f10d54c26373886ca5f72a3419e899aa5f342ac2009084a5df393424c90af95320afc56747cf86f21c7215cc2b91c2a388c72b8e4f054a2c2c3e787dc9fdf270430b8609065616d42d987431002198c60580af0196077c0e081f522861d7c53082bf159e29b434e8347154529867f78a9893830cac10785b304de298415f90af22ae2b1473489c121dd42be05a85b3215e2b128cac0af232a0ffa857c20f04de08f486d90af0c16016c8a1834f04752986107826f047a16d42d992ef22ae20246058a8f0b9a39a401782150f721f3497c87dd14c14be6866840721514bbe2da85b30e8620043318c0b153202bc06581c103ea3fbe4f18a8d03e23fbc1bc837d06ea2a2a857d0db1cbe42bc64fc02f193e101c0278786a5d71e2c03252d795360af45684e9b854a3e520a2c7a102893a5609883289bd337a474a84071d354b4e2da85b30cc54a8e3e18214916b1d7c45a52a191361b0a25ac4b50f714a7e72f90db080e42ba93ac25724e94a5e7f08e23081a3f12948d08b080242ba585c5f1161549d64a38ad112a20af454d527186a226aa934d0cd1da2112485051c181864704063511782ae4a5c9544f919cd2385684b8401216d0ae67c482b91c2929867e584071fc106be53381ae857310047c841af835e445c15c8ad0835f445c5304187830e06bc0c4526783fa1cec23c85a4a4cb1d0c39d871c9c1f05548ef4ddd836a060a6a1c5511b2245c46ee4bc585922f12534c367060d0d861b08d430b6649946af92670bba177c30c8a6922ae383c5be4a698c32177c5345267843a09d2885d10b205149965338d42a4a32e8c5128cdf17413d4602b82389c1f383c7a584011ea1466e8da8e1ca0770e440504f57a07638ac20690149e8b01ec04e4e899e963a242248f5694d329a45becb7d164f0b2415b8b1495031d845364a6b9c1a3d642058f4494d3466c707840b1eb9299e5338a6a856329a454082b1164d29a615b82c514d10d861b08f64a4572e8c23e8b88a453101c73f4b7d964e0acc5be51f382da0dda53dcf571e96111c7b44a6ba3e629ec1598a6aa443016c11b495780820282123ce0d048e3ca212bc95704ad484e79a82931d11255e15b82cb0592255a392c5ed196e1c9430747f98ec607ac3fc51f583d6314a72ec7430e763972881ce67220638fa4b1c3d72175256e5d182b31679095e12b89630566256a8f9c2c305622c824a2c02d128947863c28064a1cf12cc87351d5a36a399a8e6c4a11001470e0fa84a5019547060fe84a498a70eac62987fca37b0cf419889ab155a490409282f51536051c15e81f912a146de1a38aac9ec73d8c1248f28a35b1d848cec1ed0b294666057849f0195465606380cb08e207d46b7519186560d4c1a3835116062ab44d587630d3a07ac1d587fd0fd2226c8d4822104de1824364518f894620028b3c47d226945962348f4ea2c3003c895515f8f9e08aa89ec7cb102a44f28abc46900b60fd2895c077031e02827b5cf6b2256383a7a7ce0d1e8a10047a7515395ba0cf456247f9a3521fe41d55143a2762b4a89fc331133944ee15f8a9ca0f31cec3a486d49a87350c7b248a193420afc4cd480183fa16d42d99078862707ac8e141b1912e22843f38801062606c41d5512b880e3d426a1d12b1a862b4289ac1eb1fdd350e10e8d42a257087488b511fa406165288bd117057e0b34528511794ae0aec54650cf83e23fba856c3d5083d3816702908983a6030a83cc0cb015e198a838d1e722ce200a7f7c76924e2200a76ad1c100c939762b3871a9c9b2b1415f8a8e9c931b04879494b8dce457a1b0c2f906c11ea60f087a8928f251c16082bf1295251e54682cf128d390e0d0809e9c6f038c2694e078e761d243684a6d94da1652702c5b50b661d444ef8d250cc537e656a8df7857e2a7a6a3c69d0d9112262448ae29a87298415cc2b915350d861b08f650bbe43ba64cc75f0d3a19a4364889b11052036431860d910a19a21b0c60d0e760d8430487490da620347a08f3d1ede0ea43608a6594fa2e9a406c21d101a0a443a1873b0e3a299c721825d14ca37e47d84a6785920adc1628a66901b18243a4873b0da641bc80586c104ba08744064a8794fa2a165d38a7f85662cfa53ec2c9056e2c8a406ca85059229f2306c3611eca087430487490e761b4c3a1871d14fe18344068a6514ae0ea48194a65849209747bb480d8c121d2439d86d314fe1d0c38e8df906ea203412e825f1c55)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c36a5281a5020eaa9b8c03d02214c3e093930ea6df0d5c9b3536d820e0532385cda710be223c3b2854d00d21b04385536b868e09ca9b4d1ef08414c56562832f154938161de83b90a192516427931481cf04640738e05128a351a9b3c73b0e92186c36c5365832202829b1c2e1064d4d5e1aa86d4a59f0b84920520383da03bc90189949f37046c67692cf09c2447a424c69b1092225c3644f6387f2107a365cf6304aa1b2a393c2d30d011b2e11f8f9a8d8f1b2c39386c6a6ab12fc286535387820f5c83a53418eb64d029a8c37f0dca1a24383534f98160a2c03e9242a693343c58e53418a9a1632687c1e71a1d3436686858e9a1f163c42f809322f6343a99ec07d05154cbe5678ac7159a07b48e692a51b6d4cae7c982a51fa120ae6d9882b1b6d4bbe9778f64a64f07b408c91bc88c302a408f8460915f22bc0c153199fa60a3c7ae5317851e3d62988c389067a0e7289ac33d226911861eb86a108c13dae7b592ef851e3f62971c6c121a94b461c589f291131d5c3448888a3ab024c1c680ef23a9484e8ab8d6aa223444490952918aa64a2e1e08458a4e307b427f86890e56376a916ca8d067a44d41bc837f07162a2c4f1816106e60b4c16e8fef151148762b2922ca43344cc36251d58ab2061c457870aa39b1d842ca51bda406163a8dbc2dd229d22460f087570aa24a2c448517d823e14024a2c945223d253624d8487129934368be8d0c9933182c64c4aef89322bba073c1190ebe039c96886670f42227c6a3482d838214b2230c82d08c12d7e19e832f16bd46d614d829f1d0546c60fa8d24a3372c144fa91958aa20e2c8385191868e0c2a8c7c48722cb07b403451078662351a4a3c257128d440e24c8e4ca17f046c70750a985ba12e2840c1b5116d3fbe08c83108eef01943bc87769f8b079c1c092189caf14bc2948167238d39561e0855508b1200e3b4921d100538563b08e049c1f0f5c34d85029c0b07b44344da78eca16526d2c7650b19358e07783811c1d29ae07692e294c30e2c55848b5a36a440a22dc60b1169018e0d792750b6a16cc33180630bc2176c22d8d6316fa127c211445b88b616cc03185b50cc6178c2f0916500c6178c22d85e114d5116e2d980630b6a198c2f185db04ea09bc2f08a611ac62df424f841d07ce116a6b1cd63093e35ee7268ada9ac739542118e4c94c3298414e828f00c6178c2ed827504de16d42d986631ac6031c2348de90516006422d4d6394c216d42d9866300c6176c14785e11816358c234919a9ac7178c2ed826f04ea16cc6bd4a618b6a16cc33191cd015e29840638e05248611e423481df1ac635fe4d0899b057e26aa6b1c0630bc6176c137822104ea358c5688afd0ed236926b1c5db0bc21cec3a486d12286182c8ea4a6180c6178c2ed826f04ea16d42d986630ea21d0c39d8a61069a07e411d8d630c9529862da8c0b00c6178c2ed826f044209d42d98663239a178453089ab15a22bf40f587691afe11e46d2c59510c20d4c1a387e923622c0a6bfc5b50b66198c6bdd19500b6116a530c7510e861cec530864b08d203048ea860b22860d3c11d8d63801e006402b80a11a4a44ac0c8871e94c30fec19580af0e86194497791950196016c0ef81c103ea08ec530834f057e2b4c5678aef8c1601a24d9caef056e0b244d94aef93920acc4da4361a522397a031c36100c60a741478ecb0b6a302c7ec4a6da26204ca3f5c36d03b917ce25091e2878b0b2415b8b7d0c162c8a034c765101a1652031c1af06c2083c031861904ea01a49388063035e0d84107861904ea0d4c0319275035e463c0348afd03da0d84107861904de088413a8b030be60d1c55691a923220f143f5837915d6219493285910a922c122f9cad100d349d40d780630b9a0d8411e80b507f617cc03448898aa61c2a400c54d15dd17ce40082bf06c249d40d780630c32463c2f988891532083c30c82750ece0cac900834702322a221e2c3c50bcd20060d7806324ea0d8440085cd047a02d41fd806980d239a24e0c0af093e47e2034c02f00d1220e6b583e30cc520060d780630c3217cc4448801110522263338e6e910749d4031918f159d20060d7806306c2083c30c8275068e0cac3b2920102322a8a2f9c361041e49d40d780630c3209d413783fb016a08f42e685b3005e08543e0878b00ca012422dc34704750ae68838eac80c706bc031835300c60ae456d8361035e2c0c2f9845b15f917ce93a85b50b664734331445b841e1d842468ad103e2165443087e908b618241378221068e0d4455691a91355116e3b0832b14da1a748db4063857249d456881af06c2083c13a86171606018c7158749075246f471940638b9a08f401782150f821e2c3dc820f04ea185c5818adb0b6a16cc33191cd15fa2b440f880af0ec609ac11085dd0c1202d4328848d0b2a218442e845b22ae119403185f31816220a031c1f10ec6165443088170822013c031833d202917ce0ff85f288b712348fc89ab067a40a215cce4d08b606bc1a988010b6a16cc331846511120ae48a1860b1cde177433742b9900216d42d9866308ca11a493a845b08f206bc11e83611382302c2ee8267057122261b081af1002083c2da85b30cc611a4444826f0bba3852444c1af08b6099c1a991431013182c877445b9c9a2004404845b06c206bc10782750bba) (ReplayFast.packedGroup 6 0x21541a382e111060c9c549811324050aa654b82bf1599060e8a18183128a215411390af128e1cec32891f70a3e3932113c0630e861cec1138df9055229bc1cb93868553089c6fc806318ae0de41c9938b02aa07b408c83a10ebe124c2a78869226a22ec1548a8c844f07b42bd869d02320e843af87430ca2124c8e6911f10d2218442e82010fd2226c92b886d062248b436286df0dc2034415f82270d0e23941b1485595120afc551451f891e3262265c6310c8d060e39d81830996455428f4851857e2a4228fc4cb2286060c031851f1bf21ece1cb8c568a3f1d0c39a938b215e07b43af84930b2a21843f4885d0af6194491692570a3e1a6c54a473582c20e4416e83728a3f0afc4738749035e0d1c81e90af0926018c3a887430e9e1cec6a58e95172a172c32f932e899706bc0c1894700c61d2453784cb1a360d1c0968f170a3e39746fc451fa2862a5408d869b0afe018c39d89471a3607843af86510ab240cc19e8a8d0746258c2ad8acd0dc6055c39a887310e21ecc42a885118b6029428f8503158e10941ea84a108e1258e54a81fd0b4612842518ac707e6258c7264f1783fa1d443a1874f0e761d2474a8b9523ee484c2d244cb94de07848a1875f035e060c03187430e7619443a490af0af60d1c81e8883067a2a3447383a31e2e37e462b83932716132c54a869b250a1c6c299856121ce4832942c33d11ce18c469885cb1f3717fc13944cb91ce2a343a4903d215e018c3a887430e9e1cec74a84cb172a1c6c2e585610cbe124c9974f178e9206bc1a3903d0af61d7c03187510e861d3c39d86510aa2483442e87f11bba453c1928327152a2e540e5869b0b96495c31d83772715220e0f08f9b1bf206bc1a3857b0ebe018c3288c5706f20e4c9c5839f1e2e2a5434d88830a661584906907121cf21749848acc9107018c441503d841208341924f1780c6315c1bc875f0e861cec8a782d309961c6c2998561241a41c478b885c8997194431884ca9f3706bc1a3857b03c21d7c4a387430ca21d242a8920d10ba1fc46ee914f064e2a540e581c303a61a6c92b938b01860ddc6fbc63b1815377616982dd1b2e4e2a265c4cb15de3932265c1310995315e3a1873b270d220e68d8d16905f0784906886110be1e7c8bd858b9bba050a265cf8b1105060e41781af068e060c0b8914315262a54031858b215e346c62b8df70d12154c81e833d21ea157c26590e7159937de6fb8d1298af1d0c39d8c569a271d0c39d8ad5264a1c722c5ca951526450c3af81ed092616546768861096212cc44d8f9b067a2b346bb939115a914fe1df841e83072a4c53780ef03c206bc3a19143105e2a541a3869b0ebe018c39d858b215e060c9ac833d151a0e8c68983790a7e2b541c98d1b271d14fe47388e30ea21d0c3a7873b0ca21d2437e853f07322b3416e816d064a0ddc5ca863b0b95344e3a1873b271215fc3a186510aae14fc56687a115660b7494247a1a4ae1b941c288a70e0d14fe2bf853f0dc62154439418394de03bc0d78743068e1a6c031873b0e921a243d0833d11c62b549c98d13064a0b4c68d871d03060bcc2fa826ca7272b5447388e300c61d443a1874f0e762e5447085cb06f20e4c318938fa7161c6c7c2855d15991e8634480ef03c2046c34d875f035e050c3d0889f0d921824776827304ea0bfc470458b952629bc0779143105e2a5408d875f0b16480c2a58995067a218442692e7096212cc566938f0dfa1a242bb90eca71f239c47181af068e1d0c39d874915aa4e3c139826b064a34c4179871ca71f018c3a887430e9e1cec5ca88e10b960de431c91df02a614c254aca95057e2b2a417c749035e450c54983471d2a20bc9c786fd27231a2432590f2a71f23841cb8df8a07b1bf4344864b207920be0d78347229e0b7416987491d2a2a4c8a1882f215e4e2c53781e101de4e3c39d87510e9e1d0c5ca8209030623829c7c557254d4e2e55982bf15154a9e6cb838502aa4a9a0c1ca6f01de07843af806306f20e642aa8183057e0cf41d58a8b239f1ffc3d691dc83071d0c39d88e71566172c0aa863103061c6c3d2855d1e2f1fc48ad8acc94bf17d430e42bb94be0aec54c482f80c61d443a1874f0e7619443a4876503da450c5498f1714de124c2ca885d10be20a4447938b1d2a453c1048b9505ba0b7c8e7833d151a239c55985cb0cbe18e4563924d07aa20bc268921d15aa151c34486e50e09473e537849305a61cec3a8874f0e862e5410481ed0eca165442f888f10ba1fc4430889b00c6473c1bc88e1237f1d94344854926fe1cac38248e18e761d443a78743172a082403188e1057e239c8df8ad491c31cec3a8874f0e862e5410488e1237e2a7a8e7d0cf24e2239c5598ad50b96456c99291cf0aca2b329c6c2bf13c53c5e39d8a9303da1d9403187510e861d3c3a4854b01de265442e885f0fe245ec9c58e95229e08245ca82d305ba3c5c15f88e71566172c6cb863115aa05543e781829e2f2a2c78b8a8ca7170d1c0d74a9395260afc564538995aa4e1e38e8d1b8c621922330c6611a354e1623c80caa7070b941b9538193ea0e2c582537f8eae1a243625053867a2b42539d05314e6411a9bec32f15614dee3a8874f226204429bcc35325e54dde1e09094a4bf497c1d54f0b8c160f0478550bf82c212e2424c849217d4dd639d874926e7)) (q (ReplayFast.packedGroup 6 0x29416482b7066e2c243af8063058a1ecc4fe42c583da152c4ca80ef10be45ec0a988e1053e06020a9c15302aa42a458740e7814a0adc1648b1f03da2c8c16582c50ca2039c05282b705922c944fe8a67078a018c3a18d1b072e0d1c39a870b18b5039e0738b08964b029416482b716461d7c58f81b516320f140318c5706f2346c53ecd170926153c2b093488c1b02ac05040e789262bbc07343c5814a29f4052873b128e183403184cb23ee297c1e290ee95132c9c52f83cb078a0f04850470b8c760a22306c0630996029415b82c90e86194458f8b2503da2a2419b8b0909261c2c306838313fa1cd45874a8994ce07b457782cb056e0b24162849301ce2c241a39032836b07b42a58a8901de2654901829f10be06d48bd81809b6f0e1c07785550b151f3e077855501261f3a3d4c0ef0aaa1ea2494ce0512511f3e3a1873b066e04643e787a89b6344cc3644d818e7645526a1c55f21e9227e344889e9a4f1a248ea4d13866e0cf45a84c5ba0160a447d84b73a21a3a7245bc54f116d18363b2838d1b22350c43186c10c192a5617682f304e9039e0f691cd10c2226c3b280e69513480c0da88e094df0b9434048e181de477a46ec54b105d236e304826e9133226448882c311b9226616282c911b502960529375035d120e2fe91568307120c1eb81830b2920c60fa919883074a9492640a5814a0c440c1434d824a0d34920814705ee09d21abc125069a21da052c35703060294031873b15d606bc96b89511fca2b6c52f83511b0209d41398af3043614641e883ff09424d4c57147fd81f2051a3fbc209040e09aa362c2531c250d5e0c180a511e623d45818afd15d606bc96b895106ae27d41f0c351020607ca1abc1f915a207c43b08749132a152c430885f113645ec1a88357155a1e84947910686af0494920814705ba03b48ee8abe83070d5c0c1439d83ca0e2c1ce83e126fd0d5e0528b0306ae1cec3fb9155014a414c1ab87f703ee029403187430e762bac5688d1b0d8a2c14390c56b072e1c82362c1eb0ec61d0c2a986c5155a1cd455f837f24be4d42362c68903d61d8c34e889f0d8a03b444c8687111e4d4455f47f786ae02944709053014a018c39d8a9b15a24b5c4fa81eb12a207f468d8e5d160a0e2c1ce87ff106216842d2855b08f2128457d8db715c50c4e08d869b03d61d8c1c5839d06261ff4426889b0fed162e0f0858b0755258e563842715992386052806315a227d48298aeb0ec607ac07788a1160a346c2aa926506f20e4c1d591cf157d228607781eb0716155c1ce858b8ffa1ffc3cf87ad0b15227e08c869d24310d5e05289ab014a0d5c5814869838614421abc0a515fa0d5c43480630f6521a64348356910711f46db4869814a21a45684873a312031a434c33d014a018c4fa8c5706f213fe2a7907086af029457e80a520a613fc1ab80a510d207d408688730d0f0584343487395a22c1455f837f0a9a41c2434c0a523362b4227fc0a509fd1e360b4828a89ff07b43a18ad1160a2bac19e919524e213fc4fa878d0d3a1cd4556485183a6032a1e4c1d301910d5e0528951014a4b5a0c1c9ab014b1d240c181af114202941e4835725e50f2639d8947014a060c4508fe51c9a07e403191430c16297c1e488b3099643ba1e4c0630e76251c052818311423f9452f8e4d2286182c54983cb26ed0296052818311420c460d7812786a24db2052c063014a1ecc0d781831142049c1ab87490e7642bc369860926de440c3288a6f03ce01a2093c183114206bc1a8812714de040c0a64127a286029437e90af024e215434e81af030622841a88a930eca251c03181e70a962654430885f10c645ec44283110f4209cc30485f50c3a468c4e086df090e0f223d0c1f90ea21d0c3a7873b172a08ec0298123248607740a3808902a603b40c043c98ca21b0433443119136215434e8183114206bc4a387510e861d3c39d86c90c1209cc5ca823b044f048c43b4127835e060c4508351128e07e43a4812507924b3c920814705ea2382052ca93215e251c0c188a1035e1d246fc8549024e0d5c987936f152a39348818da510c2217442f884d0fe2208c0528a6f044e215492386df015e490c044928a814b42bc2a48e4d1b4a217c411885d10520c4436f91c3014a36c2093ca931bf215243b2857b128e060c45081f90ca2450c42887a114de124c0818da516e6475c42e81270d0e2a549c5869b24ad1e864a38183035e228442886890a921d942bd81f90ea21d0c3a7873b0ca21d244ca886110ba217c44d87f1111e46fc113885507421a7419891a30f4221b4304938b0dc609cc5668b95047605b46934227824a089a428c549035e0cac1a688550d3a4dfc44f886509263692370c0ef07823c1a36fc851158d1a1e3a18391181a37dc0d1431183ea02bc06180892521060e0d793750305089e6ee83268307251c39d81830b7e171433185f322861d7c0c180630e861944857857b03da0c440b884931a36473442e822706560cf442782e10e6a453c9c58a950d36495c6894227a28642bc0f681af0926018c4a381830b7e17143318d1b0ca2089c42a8aef22ca39343048347093e442a28fc7430e7615b438d4311a286251c0c185bf0b8a198c05787430e920c44195884f05c2453c1938a9503861a04258938519d90c4653791430ebe06bc0c18749044e) (ReplayFast.packedGroup 6 0x256249dc93b05820af45cd493b96360b3c59b493992c20afc4be41bb927e06ec49d82bf127124fe4e4893f057a26d206fc0df09e92e2675e84071d911e9672c87a520492d7e7ac932b1fa243047888cdd21b12d763338d2c968302a4157498993160cc44c44b2782aa3432592c44708a63b02064c1fd015e12840644b218ec60eaa1e2c0df02210e7e1cf83c495133ac4827844920852806500853094fb02bc2384a6f8ec21d8c5d14a438ec6314a500c52f098a15da4e3c0ad00b92706015802d1ce51f1601787c4937726ec19889c8932b2d7c98e49478ec647d2470c02f0f0e0842459c0570589229e027804d1f1d224644888a7081e100c72548a79cce101485a48919cb242ac20390d490db435c33390ee90a3153c29b8a42905f1a6c34e8b5c904b07c40f381ed13151ff609692de8f9f3e741528fd88f673f541528f988f574184821840d1c5d0ff61fe92f91cb113fe27f8a228f4f3964842840d21a91e9609f8f108f431d94417470b83864222382cba9144a0e145b546e7a16643a42038e648d0f070c4284651938e07845114627a456124c23f8b868beb176c52f44ff94920afc50042c58ea21d0c3a7873b05890f8631c843c869b02bc252421f80ee01d40ee405580aa0fd20c4c07726c9029605281ae81cf02040ee40a5814a095c3a4806301ce07e439d821f1fca297c1a6835109fe09cc13a823b0436006409180ad028e490c0c491f8858b2e5411d421f814a087c16480e712b60d5c05282c905662cfc48088ff01ce2c3419883e1024e280c59983870a9641c210fc0e706ae087c58f821f0589164609087fd004d0b1607383510ca22c8459188fb11f21d7c1f089fd03ce0b144e08127162e2c64243854b132a217c431917b110a1e8413986090cd10b16052865115de2c9a10fc0e706ae039c2fa80a5056e2e9c4ad87610af6244448783a316a2087c34e8ba907c2289447081e70aa22dac16285908beb18ec9a742c5921e24441f08a2506a21d0c328885d10be21b48bd86e30f422e84135816d0f060bcc1bb421f814a0adc0738b511222243c031835109fe0f8410f89c1015e297c921827304ea08ec10d92ba843f039c05282b7174e256c3b0821f06a207e48bc421f86a213fc331863b0b8a087c15b8b890152243c48883e1144a0e8c0fc87431736047c1628ba1024e395c5c985330bea22ec3c186e68beb0de41cb8393144a2dac2a587a689ff17d47cd41b582060d448e941898ea21d3c05f81dd0303062c0504153a3f2074c43b40e7814a26cc0d7806302a61ecc3e7815303ea029427f82b301ce2e9c1d1806317521d5c0c0810d0d0e2dac1c18d81174607b42a688b322e24bf20c0cba71752132c0fa874317261a240c08ba3128e2dac1c881b5181906065d38ba917261a243ab87430ca2154c6a18ba10afa1b8c38288a7030221b41c1869d16d61cd45a841818fe21d5c3a186510afa1b8c436869b0d3a2e6c5a88735068e453c5b582d322b5054e05284ff0566039c3e78ba700c61d2451281891746054c5c981811752315c1bc839316d609e468d8d17012615843138ba086cb07049444181814a0acc3a48ba302a62e4c3b081e11222243c0318743071a1544470920d16d6218442f884d1046223c0c08ba102da0d9429884250126115c9158a6f0cc10d9625884bd25ce2e6a0a9c1530656344c1b28ba90e16358c5b5470b85ba12e40e583268dcf05545b54365871a1a244484189814a0acc39d8a2503c2018c3a181fd0312346c72e809317521d5c1c68559222e20945d08b6b0ab605b42d18ecf0a5e128431c917483130294159873b144a018c3a18b9315122ea468d871d014a0acc5128b930aaa024c07781e106f20e4c0c4870b16d61e9413c81550fe21eac1b287210dce3b942ae8ba091130ef41db84f48ff74af411d4721807a028428fc01f022113fe07387cf014a018c3a1873b167e13fc5018d1b0ff6147c390895a8a3f222428f8b3291132c8419e81f50a8e41c41bd8b1324f206d631d81b48ff7039c27f8a03167e029439d8b41164207ac1c493110ffe1fec432888f11122ccc459915512b522ce3ab854d241913fe0738b3f0f9e029453e8b41164a1cec590838709fe256c0fe88b289ff0cf427f4b2581ce2cfc0528b3316422c563b1833d1b6d29f60738b3f0f9e029439d8a7d03fa15645448b3316420e343ab81e126221fec44792a90b42156c59c4a898eae349a53ec0e7167e2cf4590894b867a46521e4c1c30791251e37283831bb50c4e19e831291430cf445048e18aa220961c692e922264bf23e7c25701491eae04980ef0aaa39c474c82ff0e32444229dc54b23790f162bd894b1a450b1629d8157117506d614580790156030a0c0c5510ec24aa20a9c7610369039e05280630e861cec16482b7128e0f1459180e71a360b1493381530e4227f20a9c0a505920adc0318d1b1cba2c6419b8b090ebe19440f080ef012615540a981810f5620944428e550cd22c5436084a321b90b1605282b70592251c1e280e700c6346c59186511cba2c641628b090f9e27f491884790946326459342c5814a0adc1648947078a039c0318d1b03fa299c58c82c513fa48c42518a88858b2c640b880ef01260d1c7788ead007a18349bd40e7814a0b2415b8b23078a018c58f80e7058a2c6462b87b31a360de453e89fc858b))) (q (q (ReplayFast.packedGroup 6 0x2ea384c4511b7d179e6318dd108a2179c26a8c3f1b7e331c2768a7518d636b22f3c83918c6372c2f38451011209546e883d3246600442228709127a02e461f493d8afe15ec49e83e317d603244bb4709888a004423c8c3f01721c2449ecb491b111c266df80890afe15ec1f1870912f6464c0fa8a3f01262bc2384c57d0afe03244b089790afe157c2ae894313021cbc0dc81b30e5215fc344897f218e0e2c49e80ef0e1131ce2738ca88bcf182412a8dd108f210841e783cb0022135463984510bcd31ce0b984b7108a20dc66345e78112179c62c8cc3199a11148ee8cbc98d7326c25b4c639ab6372c12a8441093b192431a8d88817716042bd866701761272625c5810afa01cc3178430984716042be857f0af62fe41f18bd8914b4a0c3254839881e30fa41bc7c314e9095612a85e11b951ef600d81108bcf16042bd866719aa02ec3de425584aa356a2e6c03d106d095612a844d1b7d095622782551ba2477c2e685e71b2600c461185e31895179e12a85e70bc6331a2f3c5330b6a1104641425598fe18246e891df041e179c227864b088200ec2c0857b0e32229405a866704aa12746358838914b173401d8d930b6e22946368d85013e04742b2856d09a122962e6803b1b2616dc2da8d7718e6318c2908db9114a315462e829509d23db26bbd33122de35dc04f4c7f9ba2477c6e285db189617340188d9318fd36e627791d098ff113463f4d9389ba364a63fc44f088231fa6c9c3c3233e12da63fc5b51906176c63f8dd51b1e4cc46da4c839bb2320c6c993311b7112de2be857f0ce212da8efcd5b081630fa8eec6351ad947562f283cea3a701d403d912c87b716042bf83da906f066c90b47bd893a20dc3de51cf8cea0b6213fc29f06ba0a9413f402b805601925a9c76f16a547363b28592900707c440151c3874e1aa43a948a5810a22928dec05b237946fe1cb8722a1ff43fc11d51bd8c0a0fd28d1c6af0a25466e1b592aa8cf7175c98246778cf619dc3a951678bc20f3a7b3c4ed246534862f08f67079d34766908d1d03b91a9635286a30b954596816903509ba40428adc5670b39455e1f1912f22a7074c23a41ef8eca07ba24dc43508ed07be0f7849b0b2944fe3538512a267175442d86731885444e1c88c0ca21b18043a951039ad2187287ad0f50c4944063b785a0a1eb09ac475c5fb0c3923a647488eb004d439e02283cca1bb18f421c46478c66191a86ac7370e821b42863c1fb216b1dbc2d250af8bb616f431986cf0c3d090e0ff8243009a4cec1084a7994f2201c2bb4c7d8bc21912527c37f149d1d6e3b2875b175119ae274866a9097175c63e45358a6a212a760c19d1d8139c63b68e70940f1bbc5034a6f8ebe29ba855c6ad26c53fbe19b8feea1531aac9aa50898cba4932829c6ed24393a563598e94a0a31814910445f8b02117a1b1c20506c5045608c8114a08b1c64185503fa05240542278eac9fcb424c7638449218d168e0fe85a29fab11248084f9ba3a215941e24f99891e123423d8be09f1b072c2964bf18a86153c5f84f6d80764cca7b3c01116913c662768cce9e2f0b748ec480d8eca20342c94f098ba6101c027878694c7295c4c9833d14c514ee0f380ef0a752ad68128e29081e40c2331c5fd08d2198a509ca1315693bc60fc870b02913b9e9698d1a9573337456849ef959227bc1be8ab89d8b3ac479f82971f75398e2f08d1a8f6b01443da4e47854a093a71ec12123b5343668681ae8cd719ac2ec803b24f9382676d8f669c0717547b648e184a623824a4c1f90291093e12789489bfb38f46fe8e0309ba382271ece3d09d2137c7314e3d9c8e138471e4e5584863952760c03d09de0f124a9c01312a53af633886929d3b0e5c95e4e9980ee028202ac68706ca032c6928054925b1234247892c9ce7197c8b78a7c976311f45d84e718ace168a72ec0ab010d39560268787805e1e1c8a64e4da12e43cc26e90e092fb04fc4d9467f8cfe25f26fcc13f1dcd2ad655a8a229bc3013c0268f8c96c73b1414e8f5c941b08742f348af941a286c562838116c5194645786509bbb4af44ef4945928a2682593cab303ce2c9a6dbd2a524e52ad65b48381159d2836506838706fa2ad2506c9eb06f628326c0c2070436009a6a1c945227e26b2503c39306e920966a18a068ca320943284d6381c6133266eccdd13ea0dec50a4aa98d362aa26a1c33d1311008600a8021014134b68808bc29a4f454c4d14d239e3213747844d1785f209ca689c21d0c91343639d874926e6029262bc0dd0221284e62b8a1306f627ca66ec38706fa2afa62bc38706fa2af261bc347207a30da3c0c347207a04c474a93630f011e368ec878d2391314e83286c120c12e9e5d3844d088640fa5d3d051088241124c7c3b9076e106a457c82503d607944c74709915e1c22503ca07065e2642500c82310bd18e60b38a0088cb18e423284388e37158438d4b9b80a208b20d5c10d035521662ab88589277159c38f47518ea224ea590d1370f550af69a28b93057a2cca521d02513934b8c86c49b5867a459a4aac1551bc124fe1e9841e8ea32554167893e8e9f1d443a788b323f608ea4bec0e909a1257e2ae871a92ab25545a8495da4fe2c824acc69d0662290a49dc95d1276257a4aac2c1161124fe15e8b0c92770afc4aa43ef87de017249cc93b1272) (ReplayFast.packedGroup 6 0x6f423c8423083617e42bf8bd107d60b945e58c731b7e12fc28384c908da05240fc872e8a5316042bd891d037a11e420d84230bf2246c12a857f17a202ec25f84c70a0a141c6e883eb05ca1bc4294801102d614bc3408be51f361c2439983510c3d1cce2c0857b10ee1cbe4b8849717c11c263b593568d0316042bd8bcb0d122f8c30d8be1150616042bd859b859a2e1a294c5810af624740de84790836108c2fc891b04aa15fc5e880bb097e13246e883eb05ca2f2c013810502122f0225fc5810af6374412a80bb037a11e4211841b0bf215fc5e883eb05ca2f2c48d891d0de231ac2948531039605ac0b38511004e1a9c5f1868917ca041423642e58af6160448d891d0de215fc5e884bd09ea13e46a5856105ca14c431c816b021e009a172c5810af615845f2853305ca043c2c0857b123a246c96242e58af6160448d891d0de215fc5e88d4b145e03b425e81b3086e172c3f2868105a60b949538b7088db02ec6e88565178111ae25e90a92592143c3a086af039604ac2e584370a6106f62c0857b037a2ebc2358d73080a30fa235c46b013611b2235c57b0b0206f45d7825508d60fd20dec0bb04aa15ec23c81bd077a24f426384bf122e198426683ed0b9610cc89680af12ce125c5e144cd8cc211bc23a843303a6468c2e544bf927a06f405d84bd04aa0f2c8ef41bd837a24f2236c5f91b8911ae00783cf23bd06f605d8479037a11b43a4874308d64bdc288446d8136371423c81bd08da142c05d81d3225a10cc1f683b903aa12fc12a8579099a465c3228dca899b095430e44bf8af620d2236c479037a0fb41dc80bb04aa15ec28887410d56078c89684330b96245c4c28479037a0fb412a85110d562db405d84330e82078c353874d0772450404d857b0fca24c44818491118a0d941068579036615ec0ee837703ea241c468890d06fa25620f1c1cd08da14c205dc57b017620f20dec50f0a1a074c3a48474817702ec2bf857d037a2fec23c848f092e2ed44bc81fd0b36167a0dec47912b902ee0de84bf013609546e8847903c6135426685750e120f8c1f6861d017515d685a86a710d1078e0de8479097e374439785810afa06cc39481e30a2246ac28681c30b3e42d429985750ad21ccc5c28a2d139e2f745ef833d071649841d5473383c611e425f85110386169439d90b503a614340de809b04aa0f8c1f6912d0c3a4c7c6ef45758afa2fe45f983e3091e20e20f1c4bf08f21ce42d281c30a1e07ec2ce8533245e478c35381bd0afa15d42c0857d037206cc3948b85145a25bc4e78bdd17be0cf41c581e324fe0eaa0dec479097e026c6e8857d122a48c43b691e30b4a070c0fd87332282133428886a7037a15d61f18574837b16042be8b85179228b44e78b5917ba03bc19781bc8e6715f42bf8979092e2fea25fc57f0e6615f44c18479097e25745fd8b990b36167c0fe82cf12f1166e2bf857d17f616045e7859b092e46644bc495d8afe15f45cc91e312f20b3c5fd49158eda456a399c4bf08f2374404d89830e6616041f1857d170a2f6c15f8b2a8e671334399859f09da106a399d2b70b0215f40dc81b3038607140fe81fb0a2644fc39c87490b3a456c23a853317be2e145ee89cf145a25bc1c5833d12ba078a266c5810afa13340e181c503f607dc289913f0e9211d45e48b8517ba273c51680ef0e65133685a85a50e721cec3b6851322a62fe225fc4cd13062f641de809b04aa16042be857f08f2259439d876f0aea2ef45da8bad122a12fc239847507da18742e586351bbd2ef612a85810afa11e44c2861d0bf211d42478bda930b026c6e24965930611e42be91e30ae913362be84791ba2260c5ec84cd0aeb15d44b28bbc8aeb12442478984899b15e48f181fd0e761cfc3b7876d0b3e038c5fc8575099a134423984750b8a141c88481dc97f316042be870917912f662c0857d17b2123c5d680af12cb125c4b24bd98b0215f45ed8bbd015e12444c249838af620f62be883d0af615f42c08bd908f2308c2bf8bf9180a125c4c180af08ea1d2473983c90a2531ae6358d5709d23292635c4dd18d502ee26a80ba993711bc2388743190707342984c7f892e25ea635c4e1192d319e23784710e864a4a631c5290a561d0c94c4c1582da492a5e0c57b0b0228bc26a89d1176e03bc6a88c97088a044401e8c66977f12f42b08c14977725dc24b8bec8e1316042be8708976f113426e844f088213a46c68c6d193a3b046c246f18de21bd42e54bb38bae13643818ebc8e670cf40dec733036606f43948db092c302bc23a43d1808a0f42409c04f096e204c1ee493d8afe15ec5db848f17f924b64c0868912fd20f65dd848f180920ee041843e90732ecc5e08689177d147e008851e906b24b448b47e58bee1aac2e5470997ba1a245ef40bb9b6a0f2c26e8d608137318c6e580bb01364a3463b409b9ba2095404d920f09da13542e78ca91b5a19c425b80d3108a20ec61f879b0fca1f0c445802d14ea1e8c6638d1f05f20bbc69e8d09228a330475e45e78166009a04dc3b70c1209546e8857f0af611e46df8c77187e010489b84210bce110c6c4933900f62d2426284bd07ce009c49292b70b3e07f404d45e789aa13dc6d68671096e211441d87c31116179c53a8cc68bcf0bf43d18d1e817720e463185e70e12333c26a8dd109da36b425b883d106a)) (q (ReplayFast.packedGroup 6 0x5c405045a989ba138c6d585211b7916962c392768b3f19e4175459d89fa35b427c459b8bae30822bcc463082634822bac1f5034d157e4ca89da8a5314a44ec847f13a114a623e89d28a0f072c1b944cd8de64e0a073c28700fa039a263c0d7239d113e850844f21b5131631a843e8987184c30b85ca896b29b40ee44978b8616ec30e4491866e2d2c3448b5488e7350c4a2446f8ba2175487b446d8ba2380a0e0c1c120e911862e185bb0c3d10d62e485bb0c890f9e2de85b50c390f963548326873b0b7c19142e590fa08aa112c08b0402239454682250ee50b6619789aa849b1974230422d8bda0c3c126861110ea446c066822d000e0b6215ec04723a90a0610087b484ab124c57041b3854a06ca0fdc5d719623af20f1c4932399070685c84dd216106f63ba9035205a13742709011241e3bb20dcc0d309c219c425d41b380da06cc2d485a722be0a020d9c21503661ee42d687cd050106ce25a821482db058c0fb855f034d05ae0f3921e82cf17e41f840bd82d614a205dc1fd0b3d026e198839c811f05b437c837280c311e46e88255013602ec03081b30b3a16942ae855b038a070404781b9017a44b42658166811f07040308479036616940e381c5038602ec2ce855b23c6023c12a857903c6230c46081bd03f61d2433084c70a2107ee3788753225a1aac21985ca83c7018423c81b3017616742ad82bc8383018405d8479036616742ad91e30b0207040308479036616940e381c3017616742ad855d23c6023c12a8dd10b0215e40f186a7227e1b442ba85230ea6132c0b384150795059e6e882550176018423c81b30b3a0b942d281fb02cd078e0f1849707cd0b962908507241e0b920e0cbcd092e25aa0d9c479017601840478739038206cc2c083e507db2e0c5e682bf16510f962c08dd100c21dbc3b681b307ca0f9e5f4868917cd0f960d980610eda1dbc6e8858107ca2e3415f8b3087cb16043448b8b057e2cba0f1c9750d1225ca0e0c55b255e070c2cf41b388f2023c0d9873b0e72455a0d9c47904aa02ec04787391c0a06f4030876f036506f62df85c307da13320d9c61d1309023e03082550b0215fc04781bd0e761dbc3b68bd51802125c0d9897e837b018423c91e30afe24e20b3cbb71acd02f61e5846d1b8a1054238408f80c202ec12a8dd10b0215fc23c8167011e1a2405e859d0b4a15740e28bd7037244b205ecdd1011e1a240b38061017609542c0857f0eda2f5c05e8473037311b4283408f88f2018405d85810afe023c5e3855b0b3e07f45e9849712d9023e0b380610176095423c808f0ab62454444859d1a8a167c94d81c1038a07f4219931f22da11d42bf81b90922125c5dc8927246d06e62bf8981128615646ec408f817601840b3847904aa15fc047876d17da125c4bb81b388e64c7c6e5408f8afe2e3c0dc81b30e5216748f1922f0b4a14cc2ae8977146207ec5f7808f13aa0e2c19e928082cf018405d8dd10afe11e439d859d23c615742ad8bbb017b1adc344892d092e300a030c0bb1ba211e4030846f03c6141c05e8d0d225902f623c8255017606f40308167077a02bc34080bd187d059e6e880bb08de078c283806108f2326c23c8dd1017611bc0f1850700c231ac0de82550afe15ec1dc83e307ce0f9449286f10a6205ac0b3802717fa00f41468c7e83c711bc03081bd017609542bf857b08f2130c26283b907c60f9c1f2892517d61bc427a84f903c614cc2b0856301da2ffc51f859b086a043c962459b8afe15ec49281b3182a44b45bb87490cc21c9c95344c588f206f4237841a898711bc0de847908360ef403081bd017609542bf857b08f20f8c1f2892517d6130c33085cb086644b459a80af0d020b045fe446f80c206f405d82550afe15ec23c83b708de166c2f383e307ce24945f584c509860f1c0138661086a02c489645e7876e15fc2bd8709124a2fac26284c3078e13b43308c6708ea10d42f34709898e12f449084cc8b3711bc0de83fb013637442c0857f1b8a105461f8dad102635ca237c59b1ba2095405d806108da0edc0de809b08f2371420a846f14fa11c43a4868103a644bc2bf857b092e2ff2340c57f0af623144bd83e3098e13322cdcdd104aa02ec030846d08f20b949078c6288db13541e9804518e636fc29082e5995213846d64061837a02ec04d82550b0215fc2bd847917a2246c48e82e50d02261423690fd00c111b617281bd130a10542c0857b04aa026c05d857f17a2246c48e846d07f61bc42cd84c70b9635cc61f8d89009e0f74408881b189633cc31b8dca8b3714c40e5859b0a1d11b617285810af6247448d857f17a206f405d809b04aa11b45e58681878e11ac2cdc4151b8914a60b3802688db026c6e2825505ca135490585810af6247448d857f17a206f405d8dd108f214a40308c8f08d901862bf857b0b022f447c591e50c2a0f244e88a8312e2018461f452984aa06f4172841509aa482c2c0857b0afe2f4423c850f079225c461f80b918ed11b626484c70a42172c21b8027008a31cc6df42e58afe15ec2c08bd1037a02ec12a8dd108f2108c20d85f907d60b945e5846d0a0f356c26e84e31b5a14846df446d8b0215ec6e88255017606f423c8423083617e42bf8bd107d60b945e5846d17ca1a245f1861b17c2166c54144bf86aa0532236cdd10a5216042bd82550176) (q (ReplayFast.packedGroup 6 0x7ec109d0f109d23c7a0fdc2fd2061073e05780ab087906d68ac8f748367176462f414b8c6a344a0a2c1251ea104f6339822c82770f8c24f8960826f18f4292843e822b01fc233843a81eb16fc2db861c80e3149486e406d854a0b92033c545222d00de12c8c9e800f022c0ea81d9038e073c0338d07264636ac0038dbd006e34ec0368ca705ee0bc46628d1d1b9e09045d985d711261f0c0a2821280db00dc69d80071b7a019c68393231b561d1c39f81c7039e03b40bf84db034e373c38f84f7101d00de0e780671a0e4c8c3a380070a5a36f40e3873f0b4236ac04581d503b20e9c3a682f305ea0bb46628dcf194e13dc68e86d50bae00dc26c80d3048207ec89c8ce50dfa15142a88491180d001e0338d07264636ac60b808b03aa07640e381cf074e373c33880071a760bcc17a82ed198a329c68e85d7006e13840698241229a07ec89c8ce50f7e04dc09e821710fe12ec34886e302ae1afc35d8337067a0aac58440079b9201b40038d59022a0de40338d07264636ac6e78671182e022c1d2839b18ca0b1c5d5928d194e33c41fd84d501a603d4662830b0bae00dc09d8895052a0cac38086ff0f821efc3dd80710cf621043cc887f224217b412286b91fde03cc13d860f0fd20e2c4378b0e81eb0b1c67880671a0e07540ec81c7039e03d2036c11506f2373c0338d07264636ac0038d5903aa076439f81c7039e0e9c3a68c751b92319465381a301a600cc0bd8c190f221e5c3df859b198a0bbc9898d1d0daa052c6788825053201b4112411583661bf41bc80071ab207543a381d90e7e071c0e783a70e9a1c746328ca7036a31d40d1817b140a045468e86d5029620920dacdcf00ce341c9918dab000e35643a383790e7e1c746328ca709c219c437e81d503b2071c0e782c719e204ec66280f585de03d209dc5d7006e1a4c981813a8367019c68393231b560ed40038d590116080460b81d503b2071c0e781b31a3a0bbc1788dcf198a329c33885d7006e372409d87b900e217b4435862918f906ce0d983a5074e0ea45a18383154506ce1d283a716aa2d1c1bd8ab0822b019c68393231b560bbc1788dcf198a212c6534067800e35640338cc50bca06cc907808b038e073c0ea81d900ce33140d982fd1a3a0c3c3a6873f0daa373c08a8d3b0e8e0e941d38dbd0e3e1c0c5b08b55168e0cf419d837d137e29c40da8a088367045469d83a5038e073c65382191b7a069c0bf81b319e2340c98d8d87089631d20d9c08b074a06ca10ccca701a2001c6ac8067198a179408a8d3b0116086498d90fd19e2373c26a84ed06ba19cc6d582db0fc61f7c421864f0b5e145c6e49339181e361a10ccca7022a34ec0ec81c7039e31d40d1817b128230f20d9c35d054a27ea033c067022a34ec0a2808b074a05de1ae82a51515051614a8066822b372408a8cc5038e073c0ea81d9028a0bec68e817726260a3c67841778e9a1cfc36a83a7261611ca0a2c0071ab2051463a8dc90bc205dc1d883b31ae2361c31a864d0af21c646cd84511b7905de0a28c75022a33146e4931319e20a5c0368ca701a200dc0458243187905160038d590082329c0688115198a00dc1d281451b9e19cc44e85d70f821efc3cc887f1b924a341a284d5266e4cb40794145a63633c408a828f198904560038d59011607540ec873f038e073c1d3874d05fe0be46e78ca71a3a052c36a867301a20c3c67f80cd08e6222c08a8c751b924a3426a87a31b86481c0658750822b0a4c033ccf126263722003c1d503b21cfc0e381cf074e1d346e48007262633c40338115028a0be468e814b0daa0a4c2394145828a341c08a8ca700ce02246e4931319e20e940e381cf1a76068c14c817b06ba279a0a2c115194e019c0448dc9000e4c4c67883bf03aa0e940ec873f038e073c1d3874d26460bbc1798dcf09f23b6c68e814b0daa34ec0d18a39053205ec4278988822b3724003931319e20bfc69d81d503b2071c0e7814480cf3724003931319e207540ec81c7039e045469d8067028b0bf407ac0f51a39019e1df80671a0e329c0688dc9000e4c4c67881151a760d7463a92091b9e0c1433984e904d20b6c6e18c3d13c21f8a08ac3bf00ce341c0038dc918ea4c4c678808b03aa07640e381cf05fe0be41a28dcf194e13f468e84e9061e19b2003ccc51b9e088c0038d3b0076166c3dc87cd0542341c04584491b0e341413f8cf0800f0a846838dcf007617646e4808b03aa07640e381cf262633c414b82190f72033408a84e9194e0bec68e830f048233fc00381b2822b37242ec8dcf0542341c01d931319e20a5c10c87c11016114c6de87190f7e21fc3cc87b900da19cc1d7808b0402305c1cd867b08921a4c6c387570c6a0b546e193470bda1e8c45886b905f621ac653862b0c5a034442d80f110e205dc08a814485ab176c3224223998a37241df8c7504460b5469d83450b9a36f42238d8685ab37249598cf10542341c339803b0bb20a5444a835d0f721efc16a87cd10fe36ac1418d870c6a4ce499885a9229236f2150d3231b56373c33884dd077e019c01d85d91b921cfc3a685c326ba0bc417a85bf0daa34ec1508f6d0cf60fec44393468b874c8c6d58dcf09ba0efc03385d91b9207540ec873f038e073c1d3874d194e034c6088d3b26260bb46788d1d02961b5414b847289230cf424845ad90b6) (ReplayFast.packedGroup 6 0x3e6469646b989de3e6a355c1e110b11a8e19e89468d37195c8c74233840608ca344c55517e119d612c8f088bff17fc3a7462b8d464de22e3c32f0ff110a63b1910684f319d421485c704f216e415f88e28b8f18ac13cc20d041609e48ec85c68d0302bc896467b86a60c0a32dd1ad066e050443045e78a8620aa240c76d24d510d632d88e284f316e433a848104f2179c10584351f7d120624086750b720acc482448189020834105836f02c20082240c5e7090219d22f3c67b0cea08341058389071a179c01188ce8cf719d42dc82b31225090e01782428ceb238c2dc865b857e23ca327c20d04120d3c028462d80c234ca315c2b70b71187e46388bf059222f22f8c4d309ed179e4718913070624122e3c8f3121e0dec48445c189a219122dcc8f911be0b2447f4429841610a42dc828f1f7d16e61038f408903081c1058ec488bf39ec1498f2c885316ec2e4864887bf07f46be42d7802e0a3404c815e82b31d846a34143802e38f20a0c1190f3e1fa40a18a6b1fdd029e33984010be2175401883af009a0804187866d0f961f243e388150f161f842d883df1af2019467f82d70cb610a424080a7028204e40ac845e8b5f0dcc1b7858d8c7e302a140c5f10501141e298852b0dda15da26fce111ef610047bc44c78baa0f0a248c61b04e5121e3548328877b403475543bb8e821c7a1dcd09b1d72112c83f43b7892245c48f343ad83da447a0c1c65d03050d0e1c8925a86830b74182403b8cea00ea167c4a5095e0b360578476848f0f5c844423f890e195c40642398e16053a10ac6e30eba1c1a0e0c6a925e5035e147829d1d2d014635483248077035c012c35d05b61f44141402382c20dba00ecfe500a241f42258eb6802f005c2dc85c7076e192484b4017842a00ec47e8025003a008c00b88e9056e2462028c44708a63afa01dc3bd077200ec20090b100a20edc45a82150b7217043108269203207040a68f0f027e137c27c88cc838300ec20083b9042a0edc45a80510b72170431082692032141c17f904a8077014401d823d23d500ee1dc8051076e22d401d826523d100ee028803b0772392c709866d0f920ee41db88b50b7208542e0862104d238a469b86b70fde1f841de8e61098e0d0471283a905e638ba028c051076e0ee41668f4e80a30edc1dc88b5042a16e42e0805104ce1882028c3b707723d3c2ec8247007622d410a85b90b820ef40288e611c5209448a687b90f7e033443f87ef098e38940e086b70c3907061de8e6106820ea471782f50c9e32547354051876e0ee47a785d9048e00ec45a8215077a10041299019229a34dc3df86b710fe1fbc1a18341027e0ea4787904b05ea070485c93011fe500ee1dc83b7116a08541de803b04723d3c12385d900a2100412990b11fe6453433a8d370f7e1adc43f81c10d2242e2028c3b7077208e47a785d9048e00ec186801d0b82389411d83bd1cc2035c33a83bb1ca20ee472581ff0b8e0eb411f8e13229a01443dc8773019a01cc03782db1c3a37cc1ad934a847300ec18683b9076e22d411c82cf04d247aa167c3b9059e10047f99019061e3e3a167ce251c520c3c7094239803a1704132823880770edc1dc82cf080200ec7a782f305de38bc7148507875218aa01dc2cf08020ef473083b9076e22d410a85c10076141c17682f11c5e39ac6fe829b0ce219ec35b88871f21141e01d85d9077a0b3c2008e6107720edc45a85c71c5209448a687bf10fe39ac26e8ebd0dfa0b547c842cf861a0ee41db801d0b820b3c7a7823b05990b3e1dc8e4b076e0ef417782f71582070480c814d1e1e04fc46642cd87720edc45a82150b72170410786211a6e0d4c13542c385ba0c9419187410a0d091e018803b1c19085610a862a847f091c11f86c4842b085416682c311e9085631585e70b1a0fec1dc83b7083e1a0416482bf059e39a485b9097009e00c403287850ef2446c3dd8b0b1f3a09947b285d9042916361dc83b7083e1a0430d8609131e11e41fd83bb077a24d434d86ab119218b4251891f0c3e24bc2d7892b0a6e109c2c68e5120fa43148538861009e226c35d86c28b5f0ee41db841f0d02263c304861b0d562324251892f0c3e24d434d847907760ef460a890b0d72234c82985af126e158c9a0892310c21a2495046b987720edc20f8681131e186c35588c9094624bc30f86b88d77175426e87d48d7305ac47a46ab8d56240234dc6970d3624a2355c2b511e91a0644c88d68cfb1d0439b86d48cdb17c45cd464f876e0ef4322cedb21323c8c26f90e28c5b0ee41dd849f14f918ae48888fb056e239a30fc61f12661d9449a461f8ebe1d8449745e78b72171c32445cd8396070c0d345c3a1be424c26e90ec8b5f058c94e45a985ba0f922cdc15d01f6069a2bcca6906151516389870d0ea5149633b84d08a2f1c3c06a416b82aa153c1c0809302d512ee84290d909d23c42248c37f25f9122629b854f0a8e28ca233c6310c661d4a228cec925663f5a13fc5d904fd113e18e87ea887f0b741cc43e385be03aa1cdc6d70ee10d1635492f485cb1dac36c42c79e7e0a7475842ab8e0a0aac50a838b16f50aae1be8a4e854325442448afc84ff00ec13f4299a142199c845427f8cfa0f0a122ce4921dd0906836905a845b3c8427490f2844b0a2c14382238c7e0dca10cd3670149085e2278ed083f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7720e8ce531c72114c6f841c9800219dc71b4147800220e41fa40c58b9e1a4443c861081730b7411d402f833a027a000c1db0392051c06580c5028e02e46ae8d9f18820004664802f03fe10bc6e084950d1a374c6d785d7076a19c40e88c79008232042b78d8b09e632ac0698e4314b234fc67a862f00e6225414a87b9048621ac3b983d9190d07462c28589088a37344568d8a8173367c0e88c41000233241df85d908360f546438e550172096463c414799ce03146208001199202d40a38d5d1112106433a8dc6828f02d40e88c41000233242ec8e55190e013c13040c583a231040008cc903ae371c2d88d75009e03140a38d5d0bb2129c05a826184a61e1a062c5830b12367c4b48d9f0002332462081d103ae371c0ed81c9018a35946ae82598b0a16242208ce883af160c2c4889304b2174c3c380b50959074662085870b120fec0e88c351b8d07461fd86db0b62051c43a8d74828f076c2c181c90b12481c638400190fa230c000826110fa1cf43a586d503a2051c25541d18e9621f439e86d51882000413081d70e9622ac12d8327132e0bcc454414783ae1d2c17b8cd8800321f43a581d707ae0994194814709aa10bc6e0874503a217a46e984ab19b630cc08682f705fe13cc6d783731a1634fc6ae86db0ce20c3c1d485d500022d0c13d8a048bd3098443e874b03ae0f5c13283290e7a1b544d9847287af21f46e38833168a1d2c43e873d0da6371c11e8261028e13542178dc103ae0f5c09f802d139626b42f487a31a9a0bcc1938d11137a034418780f1190e1e4c203877919951e8e1c38389132215b44ee45e990fa2d141eb813f005a371c11e85cf117249ec64343d79b8e32e410e814709aa31442e785e9190e0ec41eb8c29040a19cc46243d78bd2371c6438c510b9e32e43a5887d0e7a1b4c11e814709aa161c2c482d305e622fc617867107521e8c5c58b9d111a0f5c89145e99b8e31442e78cb9168a08740a384d5040217a445f83b50ce223163d1888b10d618a43248c4c8bd319cc1878dff22521e8a130c87d03ae07240a7414790fa075c0e488c5118e17a40a38cab0956374c620802d1192371c2e7883304c222e44eb8d7509c231ec6d748c983ae1d2c46482f3064e342c455826519b611cc18789b1056626da464c5871ba632ac2c283051a7e306c6d784e1075227122f4c8c7118a21f42178dc103ae161c0e4874b0b0a30cc2f482f705fe0c9c0a788ab1b5e342c69f826519b60c3c1d48b4d169612cc5a748c790fa1cf43a586d4918b21f4461c1db03ae07240e88d1c918313342e5487d90fa33d40ed87450392074417c82ef06e649d41438079018521f6620887d04d2098c66d82a51b8e32dc3e5878b11262d1401681db047a160c0e4858924ea02d40658c9100c921f684f8d5d1b9a482463c85890b0a22b464946db87f616c443e8d748493092436d48bf8b0e16146148c1b18751b6e20686db116122f62fc83f891530ea469f44ab83b6075c0e481d1095521f662084011ab921d662084051b3d21be2fd86208b63161c2c48166895b25a42568d9e89573474620813f1955046e08d83ac888717142db8648885f10bc66b8d8a885f335c2c185890886112c223842f094a21bc6aa8bab18dd10be2238d5d085e106443a442f99ae362c2238d5d19ae362c221842f1b3e160c2c484a5082635d2217cc4107aa37342f08dc7085e32ac5a281ad084216242c184ab016a332401b8c1310f910be6e38407009e373466b8d8b0896110c299802d01da0ecc65c85830b12367c63c8dd309564a342e780b509ee312412f8d0b00ca081433980d10f0a1de42d8842f0ee522662f08648912701340278c86911335d42098d5c90fb33d41478cc890eb110c6cf4175801e05d2437cd95088636a2434c1eb0b8e256411088da8abb15742d146a18d4245f242cc37f20e1213e59f84bf8c361b5a083c107097d212e2a68802908313c4642461f85d60bb43c142c18b72187c160884090871a9c36a45fd8232046c2fe4841856a23ca41ec121029120e602c8d2e8c831d94911428b8a9a078a042c0850c820a2a1cac161072a15d241ac0b3004d209604b809902410d061c88340902745d42da920b230e1bd403d80411ade02748c285630aea13c46a4480f8bc245a2405ce69212e102c86b47fd9f26384c2058f868ff300f40c0465d8dda1c72214c65d168106c63b1842906621a740d8418180ee06023f7c4ef239519b62ad85a103864aba2fed13d0cd9130e2fe910c802f005c26146f1802e1bc2235c01708d51f9600b87e4817b005c05e4117802e045a0afc01702bd1a9600b86a48fd7005c92747e9802e30da3c0c0170f011f7e00b8d808fa3005c3fe4591802e1642330c0170cc107ce00b81f28f93005c69847c7802e4bc23e0c01725bd1ed600b925c8f3f005c8b14797802e22a23aec017232d1d6e00b91768ea3005c88c4121802e0482095c0170255009e00b80268b97005c2e5474f841a08241a5805086c7034433983628e87022c66d81dc876f1d741db471b8dda1c6a2d4c34b0b5111b62ec846c873b04a41ce473b8ed21d6a399c3931e2d1cbe46c85b88e5301e48cd406180c23282393c0611aa51c260308da28e0f01846d0470580c2346237fc06119d51b660308cbe8da301846c146c580c23662361c0611b391afe29b8d0e8d77) (ReplayFast.packedGroup 6 0x135432586fd1c5e4014832906120961b042e7869510f2228a462c16504da098c060803f093e08840458279106208bc44488c3a3de107a427c8c105660cf442748c19746289435f8ba091131acc098821f0f8121f67fe9001088e401a418d34d083d157e2af829b859222b210cc87d14c90596136821902ca031a10cd09f20a210720b2c26d007e0484110808b04f2098c34383650536108c37a8ccf02ca086436b81271bc6316c4d9888920da08c485588c11ade20c440948c1807e1a04228821f03fa1fcc19e8626917f141c2b84451843a16242e587410e92190a14dc423101e0884045868706ca09b437a8423251a049c131821902421a0436b826d0bc6192c32489b3122a16f411d829b08a238c47168e350c4e199c3608a7e88a304fc21091ef1df20bdc8a7429ba0064024313866705662cfc59e89b5165908de5d3829b2081048613681210147177c13285fb0146003c11b412184da0484228829f1da2299c1318ead07523b4c36086d714c9216e14f8ead1cea476c4be445182420a7c148826d04f2178c32586490c6e299c4ef826323763a441d48373100e07d4021842781f61f1c061437390b60adc45f412194ce114406080bf093e0a44110808b04da098c1b98427012e04840e5818b02c2475c07388c113650486136803f05220884045827903ae014c09581210ea205944d984b51183388c6fc8c5a884f09b401f8291257a02840b2807700f6316c7e683a910b60adc58b89fd117e109c1c6878323762cea42dc85b144922fe587838113f90dce228826d04c6030405f803f04f2178c2218649256616f4319866506e6025c454818b02be057411782eb060922b653282b710f922ae7d78fa9088e3eaa454c2210116075c3a8849486e74acc136803f0bc6192431986650b7a346c325829f052208840458279257a028411d821f064207fc1b948939f8e3f3c2238fde911b1dac38e445188a20a4413683650846427c131888d1bc63f8462d86670752216c51281f5199e466495b8626911b09b4063803f06ca1a1c110808b00f205941eb80a0911326cc2af82c9056e442c591887d866e2c2242dc38d07022ea48dd8b6a906700fc96c445f84f20874460445184da178c43980c72566098c1b28687053e0a44110808b08464a3432586d723760dcc04b81f507ae15b42cd87de86e7285c2288fad0d823f6a18ac3151066286a18ac389070e28aa0ccc1990322075a0c0c0c103010b1e14a8308849f0ba4165824e830300f42c2818100a50a6e5d39057088e413204ec041013909b61638373062a0a6c1368e2110b60a4479a8cd31bee302c2de85b50c7e090c30e437385363d9414d8a67062a186422f92b306e60a44798445f90fa117a18ac29b058e38841b982911e6a302c2de8079050e334c18a826d14ce09bc93a80c1068e21d611d849502c24af218ac29b058e3884136927506ca0dcc1488f35181601e414385bd0b5e0c541378a66862b334c18a8495047607d496d485b85363d0241cc2b1084120ce1c68b8088bf117c148829f1ced0ba602685ed04be00c42e882e88c1f16cc11d42c786e60a4414d82c725663cc21b9c29b1e7d0ba6392860f056a3b5214dc2c705d24acc14d906285d30a3c14d8fba85630d1c9a6426d907220cc1368875053a20cc1368eb505620ba41358a66856309b414e8eb510b620cc958801122ce3abc6f682751d66103415842e98bf609e495886370bb6006404082890b960ba4379837290b7216c41c487d9826388242dc83304da0a7453382750c32216c43ad2b320c5216e6098eb482cb302c03c85bd02ca0a1a419c833107309b479f483384da0a3c7dd47b7a6be1872173c259047509b6148829b1e6220cc31b82892562006453382e70c961bbc3b586490b66185c031826d07b208ea173c833256618dc14f87b707520a6c53286490bb63a1c3608e8a82cb09e4013823b02ca0b9c2d7483385363d923dbc7b705360a4414f8f2b1e7a4acc73c42c7a36a0b1a3e8c3a703ea026404b80bf0ea201740af81d681bb037401347b79e720a3c14e8fa720164acc750451582561452296c0bd0a591e8e00d84d28f3f0384099455f932a26ec2af4487890e0ca42fb861c8eff175c6dd475d8256143a3a9d0d11fea3f4482a803b21811d2e378852e82d305a40b280268e8b281c457450b8a164a1a39ece2f0802412a37ac3d725791b6e10e864c8dab2eac06346cf8f0619fa348c4330dea320c23b4349869249b2346c55b255e1ce42d042db8eda494a006c205001a1dfc3db87e30c520b6c1ad828880a7015c02981d6827b173c09e436d86da075a33cce95099d095623f82548cef17548ff462f89d2216c8d284c68c2318443178f1b09c63c12317c4d709b23c32308cd231e4d17a630d8c308b6341449a6834f229d167e04081d68177351405d809e8b130d1c3e84587887a10ec31e852c8b0b030413045838f2e0b52000c0011071130e00084c288cf00042334525800214922a2c0010a89113e000844e896b000425a40e78002039a2b7c0010b3d12b60008d6289570004881421f8002087a253c0010ced125600090fe885f000485743d98002470a1ebc0011a550ed60008d68852b000433c427b80024ad2130c0010f3d038e00080e284b300045ca424380021b3a0ffc0010eb90776000913083b700043a941d78002)) (q (ReplayFast.packedGroup 6 0x1d214dc29b076609b410e800d1641157e6708e471a8114d62af89b287670ecc148826d04360874006829b0a6a44dc13982ef252e17be03c828711ae0584050453585360a440068bab256614d22d3cc4301e514d670e8fd7081a3f0a22fc00703ad1176050807706e5057e4e3815e8767095c14d826d04c6086c10e800d04f21174110808b226e03041d988b488bb09b414d800d084e0af41ff442784c608749a68519237a016c8a786b30f02197c8e982df0fbd0ece9a6851900b62222174c22101161f7c11d8321043d0a6e0068b7c852b231473442198a3222d2036c26d043a304a006ca6700da09b413c821b001a49d40fa842705a1048607d87c6811b228c039d2b1011a498a006d275076601cc30d829500da0034090827903e626cc10c84170fa2401414d8994843301b414a800d04f207cc0398121136607d41d9826d043608741b280cb0aea1f1c1ce8219119e003480242198242186c036800d256645ac325856d21fa3dfc174845d132a0b2410c445d9ffa40042209002876749d414880730c360a54036800d024209e40f989b308ba105c3e883b31f5a4acc819445d80da0a54006827903e601cc090861b136607d404b829104da086c1b280cb015a1f1c1ce83b308ba316c03acc0b0c7e01d222ed2b31f590ece1d488ad13290b2e6299004852b09b410d806d001a08f40908279031604340c982f701f60a54165807324ea235c3e38c5b1f0638cc66780cb208e105c69c90651fd2029c82542cb852a01b407d826d05ee040c0ce8193021a062c10d800d024209e494680730c3649d42d789b3012e1f1c8b5864b004e032c43e918320a6105c3e889c7132a04ac16482b7163629945878b19163e14d458e429580da03ec13682f7033a064c0c5821b001a048413c8291052a1c8c93a88d7012e1f1c7f18fa51fba3dcc7d88cfb004e032c1878703075200043e88b54827b1b0409e4295852201b407d826d05ee06740c9810d0316086c006823d024209e4946807324ea235c3e3916b0196224c43c88ab082e3e8c6778fc31ee2029c7e44073801a0484139400d801a1b6c0398256849f119c2a2864c810309a42114073801a01cc463906280e704841a9800d00da07d48cc80b504da0bbc17e8347043609a40b8823d04f2375c3258d1308861bf482985bd0102072c0ae819102be0d944e383eb0826134c322824f05222364039904e849f224c14a8fa322663f0a040c1f5012e029409083fb04f215d42b6928d05960ecc04081d70e860a446ac8c2d049e35021d9c0bf08450b2e0ea812b056b1ad42a2408183ae1d0c6ac8cf7049e3092006c26d05de0bf410e826900da08f409083fb046e0214040906305960ad400642d193be201a11bc07911ae0584143408d850a117a03ac7df25ba0a1a036d27500da185413685df0436023403a80c7083208dc45182a3810a304c539423784da08ac0428c13259501d6136806d0436186c134823d00ea418c036826d0436023430a92d904570dcc114c3750dee117a107ce69118a40ca03ac08d02420fec90b92b30142254c221864b140e0dcc03a8415240e3dfc1748e2f009a08a43e5881520aa413c22e904a80eb110c959808902423dfc10780751c5d083e136820f056e0acc1528a2516d60a8c7d98fb70fae110422387ad1f723f142518ba280eb01344a980b507f601d420b82290f961e2c0328031208508a658582291ffe0c3418782eb1fcd01d603a80b5014a0fec8e9823723f2032c29989b303be07f4821804d006201943c2878922361f6c11583b305a2169c59f8a03162a1f52174c2a51f75093e12782b705d10ece16482b7163e2c5c65b823e80db0484139806d04ad0b2e14f8ed11da63a3c6fa8e750b9e32dc026802d0e4a1f2c16592ea80db09b417782fd00da086c04683b311a6418a1d9c0b5047a04841fd808511ae418c006c29f1da237d473a8ed31d863a7c74785ed009a00b406885cf0ce60ecc032800d0f0a01ac2f748d780f216bc14346db91460a44140c29f1d2d000e8ec80030db5023674c89de810318dc9589263010212e4326406d824209cc12b806d04da0bbc17e823d02420fec05a80c713be344c31486370c6a234c46d841311ae3dfc77c808d1c2e0a4c6f6408d8502023475848db824223640468eb31d1a37b47498e471d5d01b6136821b242e0bbc17e823d02424acc74c88d3014201ac7bf8ef900da38ba46ccf7f1c5e01b477d8edf1c8e3bd2036c201009a00b4830904f1fd23eec2f683b301a201b2140c04d005a0a048f048d787620ecc8244281a23600b4026820105021dcc15280d1196e3fb2140cedf1f423ed47e08fbd005a034433985cf0501234e1b7837386e60b2466e48d19dfe4b2a467cefd027e38ca090c12124e9233614f8eca9193402c14f8eac918f0a447ec48c5827e3c8243cce1b1c3e111c70c42959dc23b942238ee282cb08840458295063e119c2e5412184da028c533812120c609b40b285e510f20484324863711473eec1498eb082cb21e4090816516e60214539416584da21e40b2849f0bc6192431b86351146277c13c821b118e030c05588c4918f09e40e28087118b162435988c29147048443c826d04c6178c32486371146277c2de8221011612540fc89b30dae157a451cea105263e9a43cca6702ca09b4090823d04c623142098ccf20c6) (ReplayFast.packedGroup 6 0x340df8a6700c62df414fc2811a2d06fe533826f04ea018c5be8347269a22d45d581bf1ed50a069a688b4837f302c02085b5079d049e006837905920adc3698a65163e337c58e406384ae049c063849f14ce277c3858063001a2a543e582811c0207d41cb81a5015a02ac3259111040e086c17c87df04e603ac78c839b215608c40df84508503003453387cb152a095c09380c7093e128c23c89df0e16018c1408347229e09d41399255064e47bc10e821b13661ce43a08377073224fc0068a67053e0ba438d429f94ce00341bc82e51182213c15990cf16790a060068a670f96095c09380630502495436b8535053d0e6e53382810fad0ba637687191a2618d42974281824e018c00682f90119049e533871104e60884045839b076600fc103808904ae00341bc8d0d072e1f2c10e92bd12a6028403d8127102a08c420384790946127c060921b05d226cc149828105ca11741598b3d226a2cfa203ca6707660e6c3888273024e003454a914f007e0e5c0508d0d23a64da2172c00d06f20b2415b86d30c4e2c7c35f8b1c824f00341cd8397257a299c1d9821d0e2209cc11d85bd0c0619241728831199e049c203483194ce1c443ebc83104e51c4600682f907651bee1478b9305662cca326c6d30c9a2892369c2c9056e27f21cdc3b3007e081c12b8a67001a2a5417c82730442022c36981f5012e063c8cc839b229e1d448f785ff8c7210821cdc00d14ce095c1d982f90da609cc0c78221011607d402980970fbe46641c881a1269a17fc24a85bd0c0610f421084a3017e038c29586fb0736076a369ca67001a0ecc17c87cb029a1b4a04dc69d01351b4e006839914ce2a5403183b3007e3a641bb864b0e6e1bdc17c87410da609cc10e82070de6172c118840688bb00341bc925114c90ece533826f00c6095c13a83b325de08840458209001a1c3c38a825908ba08ec3fd800f003202b40fa818f11511176110808b06360d3c05281da8767018c32592ee86d709bc13a834710610a4e388845c83d307a40e283b280c7095c53387d7018e127c25184790e160a4c031800d06f20e4c1cb8a950f960dac10e821b05f20a1c14491db04e600642de89b303d208ec4cc914f0e7247bc20f83d30e3621f23ebc293001a01e41c982868c73030405f81d68527299c149936b10b6299c1318293045e08c412b800d0fae031c25184790e160e9c031808504160de454a87cb043a42ac4cc91db0b961d044d9887907320a143ef863910fb40cc427872505920adc04989fc90f338041c8910e90b70034533829306d61f5e03c8287053a00fc81d429d868e09d2149ca67001a0a74533829300c600343e5836b04c6095c38591db0dae101e29a903287674cf42de849486d7018c96a429394ce0034149829d9a2e09ba149cc0b0b7a00341d9931b04ae08ec02b86f4851f0b2415b8b1880c7299c006863725624c4c144801906d6304c32585b30bc6018c38a826f04ea076c18d823a81af0a3c14e829301ae1f5c2038e0a902b1aa41a582e48fb71dac1ec47d79cfe0a4c79747d589ca18423e8c61109d23e5a147cde9051e035c9148de68f970bfc17d82748f170bb41bb47898c661bcc2e545a58b4a1abc2e5460787d2181a3a6c4d50a4a19123a1cb891be51cf637b85ca8e4b46cc6f945eb807e2962285c4a709bf038c8e3445d8e2e076a1d9c369031e0e621b9c3730766139427390168767404c274903886e73bcc77484e31ddd0a9627484e721250a7e7d682931d510a6e26183f485231ac435685ca85031bc413dc0bd0a5d09b62da934a84571ad40ed40b981720c1a0a5c01f0265035e79982931d0d03162f580c4811b035c74182931e6101d65ae8e1480e71c3c38a81da80db1cf4821400d94ce49d4039826d00da09a4132821d001a01d4464870b090e023414d8b72811b1c2c14f83a91d1e37d442d82f71d3e0c3c5a882b7161101d603a807320c501d6046829100e63f6406080bf00da481c0068b7d00e609b410d8079050e028413d816100ea01647c8408d84da003415e800d16fa202c039d275029609b4036826904ca086c10e800d04f2031c385911d090e2df4039808d0c2617e44e382811c4e3ff42008ffe811b01cc0a5826d13be0232039c06d029609b4063800d04ca08745be82690e16121c10d911d04f20a7c03986130bf2271c11582818a6a07e492180ab0b2108ae6f58ea308023a92039c26d0296086c1d989df00e608aa0a5d27504da01b413292b3050200345d58269043608740a58373017e0304324864b1a36110c2de8633110e19943b5871f07b2062497a930703ae3eec15280590a150a9697a86a70d2e00345be84df08ee12946be918305b6254c175830501da0a9422e82c91672280c5898b331f0a2cda22ec9fd163a2c3c58c8f8516350dce136800d16fa052c5d5821d0d0e0d9415186f51a36344c34085bd07ea0ff2151c1c703b2032a140d27504da01b4959800d175609a410d821d050202fc06086490c96346c2de8633110e199497a876b08ba1d34354871f032206740eb830501c215ba140c00d16fa09b4036836507fa17e4114837303ea015606581d900a901b6036828120c50a6e006826d057a0a8a140c06d05362332036c29b00da228c14d829100da0a0236dca2507022daa326c2b314050ece4ef82791c020484403407580f2))) (q (q (ReplayFast.packedGroup 6 0x111480e480190022b4a3a6c74d15950cee19d8a6291bf4084220902891b7424c84c84e71e0d232e465903691b313e427e856309a5234e82e904109d23bda467d00f1dd613a481548cd864e40f43a8445588aa28042c947d58ee620141e144db89b61f5484844298fb220a4214927304ee109432148cba052113480a47ef8a621fbc3a547eba07a1faa464c53109da1d2a463cd65057a09d2462cf3b04fe4042072c0e503ad230613c87c6915b15542ac8bf483a3112c0e84675a0c23cfc7178675209518fe2e2863f11570ddc0ed47d1a1d23d8485980371cc914967cb87d1211e1842071c0e30a49228e2a6854f1451090e00382429143232c47b833d11c5224e91f8c30911326a457f833d159d21f672d813f1e2516962d281da9073099c41c4879a0a62be22eccaaf15ba2a7457285d915e91f5e4d489a1135e46544c347b7934226a43db87d68f171e2c5674877860e0e4c1754083810610ea42dc0970132009a379c65d15d11b1e42d86c70cba1bca42dc6c720e21bca427c8af0df520c6097811684a738a41298f3a86730e2c867432d86720cb44ce47d78f961f5c401480b870a2aca400c9f707162c1a19ac37d06691f5e23e89a48f9715344d747bb83c249223dbc9af06fe267a3c5d2d116011dfe1bf8abc8e9b27c41c58af68e7b03ec08480268e532b7c1c589ea8d331a644d0433f8082062219dc33b15a60ce44d6433b86760cfc4d0472594ae264c1978a5284b3022c12c46fb958a433c56c46f3960226a457f8ae9114227ca363cacf15a6268456a927115911a6607789e88cbb151c400452b817a14aa16bc27905ae069a326c2dd0b5d181e16e836e8bb311ec12645b1a152172c3578606880b108c0a3440383ba038c27c4383a53e0e0c85e840f1c9d0e0e20184051cdd0da61cc82ed05390d9e1b3836914160e0c51445918b8a0dda29acc3122c2051a28bc2870296039a270c65d0aed11a673490ef1eca19d485b445d85120a1c2da9146876749b412b439b8a1213e21bbc5f70d690da61bd838914310d9e1c3838d07022dba13ec27d139a26e419889c286af1a9c099427d84fa0cbc19e8b5685cf0884045823b0a2e0b9a190c7c71c010ba608c932923510ade84c90831e050ace6fe840b1bfa101483d8f0109c241ca006c00d24e90a7e0b5826a851f1e2c1cc41498d0e0522006c00d14cd0a0600381da81271f1c8fc40678baa17647b7406386ee1bcc39e400d80ce0d44033800d00c60a0417f826b0bf6024a140c14d00cd05ae2fd8494820b04142c84127894e13e2049c35703f221dc8d3826b03aa1252046c5db02d5019e4d98067024e018c2ed809318260232049c00d22ba277c17c82ff034a1934049872482d7221c06a87150e1e12aa093c06302d6184c09380670bb600343258d1b0e1e1f6c003824304d63a7411d416b80c6003403381d90c2a2a1c052812713664acc2ed829f0c120de48b5864b0c921c548fb839b14de001c23386970d4605ac23c91ad10c2226c364832b0a6a09ac0b28321060e083e3fc863882d71a0431393171fa1049e0338063024e186c5d5800d1a1a0bfc01f82f9260e192c89587150e320e5c17484fd12a61d3437d4127950e0034033803f01120de4107864b22561c541748393072e47dc326839b14de337c093816b16f1083e03181d98bb61eda033c06708ba4b520c0c4472191019e03180670c362df40c0876f00c635940068f91242217cc61881a12579060603180670c362df422e80630c363594309800d10163e4400392ef018212942348729261a090c1b4836704d616c40b7406788ba019c4d940bb98164c62033c23d00c606041958267041e019c25183e703b1019e11e81810656018c133820f03fa022400682a306ca1a1c05d91e31a4a06843aa87170c9a0bec1a390d7051e156c03382c9056e11fc58b406783c200341bc8a8500ce0acc14040679742019c5d4420f814a02d40318609001a0de41cd800725de0ecc605930d08f20f9c1b490cf07f6105c31c8a65022629bc8d692bf075a2184453802d00ca226c3c287791a8e1b1c364911b0f761a643bf92ad1e510606031800d04d617ec0c0820f240e128c2508b7d237a3e42107c1fd0442022c1b286870176478c24a81a10e721c5c21f83268303088404580a525de0ecc05f8181041d0ece97780850736435c340862708fa124c1d9445d801a0be44d9845d20651c6e37986f7002d0a3e79080ef051d1c462fc91a28da71a1c28846bf81fe009a172c74105c9117617f8294884f405471584012035101e8ae9210853f16e415b829e87670acc596439b92b60b2415b8b1e822f025c08b42e58c860a4214fc5b90566243a14ec6f923e50a3e0068379051e2fdc5ad886917250a064348b0c84af087c050414b8032052a0f4d14f0a31076660592ee837f071c0ec80c282df00041fb40d78c72087c0b7406380c606fc15e8a67053a035a0dfc0d700c62df4533800d152a0d1c139914f045e08c41fb88b481af018c14082bd04ae06fc4ef8a6704de018c5be934d01ae07a4042827506a6029423b91c08503299c0318b7d05020a7c00641a583ea0692140c28104dd06fe03181bf057a00340df803f22560b941d381bf00c62df412b8a67001a0e6c31c8131116a146468b439b85ca06fc0318b7d14ce0ffc1a3842704e50b960df8063057a) (ReplayFast.packedGroup 6 0x153c29b8a3c80bb14c402e86da90b32acc5638db315991a261c48a171c2a1a2455188591541232648090969187099c46148ada6c2110c68d86b500e51f2e3e589a88cbb2a8c4d08ad30eae2b522a9c65d0aa62c02454c635267e10f241dc83b134d228e233893689b7188426d487586d215ca3e8cac9219e2ba2335ca5114aa296c4158a5c8aef15dc3f7866a8deb1bd43e845d184b208ea124c5d1049121ae86788a28a8315645238a4d0a8229023f7c8e5258222b237ace65016e3b1a357c8bd0835021e043850e8ce3214452441d183a237ba062c671018905d637a8174849300c4124453d9f3214f22acc54f0ab114d63b6893a87d31abc1f440dd841a0372228c20708a10cde2fc853482830cdc0a047898de21fba06bc0c101ad19561d288748c7f1bc4464463b8c7618fa16bc1f505ad191e10488a882cb08340b242498bda0922115cc610c8e1dc411546538ca6195443545c3918609ca2dbc6150b95122e2e185b723950a863c48c0c834f0a844a6894f09162b82043c1cb03a6021a0b1c1a702ba058c269497388e640923a9c00d0ea525c62a189f28f1b18dc3c6926290772ba45538e1515d907260e484f8898b151427e407f907601fc262496f955e26b49938afe8e531ca4815496d9496150c603424b940e0baa053c24b014d25ae2a78537148925a63c483748fd30a443f4482f8ebe19a22acc559105d0fa61f4850c92673ac4827844b20bd1d2e3b6875b1275170e61581630e9511b62e1846d1e9a173c7a44035806a4a8a23ac83508e902f605e89329287250c7ac45a38eda168a4b3c76d242113d627a80df09a523a630588e8876b1db416d86ed038e0ed244dc0070a8919ae849866b1ec120be2a18c088d93218444d88e9105e1b2208fc3d5023d259600384668a0702fc96340df81be13f20acc00709bd047e34e811f0a06338c0ac495d892a09ba46cc9df0929100e20188d88cd73c7433590ec8d7715a427e403b807609fc3929042807700ec79f40fd93be03f44034689968e2d541be8a088a7b1aec2498bb0832f065c9b842b185624142244c4890a7a1a224adcedf1dea3bec6fd8e471dad00de13f9077006e39023a5d1cb185616fc3a54947a19e262c5108ced144d042e110808a81fb03f40858320928b1f1c92148718cb221c241ac0b11069198e233866303b5250e13f90848adf421c13f8f5a877703942b741958e720eea0c6c195031a075a4a0c5f70a8924fe5c88b1916ce20ac5c14087810e04aa49ec3090d9e19122e9c75b0e3d170e23685d70ba6428a26cc9ff143e0afc51b44d78b86135c27184d889af135c84c468989121a222d2c7390b491ef684d8ecd0892432a29ec53d0aaa29020f7c8e903dd1d2600787bc8b4b1d043a485a492730bc436784da80773d7c7988f5300763cda41dc6351075136626c908c8d9f1b3c99049378986172a49ac449219918f631e917492671bc4298427184e206ba3c5ca8d21122b1a394d00f09ba408a1c4c78b07122e941c68a2287130e241c38a4c8b3f1d6c38e44fb87320bd414e43f780360fda03ec07d0b3d0fce14e808518290fc61f883f30b7a13ea18ac3150e5124c655288af15ba2564562492f801a11ca496c23d035d24ae4d7937d15a924a64d48acf065e2aaa493d315134502ce09780b28cb707b432d43ef8d3a31a2059c0b307dd249613981ae80ff01fc0eb4883958e2a344418acc8f3f0c1407287de86db1e7c1b64923a02a40dc2239020924306cc845491f8e3213f243bc877061501760e6805c923b159c391491b86064d6c18543d18bba0f4246fc8df202924662f081ac922f010c8e249138eda192a300d1bd0c011e9e1da915084b707148bf416f8bf205ba129c7db0c950946129825104b6094a300ce9507e234d43008328881f19f41ec44098f4e103c73384091c7d103e207840b212924461e088da921f0a44192490d81ca0baa485c783222615c234ac1dd26e11a3e99084f68b571a542d5868e8d7f043c35f49098cc2241e24f868084a309447064905895a1912069c0d101a63fda480cff921e618bc79048fd920223f45cb838516cd240647e838b06fa2dd2344c68914691dfe580877f159d1c967f8908d20fa00ec7e146db817a14c20cbc00703b9063e0cb818f03ad0b963a482e48c2300e48fe447d88fa2b8a072c0e101c9149666e86db1571139e301807301a9136e292861109ce136a2cec1630b390ef680683bd1202111c753459d8ac60692219c59d09f2171421984d287c30f8439249038a1e144c2768739242124068068ea28e531ca456248ff9d363f4a392c86703b51886686854487430e8408c815524790cb61968724866716f42da8620865b0cb45518333134110fe185843f060d084e109909489af135c87148fd942228ec1bf8a1e91f7176c31085bd0f6123e618e83068fd70a443f5442f885e1ec247bc4fd09f2156c26948f59a1a01ca44fc89f11ea3d1c2258e7c91eb111c2248e84913f3a047a184531ea9161605f85848eaf1d5c44f48e1801a2382317c0390c5d160e31985828f031acc3c0469183ce449232fc65f0d210d2609283488abb1db42ae42598442096244fc337113d23a63af92e0889f0e9c227442f8c6210ba3e0d03d0f81239e808901d088240921b1c35d06c522b645685531499239696088ad1469238e81284459d52)) (q (ReplayFast.packedGroup 6 0x340fd80a100ee0dbc8318a17157207cc3af8a8d15462acc32c869d070a2b5439185670ac2284c1cf8acc816701fc17782f9007e17bc195820700fe00fc17c835305de333c1318213018202fc6868149041e054c05984a3094208e40b691870c8a038c2cb88db030243aa11cc1fb0dc20c52059c20f0292343406080bf08f202243b88227012e08e408b812b0166271c1f584a48473142c3224227801a0e240fd85490e7614ec077908082a71c8c8ec8189044e128c2b58152844f062431c8113041e052406080bf08f2088c04b856502562412111c1fb0a76284a109c0c1016a05241098079050e235c0e5816104ad084e4ad904709d241ba100c09709fa0664095840283f700342a589e880bb072c02e40fd801a023e4368ada80ff023c32580c703f6023c02391670826128c2f1807f040e0be407e84790e16084c0ca84f71a2a144c258889918260bbc0018635001a083c10089328427031c023916708261c2c276850f1cc60d1c1a980f883f7023c325807f03f613f2100ca131572285c0f98ced159507ee04785e300fe031c38687130ace158422193610c92346c31a81fb029f127c0a741fba6c2110c063834d094a071423b84f90cc60fdc269414f89f2107c331814e811f003410985e5008e01fc10382f901fa031c38589df04c60cac1a3835305de083c83181fb1002023c15e800d08f2128c209838909ee12c4676874d08d61504875408f801a17940238479047a02d429984ed079e03ac1fd84a3082615cc4e3808f0fbe1a247908e6900d642dc10080d3138207520fdc00d08f2024c39185670ac212e429983cf0ca2284c50b8ab9093e1d840fd85928433202c56a421384c601fc26a90ef212e39a41248f9c841f00340498d7e83f707cc0fcc60f10b907ce00682bf13c60df454541d58762013c3bb419b893e3d8a0a7c7a307f1051e4a389f280ff277c03f82f9100d041600686fa80ff333c195834706a60be410e82ef020a192c686870b13be031c25c814f03fa128c25082db26c201fc0a3818d916a22bc544414f831a277c0638649069a129431a81c5029e11da0c6c9df083e192431a814f803a15142b880f90a0a141a082c0c7199e1c2c4ef814f033607f425180c3020a06320cdcccf14f21fbc961418d999e277c006836f01361eac84b88fd142e0aac30581fa829f1c2c4ef80c70972053c0fe84a301ce054a0a7c9df0972053c3914153801a418c3a28a1713de2ae43058212829f15c400692cb20c6148432289ee829b003434c82bf133603bc4f14149801a25da081c09313562bf4581913515a1029e27085708127024c08180a681ef105c15140a7814e07544a440a781ee024c053814904f2066c0a64149814e024c07b809903f220941d940a7812603dc04b809903f20d440538279020620f2053c09301ee029c04b809903f2066c41e835508c1040612a87d081ef029c0498311018e380438580ab015a3bc41e8810101ee048c3da85c90f62073c87d40a78126029c081814e82870d944ae40a78472024c04b809903f2029c08183510b2209e441e40a78472024c04b8099014e040c39781428247067c460818c81f3110c9b082b4814f024c3fb827503e6010c07b80f9014e048c42d40f9812603dc080820f014f251449d40938126029c0a94093829209e405380c7043200f407c8092829307e405382fb02910866053814f83f20522082d33d0446039a053c00708fa07e48d391790432029c20b816e814f07e423e814f035e04948d3829f06ee08e423e81af0fee05340fc82270622096c082807b04c2022410c83d122f2469c23c8265043a0bdc17f836f085a128426c862b16a6184c26f87890a66029c4a6800d13de459494583a91042183e429885889b30dbc07a84df014e253400689ef07821c92216c50320f2297a1bbc47d035e07e40a78125234e0a7c23e81af0432186c30a8619093e128c11c87f7029a07e4113831104b6041403d814f04c20f44304812522f2469c23c826505ee0bfc114842d0c96110c68684df06ee1e242a2848909ae136405389ef070e24fa216c0a7142e29bc509800d13de2ae42a38da5001a1f3c21686c8814f41948258e2f1a723fa48029043014e3dfa1e8c41907a10c5645783150dde1db438e421988fa06bc0fc814f024a45e48d3814d062209cc13a82f705fe4d3436b81af04ea333c20f8219129a0b2c5bf8bc515b9086620f82188aa7154c379459185f61cbc41e43e18b220f82253c7170526129c1bb43b98f7a2c941dc4557a3420f2c307826e853f0a7c13a454ba71a27d22a4c5570a9615244fc497795262baa0a8c69d1545026e56b8aa5158a2b744f5809b15bd019e0338150827b401c7f58f8120d604f483345579602155c4f9496984f225a24bacac713da0df455b41b195562b3c57f81b115b225c657e860b15fd11be23790a10b9e429210cc21904e5253e0038256929b22bc8e48314924324847ae460384de0f9c605452786460c9c30192048107149c0414945840e2512331c5050cc524ee137820912891df62ea877c869b0d34063423983f211f411c493792e22be2456c44b2191132e32593610ba50d361a680c28497192c2218c13049511f61a881ae845722b4115425584aa11f457e422b8996035411549018c960e2483448e58a86301236dc64b1e4a41a40bd84588a63) (q (ReplayFast.packedGroup 6 0x3411183ab0ffe1eb40c28157152e0afc57d42138832105402083d30d0e435c0068d0d12c209540fe92b704ad08361f09174831f04141fd8353068e000c13484a30ee202942bb812789fa13e409385730a4612f4455415183fa02bc25080ca820b000c08280c708f20d4c1a3837904d218241958093001a083c0af818f015e1284700865104920b9c435880302a22a020c7c0c708f21c2c1a983e705aa125c1a3837904d2182419591c1028602b40e78c310a26063c3f241a38bba0f3a0c7c5dd2595041600181050d0e0d940ba8d6506a60f9c16a834706f2099c13480b5001a083c0af81a303ea063c0d08d251126073c109820c834709a41bc834706a600341338d0d041e057c1f38c0b06ca359416a80b506d245bc3408c310346084c43a820c82bf057c56e4213891e11ec571420d94f6397c1b08de111c1068e147873723c504160018d6506a60de41338269065611e40d18603041a13f40828911029108360d08874834703040018d6506a60f9c16a84a1066e00347c88d7a8287003410785d902be050c5468ad11546196464c41438d4621a455440fd8c9218d44844003829a000c1a383530426083417682991a1a0cfc0fa81a30132025c1bb81910aca15b433f80fd26c203e499c928d0eba1a0420240fd83ea068c1bb81430812108c07e41438ada07d487e85b302850dde2cd83430e46110c175433f829a031c001833f257a4d841a3836f847609ba19fc299029a343410982ed068e1c8c95e895323da1c7439c836f0842108c6b7833f00821a04050807906ea4c8417585bf0da60fe21b7c29904260bb41a38003029a4a0c1a98093001a09bc110886d03622bf458189ab155a0a1c32d43558976250a03ac00d012627d44fb89e5130e01d44f9434d95b6124c56c43119db237f40268e090f0e37f20d1c1f5051a068a174c47f15cd0b9e4b88aab15fe25645674287891a123c57e4133889a0a1a02cc05902650b167368f691caa3e7a143cf891e963954722421380060534184868706ca031c0ba800d018e09bc1a3823b056216cc110837906a6024c41c913707fe084a0a6c00304de0a641438309068e053422193610476003c00c801b256247b4175866513be0dd215ac66513bd0a66325814c850f0d1c0a6800304de0aac00c828713be4d8424a864b22ba0de414c832b06a60e4c15a849f169248548f8849f13be069423c83bf03be00340fd810304b6034c3b2880312c6115215ac47905690a1e0a680030c960a1c13742b584de0884195835302a50aae16284e704750a660a684a100060a64773864b0eda4d840fe834706120aac46c826e855702fc137865507750a660a6864b0e2a101a143c715068e0e5c95e82e684c319bc3c38e8884b72a645708af9126e20ac55e4249953a090656982bf160508e60d2828e84472b545688ac713d24894566421d916a06c2109cadd154a2b142e389a284032a7c56a82bf160907269c08ad08363024c5528add15b2268c03a8ada83031f5c40083891c2a27945308aa282c72ab4581865b15f9054e049800d02a6040a0afcaa510d22b120a6c003029a09ba0a9c1b1219e2b4c55189a108b62b120a6c2b10101023e328814d0aaa25bc17487a11555020605a846880ff25ac4b640238ce2214447240038656081c131807f011200fc01185e3068e0d4c17c82ef1a1a000c1b285af0102054c90b808f0d020efc3259361122a18fc0aec00d04aa038a0a9c5750ada192a047c3650b5e485c340808e816725d40598a0f06f62872059c381070e2d92047c4d50d0e192c9b082570e96077c006820f03f609540478a170a4a284c0f9857b235a2a345518ab3158e0e8442e408fa0b241047be82491c59020603f802305f20bbc1318d0d06560d1c1a9800306ca1a1c01f928d010207d42ba8d250c9615ac04784bb0291020690b8681251a1a1c12b81fd001a052412a84ba8007178c68692b3007e081c23c80bf01821924325800308864d8431a80810e9602cc8b3849f0826054c2b6816d02c613da0a9c3bf0112095c0e5863f01c700340fd80d308b2208441388530f5e21646808a8b057e2afa069c54f126d02ce221864b018202fc049820104ae02840a5839b098902062f186490c6a110c3258d0d256600fc1038ccf0102414c059819102ba065426884db029102ce04b864b0c7215d409580f88103030412b811308f202d40068149041e07ec077895b142e149411181f31e16128c562402380fe00fc131820705f20d4c177802306ca1a1c04080d3016615d41eb84ed01d6216a059cd0d06ca16bc46b86871ade1a04006825703fa09540598ab903e623fc54640d381a605c420488c881a713541b285af1a1a00343438257014207f48e982551cbe436c0598ab9053209247ca40b3801a09040814081999e0202047c4230a790206011800d01021024047402385de08741a9834705f201fc01f8263040e08f419580b301c617bc1e78413093e128c06080bf08f2204c1e783fb077e00341078153004605b4966906301a615d42e6815e81a705c426a856d09da1dfc05a873b075a480406988a7005a03cc651806482db025c08b812b138d054e686809303f6028412b8651029616c423586430dd615cc2ac89010e76164c42f88230db5038e2f780e30d7613f404b8d0d018202fc2b6856303321dc409581c881c7) (ReplayFast.packedGroup 6 0x3412a41058076000c17e834700c609e401e806703fa07d4050807900f64bbc04782551a1a1a02080c287069901b601d800300c609e403681f500cd01b6001834700da0bf49b087fb04dd01b6036800300760bf40318279007a09bc03381f5014201e441c92ef04de08841a3934d112206c2036c0030076018c13c81fd00cf00f434380cb0242095a01dc00305fa0bc41a3806304f200f411e8479017e0304033806d020209bc90385db18261924221916b07ce0fec20b808f033a04340b691cb09ae003401d410181820d1c3fc9361092901b603380c1017e000c1a3806304f200f40368267240e040430c8615082e127c0828097033a04340b687230ee208340a4848b09ad0416031806701d201b2080c26705fa057c301853325de1c8c074810d0aa5029658882bf16d101b60338003017e03040ee82fd068e018c13c803d012609bc3fc863900a6009c42d84b50a3e01ec03680a5014f0ac420f40a589e20fa411d406d894a4d34459847680cf030400182fd068e128c3fc806726c2221c4ae406780060bf41a3806300ce128c07a92070ff218e413c803d00da025c0ce810d0256472c26b814880db019c90384a302a24af42c28c3125de01b2033c4a302a202d413791bd08d1018e17d800386a6018c001826900ce031c1688479014a1ec41f384a3014d02960018067018e018c16880a501d311e413480a7868e023a052c00300c6019c063870b13be07f425181d707ce02b40e780c709460324618826906560d1c06480c7094611e438582d12596468448e81fb041e003430491a1120617640a1831503921d343af8849158e0c4c573406780c6000c1348609020218640828067014a0d94343817506ca346c19583470612092c4a982d70a6600340538147011902960808003018202fc23c806300ce09a430c8615020a304c2218279068e0c2407282eb0542023e006808d03f6153c0a3808e80cf041400181010c2a1864031827904d21824195834700ce1c8c932859f0a661d5405280a7801a02340478255092604ec4b08af31606047c55640a588f2023e006808d041e07b4099859280cf000c134826700c604040828347065608f430c8615011e058c033868706ca05d43b8830907f609e405a800d011a061405281f510b64664074825506222482052c347014a029a0c2c0b50aea07ec2a782c482c710540068d0d12c2095486b408f8112182423c9207017e03043b8830904f2003468682c70776023410785cb0dee076c0b18697011e14cc6349142811f023439d820f09fa0d0c04782270291041608084a3114a000c031810103fa128c91f861904f2099c134823d030a026416b885b0ad20f4c033830901d204120c2c0630006040430c8615030a09e43b6859e830b07ec2518151001a418c86b81c908fe0ba41c58ac6820b0fec05a831109f20522080c00307ce1ec408281010a66018c133826902be0d943438c0b04d20c241a380f5030a02bc0cc895305d6187c5038572830b0f9c3d8826925de099c29e917516bd057e1a384790c064bbc107808d03da163c099c13310c1051e53781418eca2c0a099c1632286050442a41058006359413483e702021ec4033815103fa018c13c8267047a02d41a3830902660d94343889302ea041442d856901d2052418882b307820ada082c26907ce1ec460592ef020904ce00183e71816000c1f38d6502021ec4031834704d2165c977810522aa24f40a441059aca0f9c3d88151257a30c4036c20f00da3e4418a406d80da057a080c00307ce018c6b28269068e302c18484fd12720522047c149041e07ec07788dd011b0034567888115f9018e001826704d21824195834706a6018c1cb8d0d0726023c0638479020a0234251849f001a083c0fd8379026604042aa80ef1e421c6478e413386f213f429985610526096c34b907118d22b4a046c3790c120cac04983e7011a0a2488881330ca224c410781fb05ce153c8388aa307de2b4a099c1fd05b6032421c92ca820b031c23c870b1a1a0e4c1cb83790c12024c2ee84190c3a03d4046845d2342068c2fb911100260a4c38884f70962134c1da8651028e24c4173854f20e21ecc546408f8006018c6868393072e0d4c1a38269047a0cac0448105011e4a0c099895306f207ec107800d07f602241aa825523a604ec34092cd08661ea40a4413386f2003410781fb03c2057c0c28287026506160fe8e710dc20522047c32b000609a41a98063020a34341c9839712a602241a38379047a11e4060818507f6128c20b818f0126003410781fb020605243d480ef011e17f4787418f89fa13e42b08293094e0e6c06b418588f20e4c1cb837901ea003410781fb03c20614099815e830b35f416d85c1029104ce173854f10062c9a082cd0d07260e5c0108953240e35942ee841500820f4c6b7836508ea185431f920725060efc044815c80c704140018063018e106413486190c2a192c24f89df25aa4b2c77f8867031e08e470081150b3a1484093c64502910296052812680c7000c08286190c96084c03181a109fa052411688da80c70cac001826904ce0d1c1a982ed020a186432582131a1a083c0068067011218541fd8379012602d41cc92bd004207ec0c781e106ca1a1c20d90d700c604cc0428681117a09540fe91e30eaa0614346814901de162c32e418583f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc8b583650a5e0034107815d04aa04343d24103810e023c39c87370e7e1dac38a876d088645ac2ed8c13035e09e407e80f700064d8420b8419017e030427e87f90a5e18e427a812f02a635ac11d80e3801a07ec06980e281ef031c20b84190e16277c289852f09e9023e043860923ee023c2ed8c1308861ec42e480fd09960de40d7861b01ee003412a810303f60234107854f0d361ecc54840f7810e0e5c265408f8886176c10485fb0b9618d448487970442022c3e481db010e1c7c8fb83970726023c07b86a90d660c6c8728265045e0c1c087827b033506ce006808d03f609542a7856e833713d420c800d03f6095406990d2829f09540a0c0930a52189c19e814e81ef176c2fd82090b9603dc07cc61b035d03de8c686350442022c10485db21ca08ac1338307021e0aac9a68019257a1d744208093001a11cc1de408f8bf6176c17a81650d1d021e38687190e2609e4047822104b2022c04385db028203dc20b8d1b035e099430d830b0606043c277816501f208ec00c875c82830884045870d0e26099c3d386cd0c4103de043870d0e26023c12c87190ada06bc2ed8d1b04ca031c95e823b02ca0c0a043c087083e021c22187190e26023c13c870d00b7016c110808b04b2108c0cd814111461acc11d4087888615b42b3871901ee1b5c04782790bc20f1c4078c131212021c02d8413036602cc82a82cb029e0952043c08f0442022c38985e10c92119c68d8c1301ee203c27684f3078e1b5c38c870d04b209e42b6808701f2059418240878d661fec04340f7811e0884045870d0e26096401180f71c0e1f6c11a40f78442022c310809306360d62047d36101ee1c642b685610e1a159c29981af011e12446af82731826346c8b582cd01c709ac0498651001a023410782550b1e071c42e847310520b0c44180e3226a44ec08141c7801a163c42e88291106200c10d80e3056a08a2071c1f30a49023e01181c7074a0a8c0df919908f20224047853f01c5023e01182a308f20e9c30d8269011d075e003842e81ef06bc2b380f703ae13bc22182730e3209e42ed841722d62424609826b05ee047c3a941d78e3203dc0d7856104e6105427c85db1a360c1460d93230a0a1512059c5250166285c23f8a42829f189c16487f281ef1c343898d0d0ada1c640b480f7098615842b3814f077e104c2f08365018e022499c92b30d0225a40ae414f8e2605a407b870d098610bc21181471826127c23c84430e261c642b0870d0a66053c17e82f10d964764006866a81ef024c1d3835901ee4bfa0b4c0070045053e0a7842280fb09e428b807d02d20db411241d183c207944d041b382d246ea03ec14b00f900be1858303007a00bc0ce809318ad06c62d2850c835313a433b418f84ca21ba0c6c13126990616006866715b506063e687f482db009c11782ea82c706fc011415f81b218e20a9c2791062407a0a3c14124e9050e26a91c709ad05062ed85e30236178c2ed813b835e042e011810b04dd04ce003803682471cfc3a3871e824300dc08dc275035d04261ec8356820b067434a40ff8ce603442d340178fb61ba43758017102903be70784850fda091a074c4bf035d039e00686f481771abc211409181760afc04840c995a202ee04982d91559029e3538514814b052410780ef03f5026e05d8b6280eb019c961406d958e2b145468aa3049a2b2a033d09708a63b2a031c55b097a19b42d087411059012e33c86ce8093261c4f989e51c2a27da01dc70b01cd00de0d7802386a6000a004c7610281000e00180090076031c23c870b13be0bf41a382fb0016008c3d883e70946023a014c0450345008e001803b0012277c38582fb001609e41a380c705fa03a40fe84a303ae0f9c05580ad039e1afc2ab92ca801300ec063800305f609e401d800901f604241904009801a002400182fd068e024c011874926c20dba011c00900060bf41a3803b0c96343401180f909de09bc38582b10a1d008e17d864b032a0bc417e80ff04f2043c3e380290f1a47649b084d5068e08f419580b504de277c158823b0092012c1fd849f11524854011846d0772227c3e2803703660742011c47901da2104286802280970bf41378221021e0d1c8b3821c8047024c05a86f50cea01fc53780230a6e14c42a7811b1319008e01184ff014a150c1be8b9e805307f4061400980060bec01d89df0e160024005c1f5035203ec08481228013000c17e826f044200ec17d800d13be11e4178834701da08f4195809300c60fec251849f00ce147c3a4883b00ea15544b7806d0e4612e42b8809b08da002428391810879002653780930ca202d41e28521005229cc1308e890d7a19bc10880b314261494004800b009e012c34187b90ca6353a04dc0b5082611a2036c1810d8d019e24f870b05fa09bc17d80670e4621ec27984ef0a22230a033c2fd05f600341a3826f04420cac05384a308f2024c05a8413030219d2031c00305fa09bc110803b05f600344ef847905e20d1c076832b0126019c873806d0e4612e4299809b02a6213c031896e8137032424091bd26860632036c00d04de088404d806d019246f445a406d812606040a9406793be09e404980ff021e1f1c06181fd02a625340c084b9142e018e40485248077018c13c8003068e0bf401d806d020a34348b588a500ce1a040fa808f023f) (ReplayFast.packedGroup 6 0xe8c438403385f200fc00680af017e011c2f28033016e0f4c95b8254806702fc0198207007e1f1c0e681d305e603ac0238f19001a022c2f28093016e0e5c1e992b70f4a1f2a05bc03f0c19022e8138e5b1e2604fc107404783a60bcc023918b04ca0c8c103803f0f8e00cc0e680eb06f2003405680af017e024c04585e9117a11cc260814906e606840528eec812b233c0a4408b883601ae1fe8d7a80bf12444934047924a017c00680bf269a011a02fc2f3040e00fc3e3800d015a02bc05f81d3038a0e742938231229e0fe4023c41d07fe35ea019c207007e1f1c07d860c804b09948c54023906a11c2002c1db000a08440be8023006617940e3802506ba3f62012c033199e135400285e5038e05f4109867304220774106802d01a2008c71d87e3019a1e6444580f302e243bc2e78693071a3f640128d6f219100ce002803f042605f401181dd08de00cc02f806b008e38ec3f187990b59011e002817d042619cc108820d004607741ad835d02fe3f842068047070a18ba02fc21303ba13a4108820d005a05f4068820500460254045804d00be03346ff8e3b061a0d7405b835b02fd02de7e581231ee5017e274802d0f222014078805f0351022e1d780d1040a1dcc3bd879111161f840454095875e013c20087d48067008c84b4005804607740be820d0422084c002846f212e02540bd80d109d2184401988b5081a085c49a93351fc10256339802d01a23b4475d84e9081a06cc30883c3008e05e440287012476058a023c40d037d00162f28047079e0fec109821103ba0834016802301c63c6407f8ecb21c205ec60c87950f261e3c3bc800d016e097c04a8005005503fe01190ee81c7333c26a821304220774106802d02fa008c17c80e321d61c0c07f85cf21dd084e01190f28423008c17c9062841b008c73441bf807213a4108417f84da071a0bec2ef00463fe20b1c0cd1c75048e1319114811713a404540e381c605fc0bd8ece81c73ad40be9068813f236c15284e521d900ce0bd803301a219cc1ae82ad01e5022e2ea80d10ce612a2011c1af24ea038c0a6809f0bc6077417c82ef04d2008c324808b189e35646228c2d184a309c31485ed075e17541b140e3808e459c0df909e813f49d40a680b5013e08340ee82f905de192c0b1920904d2008c6ac81230426038c2b684e90291084e2af808a82c7027c17c82fd05a1027e04f8163035d08463be84c6813f48240b4809e841b427c106816382c649d2106cbab03cb048493a41e186a606ba0d9c5cf0365077617e81dd1e4106ce38184e3036507762f181af043607741e7927503b60bf40f041dd835e076c17e81dd24ea078605a8023029a022c6ac8c8b195a391c60f41dd835e49d40dfc023024206fa0edc269035d071e2f5931b004646220d9c6931dba22c20c0c6b70b55057e043864a81b7036c9b84135850606041c7402581a219cc01240db81b6057c09a415d8e9e05720d5c0070b0905b63b6816c816302c424d41a58f3e0c2a0cdc21b08a1045e0fa8116831f0d3c1a24177801a35ea0b6c6ed12bd0576354858882af18642db414d828e304a09ec44322d61f24340413b8cc21a02097c5df031d048694680370c95042e15f8ad281ab176c2fa861d12820352069c0d303f5040e8a781651d2903de84e8e6d080242ea071d31b01160e947fd8cfd001a05da06fd18310f1002e16889df0e16002a059c0411e8901fe1fd841909aa003412888c4809300dc00dc9df000703dc043805b0246000c06f819504f200dc049814726c2110c3248c130e9603f431a926f242a13d41e38103213e008c0d5801b084211e403f8221009208bc72e87c080930034024407f888613d4071909e80370fec20991ef07f20f24059832900360b2c175807e8207048c09040f7810e016c0918003032a00dc09080f7122e427c27e40f7a6c2038c063870b0a260fac209899905ee13f2071c02304e5016e02d81af00061c548fb8037010e06fc04785e305fe19240d28635242a0bfc00681fb01a6083c8178f1d027e3992024c4730092034c817405b806e058c0d74037806e000c02d82ff05f6046a02dc037072e254c221800300b60e9c071887725fe0e9c049810b06b1038e01b8397074e4af49b0823b0006345c904405b806e016c1cb8953010e110c1e3912b101e485400188f50be213dc28285090bfd023e011827480b7000c01b808700b613f40d782ff04dd016e001841f041200dc22180030e2a1c3c02d407f80fe04f201bc2790006021c047803701c6178c17e920909961cfc0a640e3811e000c09d40dfa1aa215a01bc08f054600da047c0030236023c48a8003010e0d942f1887304e6086c34382a3032a09e49b0844302ea19243ad80fd0476266431a852f0f820bdc04b800d041e07ec12a80d310fa409a047c00304f2021c23c84a3093e02fc06093610886375c08d85e32412086c60984cb0eb609cc33287550e7e037c182808f0119037e072890d02da0c7410f408f801a022407687f9021a48540fd88b702ae055455d4003811e1c5413c876d0ed61cfc39b87390bb6021c26a83fb26c2110c8b58c13035e03f411e800301ee040c097841501be13f43fc852f09ea0fac42d80e304ca06ca097c103010e023c39c87370e7e1dac38a876d088645ac2ed8c13035e09e407e80f708360f1c33283bf0112)) (q (ReplayFast.packedGroup 6 0x1bc011815f028e346c0bf841f023603340818505099d040e0d7821b0ae209e40a388bf1bba02f2065c15f18ca333c8224033804e192a011c91323ee49d2010c5dd21fa17740198d6f1aca0084903927506ca032c84f86150c7e255c0208005097e050c343894f03fa01e40498023020615cc686875b0c861fa4006825512e5040e019920724ea032c02080050d0e253c0fe80230206003410782550f49040e2ee80331ade3594010920724ea0d94065909f0c2a18fc0a180410d0e253c0fe895700f20bfc08e872301d6150482f40cba4ea050c0208033240e1a1c4a781fd12ae01e495e80211ade008c2ee80cb241e13c4295811f2632034c87540cb835e49d40198d65240e255c03c92bd004235bc1b284150bba18540b480bb0c7e0c2c081823b060e0c2c6b5843f05ca306c68681bf09ed00ce90392750d0e0d940fa810d02c6032c0ac803302a608240b5923510b60d1c16f830682b349d401192071aca4adc0fa800d04aa1a1c1b28163021a024c13c80cd10b60b7c0b58153000a427c25f897282a702ec0d7414380c2192a08ec4cd24de055a059c2e50649008e0a182c1240e359420a8041016604740114143a40e359420a8d0d12c1040e3258061197502e605c839880774c3401d40078b8a072c0e9812b000e0a141ba40fb95ca269406fc33d158d037674a8231020501962e788b8809b4ae41c8864c80573dd411e8e29009a00ac3c2911b1616406420a841701b900ae1fd8065005600c475481e5202103768b588e6817705a4135409f812e191c8958210813713540ac8644808f0c5c18f826a8027004c023409580264a52047c8b5083e05da027c0dd1199009e93a808f072e02541ca804f03ea009c05f8097013209e439180cd032a110c0d78589000d0256099804f072e09e4013818b036607d404780bf02a6166c42d8053021a06bc1358ccf0e46110c0a18148811f009c02781a1033a15b404b809904f202fc0cc808f0aca07d4095817d024d023e9038ccf00c704cc08d404f80c6013c0cf800a809f013c700406b8b72003421a4063872e0b42013c027018d013e1cb9104804f06bc0138061237e15b487e8ccf0bba023a013c06b14ee02b402780630136025404b8099087618f42b28027017502568298a77015a013c031809b012e1cf41cb809f035e29dc0b49183011a083c0f6800d24f20734031804f0aea14cc2b68149012a234c1d481f90b1d027e53b8099009e018c04d87c7261a0b8c85f406b94ee026403180ad013e068c618800d00d5027e53b80ad00c6027c1fa8605035e02de137800504e5027e04f9259175615b48df409f87fe05da04dd1830b9216ec103827922ea19240d09053013623bc47892ed11d9018e0fa8062809f07d40278063815e032a027d183023d00e646d809f016e3c7201ac0630e721cdc07d40139b9600e463b81730026356c2248d8880271b0c2f08013093a106420983fb1ae616042bf803507b60f740278c46806b1784408881b1896304c67940138026356c01c8035089231da037c7130c9500d60b98d888027374401c80df02e600d40768e6322ce0af4009806f19a21ec432583e7088618cc121834510ed01be037800d113901be3df887f0f72206491984d50bc222643258c130dfa16ac35b83e71b1e312c67c4035806a246462a40358bc216042be82bd035a32bc64e8c890f6223ec03785d7182618a411e8c8d08620a5c01a881e81bf2464654803902e60af42f080df035236242258dbe835331b462c8c1d14ea1ee440c8c4b1826317206fc03902e60af48b38f6718ee17846e8857d01be36b40dc81a9108a20dc65e41a98afa06e4422883f0f361f0c40d8c1914ea312c65a8ac3196505ce31a81470c91037e0b98c3881ab1dbc42140398af649d432580390c6a375c99c916b0c92178c06a855d0119035600684a1011e0aec57e4039a4ea192c03080930072003406f80d50e42029464b40d587be15f42bf857b15e22efc57c4039a4ea00e40608dd10c9615ec06a8d7d011903562c080d5035212841f641a98af6003457440d58c96024c2bd80d50e42460c04640d589d232a201cc64b24ea018436880390e4d01869468037175500e693a80931ba200e427184dd09d21c1c3628ec100c100e60a686ff18962064402881d224e21fc40f87c31ba2192c37e9275012612dc36284470e0e4574760862d00c200e40d485ab112a0fec35b86d901aa48240b487090d821c1206fc57d0af6037a108c7f90615009e01384c90a5906960fa873d02d20692106c75925c908160b48624800f001c486407d800e01f20ffc0072361023e003808e8017001c00540d5800e0352082c007020906c600381b082a7001c0a9403b800e00ea0eec007053d06660038198834b001c0d2416f800e05ba072c00701c9045e003811683b7001c3104073800e01ca0e3c00711e90716003863a837f001c14940d7800e035a0b5c00702d506ce00386388327001c14d4053800e014a0bfc007049d05d600381748003001c000417d800e12b20bdc007095505e6003821e82c7001c1eb4123800e07fa07fc0070a1503ee95784bd1f1903ce003818b0e7a064c00040b789ca02da075c36701d503c6049927481d707ec19a821881b7001c06d40e39fde0b4c06640d188c60fc2066c309000a0c1205bc4e31e45022e13290e4808f) (ReplayFast.packedGroup 6 0x60c5718477084a02149138afb01620a743ef83990cf5040616982dd1b2e2afa07ec3a901bd03c605a9274814b03c456880df075206bc575854701ce012c68688f313560cbc55691e710c2217442f884d0fb2214c8bd8017160a0294342868b01fa0edc55f40fd95361aa41ad85a9236e0b740898af3064a088407e81010a021cc434f810315f61be414e873504ee07ec15781b70d55040e28e851b036e08cc1574101896212cc1f98afa81fb1cac371850115f612c41f940a591e634340d780e715a2037c1978aad002e2c14575854724ea479c43088470752376c07e86dd0dca12c455f84eb0e6a029207ed1e710be223c6ed82150dca2bec55f82dd07e5039e5818ad101c3037c93a833d041d037e025801a81b7149455f802706fe2c1206cc8b500024b2a069c4a30b450336354834b25e5008620d80210841032e122801a8193083c0dd40c388f2031a060c109050102f6049816906b1011e2a691728007178432586d5018e0d9400190fc8003118c252808300e216642cb80010325010e31b8de5051100560f480508013043c0044011801a0802004d275026606bc6868043008a00f400a800f04ea09ac11085fb017a49d4063870b04760524046801b018205dc00486170d520f940918045002a004400785a90e7a0bd407583c12085002601e80c701261824006800900e6090423c820f233a218c442800d067a2b44023882e8183083c00d8479012606bc686800d0c36186424f801d001201cc8ce87e900ea4b2c42e80710852037c57240bd835e010c13a826b008a00f4008800f24ea17ec68680c702a2128c11d80bd0382221a05ec0752596165c09b843d07b216d40bd40a3801a092204ec40d1cd1022e0498087801a11cc00d407f82d2006a034c7630ebe2b4202ed2750047004c049801b0e261c3401186d720f2210c30483d9001a0324493805d041e17cc030c48f00c1017604980270ca2040449480c9041e01a404880478cb22a32011c093003624bc00980470ace48cc38985f300460f9c049801b0c02003445a8d26808f008c31a801307ce1c4c4b286310b8a16d400d8719029a00bc3598047059e14644924047804e09e409d853d00fe27243998a168047006c38c86490bb6178c0ed802f06060c7c1384013803603a40a38d1b028e024c01380230ca2011c043814d0e3209e438685330dfa226c34b802f05221ab4485863501fa017403f80130a4901fe0a7905480bb024c4448a1302824152009c765241a2194006807304aa004c7e8905521820afc1af8134805f024c497402b8142052c4a7401b9c5240cc017801b206200ac097807f2022003402e877522d24acc80e8fad036a1f7454787d30c9621fc0ec86fd206a0f040c0402b805e01fc808800d00ba006c8188775206645a49048023004a4acc80e861b036a11040158a9d153207bc54d402fa066006c818808b204a01fc808802f07f606bc200826b203217ec2c18483269a094c443402fa06a017403f9011001a3cec128827f09aa138c817915d005d022e03f9011001a3cec128805d08f2102c13f844d11ce40bc31a9331037901fe00d903100420176819801b20623aa48b5864b203a238c02e8fd4803740cc304801b204a01fc0458423101e1112045c01b204a182455a818480ff182400d8ab5204a003468681850116108c011807f0139006e00d9011081a182400680a31af5006e05e801b057902f6304811a814749d4045c08b084643e475481212065022e00e903280df070c18c80a300de072c47c816a80df06bc037868724e901fe8e981a680df02f4045826501b201bc02b831903a6070c104927500fe216c0cb40bd83a6070c0619274811700a418c808b1c52404480c840102ed022e0c6851880df0c642fd814504ca072c0e1812503b900d62ad803480c302440364039817a0184045876f00de481c68680c1007207f44ef840f02d500e620c85dd079e01bc03080c1001e19f401c40c180de106415e826a817b01bc20c85dd00c2022c1e7801506661a94979408b835e018420c84af0c261294057806f0bba0f3c00782bd035a481c1358e0104760d1421f4073a5f62a72030c06f08320182037c41903c2081493a4061857a177487a405d883217741e7801508861f2400782bd035e22640ec8633031e1dac12185d104d500e625792f30ede1aa42e8401d8036192c01c805d028e192431a80470039017620b81af093e030401389250236170c9a6803f0262253a01cc64b0092011c00d81470c9218d4325809300de006c20f864b008e018401c81af0c36051c68d844326c2017405d40398c960bfc48f803880c3006c0a386490c6a192c049804700c20124185806f803a009c06d4061808e192c00d81470c9218d401381af0126086c00e8953006e044401cc0390291006e325806f199e49d4030801a80df1064209864b24ea018440780470046009c00689df242a034c073405d872601cc38a830702ca21dc99086b501c2143a023c047009704cc93a4047a4ea05348ae80330046057c2b88783028e192431a8d1b00de05fc13c844326c2192c04981af00961d2402e821b008d017635c80bc808f06bc18180471235012e93a803322ba192c06580e9035e008c0af81470c9218d49b08103082e41148ae814d0c9218d4325870d011609e42b880cd0436012c02e88be8207))) (q (q (ReplayFast.packedGroup 6 0x24b4005801903ea004c0078025065a11cc494892b052a15343fc80f30e7a03dc029805e804b025c04c80270c961d440d987f9052900660ce8093004e192c00c401f925a024c00380270c9600340058e01015602b439e8019852a0322005c7f711a9001e006802703ea004c007800b017e026404b803300d60234008854d206e06640c8812b000e05dc7ab816f084d001e0058097013201ac05f8033004e004400a800f011a153481b81990256022423c8093019207b4145885f1046115c0038fb1040638ac0099015006206440d7892d03ea02d41fd849f0186195c4068e470c123ddc13a842b23de014c3ef901b019e0752005c027001e024c700800b015e0de41c887b7001e11e4046801103da212c02386e51565001e00c820b03ea003c0498027007602141c88161001608dc0d980bf013216346fb8c0b01ca0b7400380590a0603e43b881c4803306bc13982750436082c0fa809300760e440b0800b00a602fc11b8117089e01f2009c0190026104c0018039010100660098005000600e406580390026001400d80030826006479090ef1cd243cc85b8295005a097403240198026333c26a841300060fec01c84f1035e08f487790f321c2031485b401382660af401c811a801f128425180130266009400c8043008a00fc01582bd035e1d0c1388d6b0c46003c11d85b30b7a0f2c0d8803509da4d0c00f400f801e015c48183cc808b04cc0158019004a004c25180d900e9010e00c80250026128c0218045116a03449654045826600aa021c4a3057a0064031403f89460af400c8133094246f413840238ece01a45694019894600641f380390266004c25091c1039e008a00cc133005600e400992cb007212842518013238202ac0fe91010ede024c00c80210a420b6c058814880474b2c01182d48057192c011c02312cd00962518176803f22b4373401980e2020c21d8465022a117c00c801f0181004e0d78013009605a40fe84a30c96076402e91008027012c2518169118e004c6af802507ce18742fc803f0f0200aa01fc04b094605a40098d5f004a18742fc83e704d6231c3fb803f05ee243c015403f8096128c0b480131abe009407a826b007e231c3fb80bf03fa010c4a988f701360522021c61d0bf20f9c04b87eb0057011400d402582d2004c135803f0096343425188c70fee02fc0fe84a101261dbc06a8167008644ac17981b300a2052c01591af034203fc01240438096128c25080bf02d2004c13580d502ce1dbc01f8d0d118e1fdc0fe8093012a00ac04b91af01fe06944e381cb00860414012c587004a248a021c4a302d2231c0934025808605da009c04b0bf601bc007823b007a00948c8804b0bf601bc007823b013200f40128169017205b447c8393002501be02585fb0942128c0fe80cd0c2e027c95e894f0476044c098806f001a024c00a8d2700e60afc5698acb01de2b1a04fc04b0bf600940b480bf03fa027a066c04b0bf6009468681690fee02fc0fe84a3094211e487a876f019a025c3238189220103362fd80250112024c4a992bd129e028406080790eb61c6c37892ef002a07ec0e880b3057e2a7c1068a8a809705a425188c704e612848de808e808b024c7c8827c805342140d78029008a0af413740458096011406682bd035e09d42ee88ea819b068c36b40c3801a1b7a05ec015012607cc15f808d00e6200a059ca8d159a2b1c2f38ab28163192c72640a7861e3fd2052c1a1033a0c02030c32303861c2c01d807b0165016e46f807b207d01261a986ef0726223402e871e800300047c84043801a00541fd815d014e01841074037801a2b4c15f80728043156c0a8843a803b181c075400382660074001401392a6035a001c0130006108a009c01302d2075a009c0f9008606bc325801d00261ce438a812d207a04f401b8131079222f401040378c9600740498329064e099402482df004e031c9b8830a802718543258d0d002600742ed80dd014a1c3c1cb81c70d5a00dc325801301a6343400e916b120e02c201bc037051a016a058ce570912006c0a790d2814b09e42e9408795de042a021c093017a021a00ac0e7008600540668afc812b1aa49bc4043835e02541a9801515fa02948c181fb01861db404a832b155a06bc58180b10dde0d444d581190a6a2bac3dd879d0e3a1f9c7f782d300860dc2058c01515fa02948c18ad10a4a02c2061cad106f202c604a8aad035e0d4c1a88005160621a44d540a5802a2bf405281f7035e02541a889ab06a62c0c0028ad101622ab4434837901b605848dc8d290b5d02c6568809508fa26ac0f58b05002a2bf4052856915d60cac55681af06a60014581869d0eae4dfc43480ed112e0de43f380e2814b2ab404a847d135606bc56881c906a600144348b02812b02541079274812b2b44556832f003500560528ad101be02c45818015155a0cbc08389aa802b02c4581801503f606bc93a80950132025c0ae4095802a07ec02580b116061aa493a8027160a02940868341157e1b9454d8ad101fa07c4061859d15f6056c29c885d0fe202541539238816300540fd8ad101be0cf419889ab06922ab200ac04b035e2b440708b03097e23cc68681af01e2254456880e11606037c04989ab0122005c58286a9025a1da454d81e702e22b6c348885d0fe2214c080914f064e005457981d30252) (ReplayFast.packedGroup 5 0x340d78d0d002a03240b4800712c2030c24283fd0f4a0efc0144007835e001c0b4860900021a1c04980c9001a00540bb83d50bf201540ef81fd011a1d9424c859510c2205c20883bf0012357c05d848700361ff43d2809105ee029c551400982ee003400a8001000e17e402a81fd011a12640d781690126032468691bd269a08bc28c91d30d661e94004804e800f05dc0008007001606bc05b91bd015e34348968d6f0811002e0068015000205dc1ff8bab10d9001e00083650d0e06bc0bb80270c9607fc05b91bd070500160008e588007031c000c1af0002343400180070126003c3288479001600143b583530dae4bd402488430fee006c30b86970d4a003400a81fb1252083c6d3876510c221340488a8d15662a8c565806d0cb24914350839f07aa12c432f82a8801700340038093001e194400180150046003c23c8093001603240468177233a00444748a9c80231964043400b9a4e2224039865915de00da002c64f002d000e00284170c36000c6b580108007000c0b480010726001430d849f000e006c006801e80070004686800b0006001420b86190c2a186c24f800704f21d6c00c83470e6635ac0098953257a0094977801f003500961a38619000609943ef807b00c2190c1708156803f003c23c8093002a07ec44480fb00e6008c2a783a30152032405e8acb12aa2aca009c00500320d1c30a8619000209e43ad8d0d0016000c30d849f000e004c007847901261c2c00687e9002a07ec321801b00ce109444480fb00e636dc3204019800a186c008c02f00fd002e03f832b093e000c003801311a24af49868833035615e2002c0b70016001436b80130006002c0038093093e00444198eff003249a435e800d002a1b0401b4019800e001400c40118022004c001800b000a283424f801f229e170a00fc0010e660824118875b0436127c0018d0d000e003c23c82e1063e0bcc2e585890e46190c2998437001a07ec05e80b28033127c001801310663bfc15c401180160014045400b80260daa000c0070026003c23c80930ca200340468011002a07ec6c8855110ba20a4000849f018608fc304808f07aa002c3c5400182ee006404480130c964b2c0008074803300640bb8479001e02340088007001a07ec6c8885f1046154400a80930ca21164325801f0e5a1964023838b1519007e007808d08f20044003800d03f6364443188850e76005404e866880330044003800d03f6003c04684791b22218c442885d10521cec00a8013093e030c32b86690c12002c856878a801707ec04980c90022252c19c80a306561b5a003c133012603240038093004e192c006801f012e)) (q (ReplayFast.packedGroup 3 0x124c008c0010f4a083a002c533012601cc1d1833b114200540118089000201dc03c809702f207ec0ef81fd1112078c249885d10be20a48bd80071a1a083c15f91d3158e00143c580a9027204fc1ea88bb030e10840aa8379023a2aca007c00f007a452a007c093067642ac450800f03ea009c0cc81910132013432587c70b124c3416f86b103360292007c015000202840208009011a083c24987a48013024c00488a103fa000400a800300561a1c0a8923f02f203ec23f8005041e04fc78a800b8e7a1afc390400980020054001802b1196237c02d81510042030c8c3814908fe148439440078002031c000809302ee) (q (ReplayFast.packedGroup 2 0x1e403d809702f207ec0ef81fd1112124c2a781e30022430c42f8d0d057e03b48bd91d312c6061c90a84fb0039002600083650126228400a81750016004423f849301f60544444400581262284002800f001206740cc8191013202bc3e391870a420f8a004c093000a003c45080151ade4af4004800b1112) (ReplayFast.packedGroup 1 0x12750266001c074800300021a1c00d800d002a0224000809308e60014039800900ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31102 : (runProg 6 (evenMask 217) (s31102,get4 s31102 0) p31102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h54 h68 h86 h87 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31102 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z7635,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5098 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,(R Z5860 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2634 113),(R Z6740 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R Z7746 u54 54),(R u65 Z237 65)⟩,⟨Z1046,(R Z5274 u120 120),Z1046,Z1046⟩,⟨(R u38 Z2034 38),(R Z6094 u54 54),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2961 u122 122),Z6909,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z496,(R (R Z4360 u87 87) u120 120),Z496,Z496⟩,⟨(R u90 Z1335 90),(R Z5414 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2212 u44 44),Z6414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3190,Z7128,Z3190,Z3190⟩⟩,⟨⟨Z693,Z4893,Z693,Z693⟩,⟨Z1508,(R Z5716 u96 96),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6598 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7665 u54 54),(R u65 Z29 65)⟩,⟨Z917,(R Z5142 u96 96),Z917,Z917⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5962 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2696 u120 120),(R Z6790 u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3864,(R Z7766 u54 54),(R (R Z298 u86 86) u102 102)⟩,⟨Z1093,(R Z5340 u86 86),Z1093,Z1093⟩,⟨Z2065,Z6143,Z2065,Z2065⟩,⟨(R u63 Z3037 63),Z6971,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4658,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1387,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1387,Z1387⟩,⟨Z2326,(R (R Z6476 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3227,(R (R (R Z7165 u44 44) u54 54) u108 108),Z3227,Z3227⟩⟩,⟨⟨Z717,(R (R Z4941 u86 86) u96 96),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5744 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),Z6639,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3437,Z7412,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,Z7690,(R u65 Z68 65)⟩,⟨Z972,Z5183,Z972,Z972⟩,⟨(R u38 Z1925 38),(R (R (R Z6012 u44 44) u68 68) u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R Z6844 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z394,Z4022,(R (R Z7798 u44 44) u108 108),Z394⟩,⟨(R u24 Z1192 24),(R Z5361 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2113,Z6210,Z2113,Z2113⟩,⟨Z3086,Z7013,Z3086,Z3086⟩⟩,⟨⟨Z582,(R Z4752 u86 86),Z582,Z582⟩,⟨(R Z1416 u26 26),(R (R Z5507 u87 87) u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u38 Z2356 38),Z6522,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3253 127),(R Z7246 u54 54),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4991 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1723 38),Z5782,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2532 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R Z7443 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3760,(R (R Z7724 u44 44) u108 108),Z158⟩,⟨Z990,(R (R Z5205 u86 86) u120 120),Z990,Z990⟩,⟨Z2002,Z6054,Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4256 u86 86) u87 87),(R (R (R Z7835 u44 44) u54 54) u108 108),(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),(R Z5393 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2146,Z6306,Z2146,Z2146⟩,⟨(R u63 Z3126 63),Z7072,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4853 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,Z5652,Z1465,Z1465⟩,⟨Z2380,Z6559,Z2380,Z2380⟩,⟨(R u63 Z3270 63),(R (R Z7283 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5062 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1789,(R Z5832 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2573 113),(R Z6706 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3559,(R Z7486 u54 54),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,Z7640,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5126,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1830,Z5865,Z1830,Z1830⟩,⟨Z2647,(R (R Z6747 u68 68) u122 122),Z2647,Z2647⟩⟩,⟨⟨Z247,Z3831,Z7751,Z247⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z5314 u86 86) u87 87),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2039,Z6103,Z2039,Z2039⟩,⟨Z2977,(R Z6915 u54 54),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z502 90),(R Z4502 u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5432 u87 87) u96 96),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2231,(R (R Z6431 u44 44) u108 108),Z2231,Z2231⟩,⟨(R Z3201 u54 54),Z7133,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z697,Z4908,Z697,Z697⟩,⟨Z1515,(R (R Z5729 u96 96) u120 120),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6611 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3353,(R Z7360 u54 54),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7671 u54 54),Z35⟩,⟨Z938,(R Z5147 u96 96),Z938,Z938⟩,⟨(R u38 Z1874 38),(R Z5980 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2700,(R (R (R Z6824 u44 44) u68 68) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R Z7774 u54 54),(R u15 Z320 15)⟩,⟨(R u24 Z1135 24),(R Z5346 u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z6151 u44 44) u108 108),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u127 Z3051 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4684 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,(R Z5481 u87 87),Z1392,Z1392⟩,⟨Z2342,(R Z6490 u122 122),Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R (R Z7183 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z721,(R Z4948 u86 86),Z721,Z721⟩,⟨(R u24 Z1617 24),(R (R Z5751 u96 96) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2510 49),(R Z6648 u54 54),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3454,Z7424,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7697,Z88⟩,⟨(R u24 Z977 24),(R Z5187 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1931 38),(R (R Z6022 u54 54) u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6849 u68 68),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4040 u120 120),(R (R (R Z7810 u44 44) u54 54) u108 108),(R Z403 u88 88)⟩,⟨(R u24 Z1197 24),(R (R Z5366 u86 86) u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2122,(R (R Z6216 u44 44) u108 108),Z2122,Z2122⟩,⟨(R Z3096 u44 44),(R (R Z7028 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4787 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u90 Z1423 90),(R Z5598 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2360,(R Z6528 u54 54),Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z7254,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5009 u96 96) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1758,Z5818,Z1758,Z1758⟩,⟨(R u113 Z2536 113),(R (R (R Z6682 u44 44) u54 54) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3503,(R (R Z7456 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z167,Z3764,(R Z7728 u54 54),Z167⟩,⟨Z1011,(R Z5212 u87 87),Z1011,Z1011⟩,⟨Z2009,Z6066,Z2009,Z2009⟩,⟨(R Z2880 u54 54),(R (R (R (R Z6876 u44 44) u54 54) u68 68) u108 108),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4274 u86 86),(R (R Z7843 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1274,(R Z5399 u86 86),Z1274,Z1274⟩,⟨Z2156,Z6318,Z2156,Z2156⟩,⟨(R u127 Z3151 127),Z7108,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4865 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z5659 u96 96),Z1481,Z1481⟩,⟨Z2387,(R Z6566 u122 122),Z2387,Z2387⟩,⟨(R u63 Z3274 63),(R Z7288 u54 54),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5077 u86 86) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,(R Z5836 u120 120),Z1799,Z1799⟩,⟨Z2594,(R Z6716 u68 68),Z2594,Z2594⟩,⟨Z3575,(R (R Z7583 u44 44) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7647 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),Z5131,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1839 u44 44),Z5879,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2671,(R Z6768 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u38 Z263 38),Z3848,(R Z7758 u122 122),(R u38 Z263 38)⟩,⟨(R u24 Z1078 24),(R (R Z5319 u86 86) u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z2043 38),Z6122,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2989 u26 26),Z6934,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z507,(R (R Z4544 u96 96) u120 120),Z507,Z507⟩,⟨Z1364,(R Z5450 u87 87),Z1364,Z1364⟩,⟨(R Z2238 u108 108),(R Z6448 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3213,(R (R Z7153 u44 44) u108 108),Z3213,Z3213⟩⟩,⟨⟨Z706,Z4919,Z706,Z706⟩,⟨(R u90 Z1532 90),(R Z5733 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2477 u44 44),(R Z6622 u54 54),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,(R Z7368 u54 54),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R (R Z7679 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z952,Z5172,Z952,Z952⟩,⟨Z1897,(R Z5990 u68 68),Z1897,Z1897⟩,⟨(R u113 Z2727 113),(R Z6836 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R (R Z7782 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u24 Z1183 24),(R Z5351 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2083,(R Z6164 u54 54),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4714,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,(R Z5487 u87 87),Z1401,Z1401⟩,⟨Z2347,Z6504,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R (R Z7197 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4953 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5765 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6658,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7432 u54 54),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7708,(R u1 Z104 1)⟩,⟨(R u24 Z981 24),(R (R Z5193 u86 86) u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1939 38),(R (R Z6028 u68 68) u122 122),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2806,(R (R (R Z6858 u44 44) u68 68) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z4174,(R (R Z7818 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R u24 Z1207 24),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2134,Z6223,Z2134,Z2134⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7034 u54 54),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z4796 u86 86) u120 120),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u90 Z1434 90),(R (R Z5605 u96 96) u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2364,Z6539,Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R Z7263 u54 54),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5032,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1762,Z5824,Z1762,Z1762⟩,⟨(R u49 Z2544 49),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R (R Z7469 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3774,Z7734,(R u1 Z207 1)⟩,⟨(R Z1020 u68 68),Z5246,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2025,Z6078,Z2025,Z2025⟩,⟨(R u49 Z2920 49),Z6886,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4298 u86 86),(R (R (R Z7847 u44 44) u108 108) u122 122),(R Z483 u26 26)⟩,⟨(R u90 Z1317 90),(R Z5404 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2171,(R (R Z6330 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3162 127),(R Z7116 u54 54),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4879,Z671,Z671⟩,⟨Z1495,Z5683,Z1495,Z1495⟩,⟨(R Z2396 u102 102),(R (R Z6582 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7302 u44 44) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5082 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1812,Z5843,Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R Z6723 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R (R Z7592 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R (R Z7655 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z889 u26 26),Z5137,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1856,Z5943,Z1856,Z1856⟩,⟨Z2689,(R Z6783 u68 68),Z2689,Z2689⟩⟩,⟨⟨Z284,Z3859,(R (R (R Z7762 u44 44) u108 108) u122 122),Z284⟩,⟨Z1084,(R (R Z5323 u86 86) u87 87),Z1084,Z1084⟩,⟨Z2047,Z6134,Z2047,Z2047⟩,⟨(R u63 Z3023 63),Z6942,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4580 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1375,(R (R Z5457 u87 87) u96 96),Z1375,Z1375⟩,⟨Z2300,Z6467,Z2300,Z2300⟩,⟨Z3223,Z7159,Z3223,Z3223⟩⟩,⟨⟨Z712,Z4935,Z712,Z712⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5738 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2495,Z6631,Z2495,Z2495⟩,⟨Z3418,(R (R Z7388 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R Z7684 u122 122),(R u1 Z44 1)⟩,⟨Z967,Z5176,Z967,Z967⟩,⟨(R Z1918 u102 102),(R Z6007 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6840 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z366,Z3885,(R (R (R Z7790 u44 44) u108 108) u122 122),Z366⟩,⟨(R u24 Z1187 24),(R Z5356 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2107,Z6198,Z2107,Z2107⟩,⟨Z3073,Z6998,Z3073,Z3073⟩⟩,⟨⟨Z573,(R Z4736 u87 87),Z573,Z573⟩,⟨Z1411,(R (R Z5500 u87 87) u120 120),Z1411,Z1411⟩,⟨Z2351,(R (R Z6513 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z7227,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4981,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5776 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6667 u54 54),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z7437,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z7715,(R u65 Z129 65)⟩,⟨Z986,(R Z5198 u86 86),Z986,Z986⟩,⟨(R (R u38 Z1950 38) u54 54),Z6035,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u63 Z2815 63),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4210 u96 96),(R (R (R Z7826 u44 44) u108 108) u122 122),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R Z5378 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2142,(R (R Z6274 u44 44) u108 108),Z2142,Z2142⟩,⟨(R Z3122 u108 108),Z7058,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4807 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1445 u96 96),Z5627,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u38 Z2368 38),(R (R Z6550 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),(R (R Z7273 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5051 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1785,Z5828,Z1785,Z1785⟩,⟨(R u49 Z2551 49),(R Z6695 u54 54),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,(R (R (R Z7481 u44 44) u54 54) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3797,Z7738,(R u65 Z226 65)⟩,⟨Z1025,(R Z5261 u96 96),Z1025,Z1025⟩,⟨Z2030,(R (R Z6084 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u113 Z2953 113),Z6905,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4326 u87 87) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1325 90),(R Z5408 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6339,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3166 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z683,Z4889,Z683,Z683⟩,⟨Z1500,(R Z5699 u120 120),Z1500,Z1500⟩,⟨Z2401,Z6590,Z2401,Z2401⟩,⟨Z3320,Z7343,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z789 79),(R Z5087 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1817,Z5853,Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z6733 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,(R (R (R Z7625 u44 44) u54 54) u108 108),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7636,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5099 u87 87) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1824,(R Z5861 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2635 113),(R Z6742 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3828,Z7748,(R u65 Z238 65)⟩,⟨Z1048,Z5288,Z1048,Z1048⟩,⟨Z2035,(R Z6095 u54 54),Z2035,Z2035⟩,⟨Z2968,(R (R Z6912 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u90 Z497 90),Z4454,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5415 u86 86) u120 120),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2214 u44 44),Z6418,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3196,Z7130,Z3196,Z3196⟩⟩,⟨⟨Z694,Z4894,Z694,Z694⟩,⟨Z1509,(R Z5725 u96 96),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6603,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7351 u54 54),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7667,(R u65 Z30 65)⟩,⟨Z922,(R Z5144 u96 96),Z922,Z922⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5963 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2697,(R (R Z6791 u54 54) u68 68),Z2697,Z2697⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3866,(R Z7767 u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1101 u54 54),(R (R Z5341 u86 86) u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2074,Z6146,Z2074,Z2074⟩,⟨(R u127 Z3045 127),Z6972,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4664 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1388,(R (R Z5462 u87 87) u96 96),Z1388,Z1388⟩,⟨Z2327,Z6482,Z2327,Z2327⟩,⟨(R Z3228 u122 122),(R (R (R Z7166 u44 44) u108 108) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z718,(R Z4942 u86 86),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5747 u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2504,Z6643,Z2504,Z2504⟩,⟨Z3439,(R (R Z7418 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,(R (R Z7692 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z973,(R Z5184 u120 120),Z973,Z973⟩,⟨(R u38 Z1926 38),(R Z6014 u68 68),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2750,(R Z6845 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4024,Z7799,(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1193 24),(R Z5362 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2115,Z6211,Z2115,Z2115⟩,⟨(R Z3092 u44 44),(R Z7014 u54 54),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4762,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1418 u26 26),(R Z5587 u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u38 Z2357 38),(R Z6525 u54 54),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3254 127),Z7249,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5002 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,(R Z5783 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2533 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R (R Z7448 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3761,(R (R (R Z7725 u44 44) u54 54) u108 108),Z162⟩,⟨Z998,(R Z5206 u86 86),Z998,Z998⟩,⟨Z2004,Z6059,Z2004,Z2004⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6873 u68 68) u122 122),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4270 u86 86) u96 96),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),(R (R Z5394 u86 86) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2153,Z6308,Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z7074,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4856 u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,(R Z5653 u96 96),Z1470,Z1470⟩,⟨Z2381,(R Z6561 u54 54),Z2381,Z2381⟩,⟨(R u63 Z3271 63),(R (R Z7284 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5073 u86 86) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,Z5833,Z1796,Z1796⟩,⟨(R u113 Z2574 113),(R (R Z6710 u54 54) u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3560,(R (R Z7488 u54 54) u122 122),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7641 u54 54),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5127 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1831,(R Z5867 u120 120),Z1831,Z1831⟩,⟨Z2664,(R Z6749 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u38 Z256 38),Z3842,(R Z7752 u54 54),(R u38 Z256 38)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z5315 u86 86) u87 87),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2040,Z6110,Z2040,Z2040⟩,⟨Z2982,(R Z6916 u122 122),Z2982,Z2982⟩⟩,⟨⟨Z503,(R Z4504 u120 120),Z503,Z503⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5436 u87 87),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2235,(R (R Z6432 u44 44) u108 108),Z2235,Z2235⟩,⟨(R Z3203 u54 54),Z7134,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z702,(R Z4910 u96 96),Z702,Z702⟩,⟨Z1516,(R Z5730 u96 96),Z1516,Z1516⟩,⟨Z2454,(R (R Z6612 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3357,(R Z7361 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R Z7672 u122 122),(R u1 Z36 1)⟩,⟨Z940,Z5156,Z940,Z940⟩,⟨(R u38 Z1875 38),(R Z5982 u68 68),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2713 49),(R (R Z6827 u54 54) u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R (R Z7777 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R u24 Z1136 24),(R Z5348 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z6152 u44 44) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3056 127),Z6978,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4700 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R Z5483 u87 87),Z1394,Z1394⟩,⟨Z2343,Z6494,Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z7190,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z722,(R (R Z4949 u86 86) u120 120),Z722,Z722⟩,⟨Z1629,(R Z5752 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2511 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,Z7426,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R (R Z7700 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z978,Z5188,Z978,Z978⟩,⟨(R u38 Z1933 38),(R (R Z6023 u54 54) u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z6851 u44 44) u68 68) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4058 u86 86),Z7812,(R (R Z404 u68 68) u88 88)⟩,⟨(R u24 Z1198 24),(R (R Z5367 u86 86) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2130,Z6218,Z2130,Z2130⟩,⟨(R Z3097 u44 44),(R (R (R Z7029 u44 44) u54 54) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4788 u86 86) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1424 90),(R Z5601 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2361,(R Z6530 u122 122),Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z7255 u54 54),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5010 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1759 u102 102),Z5819,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2540 113),(R (R (R Z6683 u44 44) u54 54) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R Z7459 u54 54),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3765,(R Z7729 u122 122),Z194⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5219 u87 87) u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2015,Z6070,Z2015,Z2015⟩,⟨Z2912,(R (R (R (R Z6877 u44 44) u68 68) u108 108) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z455,(R Z4276 u86 86),(R (R (R Z7844 u44 44) u54 54) u108 108),Z455⟩,⟨Z1287,(R (R Z5400 u86 86) u120 120),Z1287,Z1287⟩,⟨(R Z2159 u44 44),Z6323,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3152 127),Z7111,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4876,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R (R Z5660 u96 96) u120 120),Z1482,Z1482⟩,⟨Z2390,(R Z6568 u122 122),Z2390,Z2390⟩,⟨(R u127 Z3291 127),(R Z7290 u54 54),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z5078 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1800,Z5839,Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R Z6719 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,Z7584,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7648,(R u65 Z21 65)⟩,⟨(R Z886 u26 26),Z5134,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1845,Z5919,Z1845,Z1845⟩,⟨Z2682,(R (R (R Z6774 u44 44) u68 68) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u38 Z267 38),Z3849,(R (R Z7759 u44 44) u108 108),(R u38 Z267 38)⟩,⟨(R u24 Z1079 24),(R (R Z5320 u86 86) u87 87),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z2044 38),Z6126,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2990 u26 26),Z6935,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z512,(R Z4550 u96 96),Z512,Z512⟩,⟨Z1366,(R (R Z5451 u87 87) u120 120),Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z6450,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3217,Z7154,Z3217,Z3217⟩⟩,⟨⟨Z708,(R Z4921 u86 86),Z708,Z708⟩,⟨(R u90 Z1533 90),(R (R Z5735 u96 96) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2478,(R Z6623 u54 54),Z2478,Z2478⟩,⟨Z3413,(R (R Z7378 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R (R (R Z7680 u44 44) u54 54) u108 108),(R u1 Z40 1)⟩,⟨(R Z964 u87 87),Z5173,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1911,(R Z5994 u68 68),Z1911,Z1911⟩,⟨(R u113 Z2731 113),(R (R Z6837 u54 54) u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R (R Z7787 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1184 24),(R (R Z5352 u86 86) u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2084,Z6175,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z6989,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,Z4716,Z562,Z562⟩,⟨Z1402,(R (R Z5491 u87 87) u120 120),Z1402,Z1402⟩,⟨Z2348,Z6507,Z2348,Z2348⟩,⟨(R u63 Z3242 63),Z7199,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4955 u87 87) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5769,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6662,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,Z7434,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R Z7710 u54 54),(R u65 Z126 65)⟩,⟨(R u24 Z982 24),(R Z5195 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1942 38),Z6030,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2808 63),(R Z6859 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4180 u120 120),(R (R Z7823 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1235,(R (R Z5371 u86 86) u96 96),Z1235,Z1235⟩,⟨Z2135,(R Z6226 u54 54),Z2135,Z2135⟩,⟨(R Z3119 u122 122),(R (R Z7036 u54 54) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z618,(R Z4797 u86 86),Z618,Z618⟩,⟨(R u90 Z1435 90),(R Z5606 u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u38 Z2365 38),Z6543,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3263 127),(R (R Z7267 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5033 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),(R Z5825 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2545 49),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3522,(R Z7472 u54 54),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3787,Z7735,(R u1 Z213 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5247 u96 96),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2027,Z6079,Z2027,Z2027⟩,⟨(R u49 Z2921 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4302 u86 86) u120 120),(R (R (R (R Z7848 u44 44) u54 54) u108 108) u122 122),(R Z484 u26 26)⟩,⟨(R u90 Z1319 90),(R (R Z5405 u86 86) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2180,(R (R Z6331 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u127 Z3163 127),(R Z7117 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,Z4881,Z676,Z676⟩,⟨Z1496,Z5691,Z1496,Z1496⟩,⟨(R Z2398 u102 102),(R (R Z6583 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3317,(R Z7305 u54 54),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z785 79),(R Z5084 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1813,(R Z5844 u120 120),Z1813,Z1813⟩,⟨Z2619,(R (R (R Z6726 u44 44) u68 68) u108 108),Z2619,Z2619⟩,⟨Z3595,(R (R Z7600 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7658 u54 54),(R u65 Z25 65)⟩,⟨(R u90 Z904 90),(R Z5138 u96 96),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5954 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2693,(R Z6785 u68 68),Z2693,Z2693⟩⟩,⟨⟨(R Z295 u102 102),Z3860,Z7763,(R Z295 u102 102)⟩,⟨(R u24 Z1087 24),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2050,Z6138,Z2050,Z2050⟩,⟨(R u63 Z3024 63),Z6943,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4634,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1376,(R (R Z5458 u87 87) u96 96),Z1376,Z1376⟩,⟨Z2316,Z6470,Z2316,Z2316⟩,⟨(R Z3224 u122 122),(R Z7162 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z714,(R (R Z4937 u86 86) u87 87),Z714,Z714⟩,⟨Z1553,(R (R Z5740 u96 96) u120 120),Z1553,Z1553⟩,⟨Z2496,(R (R Z6634 u44 44) u108 108),Z2496,Z2496⟩,⟨Z3420,(R (R Z7389 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R Z7685 u54 54),(R u1 Z45 1)⟩,⟨(R Z969 u87 87),Z5177,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1919 u102 102),(R Z6008 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6841 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3886,(R Z7792 u54 54),(R u24 Z369 24)⟩,⟨(R u24 Z1189 24),(R Z5358 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2108,Z6202,Z2108,Z2108⟩,⟨Z3075,(R Z6999 u54 54),Z3075,Z3075⟩⟩,⟨⟨Z576,(R Z4740 u96 96),Z576,Z576⟩,⟨Z1412,(R Z5502 u87 87),Z1412,Z1412⟩,⟨Z2352,(R (R Z6514 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R (R Z7233 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4988 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5779,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6670 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R (R Z7439 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z7716 u54 54),(R u65 Z130 65)⟩,⟨(R u24 Z987 24),(R Z5200 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R Z6865 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4212 u96 96),(R Z7830 u54 54),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R (R Z5379 u86 86) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2143,(R (R Z6276 u44 44) u108 108),Z2143,Z2143⟩,⟨(R (R Z3123 u108 108) u122 122),Z7062,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4810 u87 87) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R Z5635 u120 120),Z1447,Z1447⟩,⟨Z2375,(R (R Z6551 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u63 Z3267 63),Z7274,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5054 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1786,(R Z5829 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2568 113),(R Z6696 u54 54),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3547,(R (R (R Z7482 u44 44) u108 108) u122 122),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3799,(R Z7740 u122 122),(R u65 Z227 65)⟩,⟨Z1037,(R (R Z5265 u96 96) u120 120),Z1037,Z1037⟩,⟨(R u38 Z2031 38),Z6086,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2955 113),Z6906,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4328 u87 87) u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1326 90),(R (R Z5409 u86 86) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2187 u122 122),(R Z6342 u54 54),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3175,Z7125,Z3175,Z3175⟩⟩,⟨⟨Z688,Z4890,Z688,Z688⟩,⟨Z1502,(R Z5706 u120 120),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6593 u54 54),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,Z7344,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z791 79),(R Z5090 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1818,(R Z5854 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2624 113),(R Z6737 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,(R (R (R Z7626 u44 44) u108 108) u122 122),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z7638 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1825,(R Z5863 u120 120),Z1825,Z1825⟩,⟨(R u113 Z2636 113),(R (R (R Z6743 u44 44) u68 68) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R (R Z7749 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1069,(R Z5310 u120 120),Z1069,Z1069⟩,⟨Z2036,(R Z6098 u122 122),Z2036,Z2036⟩,⟨Z2971,Z6913,Z2971,Z2971⟩⟩,⟨⟨(R u90 Z499 90),(R Z4470 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5416 u86 86) u120 120),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨(R Z3198 u54 54),Z7131,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z695,(R Z4895 u120 120),Z695,Z695⟩,⟨Z1510,(R Z5727 u96 96),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6607,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,Z7356,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R (R Z7668 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z934,(R (R Z5145 u96 96) u120 120),Z934,Z934⟩,⟨Z1871,(R Z5970 u68 68),Z1871,Z1871⟩,⟨(R Z2698 u120 120),(R (R (R Z6813 u44 44) u68 68) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z300,Z3868,(R (R Z7768 u54 54) u122 122),Z300⟩,⟨(R u24 Z1130 24),(R Z5342 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6147,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 Z3049 127),Z6973,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4678,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1389,(R (R Z5463 u87 87) u96 96),Z1389,Z1389⟩,⟨Z2329,(R Z6486 u54 54),Z2329,Z2329⟩,⟨(R Z3229 u122 122),(R Z7168 u54 54),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z719,(R Z4944 u86 86),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5749 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u108 108),(R Z6645 u54 54),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3451,(R Z7421 u54 54),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z7693,(R u65 Z70 65)⟩,⟨Z974,Z5185,Z974,Z974⟩,⟨(R u38 Z1928 38),(R Z6018 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6846 u54 54) u68 68),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z401 u68 68),Z4034,(R (R Z7803 u44 44) u108 108),(R Z401 u68 68)⟩,⟨(R u24 Z1195 24),(R (R Z5363 u86 86) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2116,(R (R Z6214 u44 44) u108 108),Z2116,Z2116⟩,⟨(R Z3094 u44 44),(R Z7020 u54 54),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4768 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1420 u26 26),Z5591,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2358,(R Z6526 u54 54),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7252 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5005 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1752,(R Z5786 u120 120),Z1752,Z1752⟩,⟨(R u113 Z2534 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7451 u54 54),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3762,(R (R (R Z7726 u44 44) u108 108) u122 122),Z164⟩,⟨Z1000,(R Z5207 u86 86),Z1000,Z1000⟩,⟨Z2006,Z6062,Z2006,Z2006⟩,⟨(R u24 Z2877 24),(R (R (R Z6874 u44 44) u68 68) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4271 u86 86) u96 96),(R Z7839 u122 122),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),(R Z5395 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2154,Z6310,Z2154,Z2154⟩,⟨(R u63 Z3128 63),Z7078,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4863,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,(R Z5655 u96 96),Z1471,Z1471⟩,⟨Z2384,(R Z6562 u54 54),Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R (R (R Z7285 u44 44) u54 54) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5075 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1797,Z5834,Z1797,Z1797⟩,⟨(R u113 Z2577 113),(R (R Z6712 u54 54) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3561,(R (R Z7573 u44 44) u108 108),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7644,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5128,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,(R Z5869 u120 120),Z1834,Z1834⟩,⟨Z2665,(R (R (R Z6759 u44 44) u68 68) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u38 Z257 38),Z3843,(R (R Z7754 u44 44) u108 108),(R u38 Z257 38)⟩,⟨(R Z1075 u87 87),(R (R (R Z5316 u86 86) u87 87) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z2041 38),Z6111,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2986,Z6921,Z2986,Z2986⟩⟩,⟨⟨(R u90 Z504 90),(R Z4538 u96 96),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1341,(R (R Z5440 u87 87) u120 120),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6438,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,(R Z7136 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z704,Z4916,Z704,Z704⟩,⟨Z1520,(R Z5731 u96 96),Z1520,Z1520⟩,⟨(R Z2475 u44 44),Z6615,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3359,Z7363,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R (R Z7673 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z941,Z5167,Z941,Z941⟩,⟨(R u38 Z1879 38),(R Z5986 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2718 49),(R Z6832 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7779,(R u79 Z331 79)⟩,⟨Z1141,(R (R Z5349 u86 86) u120 120),Z1141,Z1141⟩,⟨(R Z2081 u120 120),Z6158,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3057 127),(R Z6980 u54 54),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4710 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,(R (R Z5485 u87 87) u120 120),Z1399,Z1399⟩,⟨Z2344,Z6498,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z7191,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z723,(R Z4950 u86 86),Z723,Z723⟩,⟨Z1659,Z5763,Z1659,Z1659⟩,⟨(R u49 Z2514 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R (R Z7429 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7705,(R u1 Z91 1)⟩,⟨Z979,Z5189,Z979,Z979⟩,⟨(R u38 Z1935 38),(R (R Z6024 u54 54) u68 68),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6853 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4096,(R Z7815 u54 54),(R (R Z405 u68 68) u88 88)⟩,⟨(R u24 Z1200 24),(R (R Z5368 u86 86) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2131,Z6219,Z2131,Z2131⟩,⟨Z3106,Z7031,Z3106,Z3106⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4791 u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1428,(R Z5602 u96 96),Z1428,Z1428⟩,⟨(R u38 Z2362 38),(R Z6532 u122 122),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3259 127),(R Z7256 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5019,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1760 u102 102),(R Z5820 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2541,(R (R (R Z6684 u44 44) u54 54) u108 108),Z2541,Z2541⟩,⟨Z3517,(R Z7466 u54 54),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3767,(R Z7730 u54 54),(R u1 Z200 1)⟩,⟨(R Z1018 u88 88),(R Z5236 u96 96),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2016,Z6071,Z2016,Z2016⟩,⟨(R u49 Z2914 49),(R (R Z6879 u54 54) u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z459,(R Z4282 u86 86),(R (R (R Z7845 u44 44) u108 108) u122 122),Z459⟩,⟨(R u90 Z1315 90),(R Z5401 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2167,Z6326,Z2167,Z2167⟩,⟨(R u127 Z3153 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4877,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R Z5661 u96 96),Z1490,Z1490⟩,⟨Z2393,Z6570,Z2393,Z2393⟩,⟨(R u127 Z3293 127),(R Z7291 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5080 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,(R Z5840 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z6720 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,Z7585,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7650 u54 54),(R u65 Z22 65)⟩,⟨Z887,(R Z5135 u120 120),Z887,Z887⟩,⟨Z1847,Z5931,Z1847,Z1847⟩,⟨Z2683,(R (R Z6777 u54 54) u68 68),Z2683,Z2683⟩⟩,⟨⟨Z268,Z3854,(R (R Z7760 u44 44) u108 108),Z268⟩,⟨Z1081,(R (R Z5321 u86 86) u87 87),Z1081,Z1081⟩,⟨(R u38 Z2045 38),Z6130,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2991 u26 26),Z6937,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z513 15),Z4570,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1369,(R (R Z5454 u87 87) u96 96),Z1369,Z1369⟩,⟨Z2241,Z6454,Z2241,Z2241⟩,⟨Z3218,(R Z7156 u54 54),Z3218,Z3218⟩⟩,⟨⟨Z710,Z4924,Z710,Z710⟩,⟨Z1536,(R Z5736 u96 96),Z1536,Z1536⟩,⟨(R Z2479 u44 44),(R Z6624 u54 54),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3415,(R Z7381 u54 54),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R (R (R Z7681 u44 44) u108 108) u122 122),(R u1 Z41 1)⟩,⟨(R Z965 u87 87),Z5174,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1912,(R Z5998 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2732 113),(R (R Z6838 u68 68) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z353,Z3882,(R (R Z7788 u44 44) u108 108),Z353⟩,⟨(R u24 Z1185 24),(R Z5353 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2086,Z6191,Z2086,Z2086⟩,⟨Z3068,(R Z6990 u54 54),Z3068,Z3068⟩⟩,⟨⟨Z565,(R Z4724 u120 120),Z565,Z565⟩,⟨Z1403,(R Z5495 u87 87),Z1403,Z1403⟩,⟨Z2349,Z6510,Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R Z7200 u54 54),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4963 u87 87) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6663,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7435,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7713 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u24 Z983 24),(R Z5196 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6031,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u63 Z2811 63),(R Z6860 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4190 u86 86),(R (R Z7824 u44 44) u108 108),(R u1 Z420 1)⟩,⟨Z1247,(R (R Z5372 u86 86) u96 96),Z1247,Z1247⟩,⟨Z2136,(R Z6230 u122 122),Z2136,Z2136⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7051 u54 54),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4800 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1436 90),(R Z5607 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u38 Z2366 38),Z6544,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3264,Z7268,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),Z5036,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6691,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R (R Z7479 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3793,(R (R Z7736 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1022 u68 68) u88 88),Z5251,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2028,(R (R Z6082 u44 44) u108 108),Z2028,Z2028⟩,⟨(R u49 Z2932 49),(R Z6899 u54 54),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4304 u86 86) u120 120),(R (R Z7851 u54 54) u122 122),(R Z485 u26 26)⟩,⟨(R u90 Z1320 90),(R Z5406 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6332 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3164 127),Z7118,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,Z4882,Z677,Z677⟩,⟨Z1497,Z5692,Z1497,Z1497⟩,⟨(R Z2399 u102 102),(R (R Z6584 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3318,(R (R Z7338 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5085 u86 86) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,Z5849,Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R (R Z6729 u54 54) u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3598,(R (R Z7613 u44 44) u108 108),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R (R Z7662 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u90 Z905 90),(R Z5140 u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1867 u68 68),(R Z5955 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2694 u120 120),(R (R (R Z6788 u44 44) u68 68) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3861,(R Z7764 u54 54),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1088 24),(R (R Z5325 u86 86) u87 87),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2055,Z6139,Z2055,Z2055⟩,⟨(R u63 Z3025 63),(R Z6944 u54 54),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4636,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1381,(R (R Z5459 u87 87) u96 96),Z1381,Z1381⟩,⟨Z2318,(R (R Z6474 u44 44) u108 108),Z2318,Z2318⟩,⟨(R Z3225 u122 122),(R (R Z7163 u44 44) u108 108),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z715,(R Z4939 u86 86),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5741 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u108 108),(R (R Z6635 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3432,(R (R (R Z7390 u44 44) u54 54) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R (R Z7687 u54 54) u122 122),(R u65 Z66 65)⟩,⟨Z970,Z5178,Z970,Z970⟩,⟨(R Z1920 u102 102),(R (R (R Z6010 u44 44) u68 68) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6842 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3986 u86 86),(R Z7794 u54 54),(R u24 Z372 24)⟩,⟨(R u24 Z1190 24),(R Z5359 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2110,Z6203,Z2110,Z2110⟩,⟨Z3082,(R (R Z7004 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z577,Z4745,Z577,Z577⟩,⟨Z1413,(R (R Z5503 u87 87) u120 120),Z1413,Z1413⟩,⟨(R u38 Z2353 38),(R (R Z6515 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3251 127),(R Z7236 u54 54),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4989,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5780 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,Z7441,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3758,(R Z7717 u122 122),(R Z139 u68 68)⟩,⟨(R u24 Z988 24),(R Z5203 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1978,Z6043,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R Z6866 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4244 u120 120),(R (R Z7832 u54 54) u122 122),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),(R Z5380 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2144,Z6298,Z2144,Z2144⟩,⟨Z3124,(R Z7067 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4827 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,(R Z5640 u120 120),Z1452,Z1452⟩,⟨Z2377,(R (R Z6552 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R Z7276 u54 54),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),Z5056,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,Z5830,Z1787,Z1787⟩,⟨(R u113 Z2570 113),(R Z6698 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R Z7484 u54 54),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3800,(R (R Z7743 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1038,(R Z5266 u96 96),Z1038,Z1038⟩,⟨(R u38 Z2032 38),Z6090,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2956 113),Z6907,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z492,(R Z4332 u87 87),Z492,Z492⟩,⟨(R u90 Z1328 90),(R (R Z5412 u86 86) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6346 u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3177,(R Z7126 u54 54),Z3177,Z3177⟩⟩,⟨⟨Z689,(R Z4891 u120 120),Z689,Z689⟩,⟨Z1503,(R (R Z5714 u96 96) u120 120),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6594 u54 54),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7346,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5091 u87 87) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1819,(R Z5857 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2632 113),(R Z6738 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7633,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7639,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5125,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨Z2645,(R (R Z6746 u54 54) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z244,Z3830,Z7750,Z244⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5311 u120 120),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2038,Z6102,Z2038,Z2038⟩,⟨Z2976,Z6914,Z2976,Z2976⟩⟩,⟨⟨(R u90 Z501 90),Z4498,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5417 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2230,(R (R Z6430 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3200,(R (R Z7132 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z696,(R Z4905 u86 86),Z696,Z696⟩,⟨Z1514,(R Z5728 u96 96),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6610 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R (R Z7357 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7669,(R u65 Z34 65)⟩,⟨Z935,(R Z5146 u96 96),Z935,Z935⟩,⟨(R u38 Z1873 38),(R Z5978 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2699 u120 120),(R Z6818 u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R (R Z7771 u44 44) u108 108),(R u15 Z309 15)⟩,⟨(R u24 Z1132 24),(R Z5345 u86 86),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2078 u102 102),(R (R Z6150 u44 44) u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 Z3050 127),Z6974,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4682 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1390,(R (R Z5470 u87 87) u120 120),Z1390,Z1390⟩,⟨Z2330,(R Z6488 u54 54),Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R Z7169 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z720,(R Z4945 u86 86),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5750 u96 96) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6647 u54 54),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,Z7423,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R Z7695 u54 54),(R u65 Z71 65)⟩,⟨(R u24 Z976 24),Z5186,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1929 38),(R Z6019 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z6847 u68 68) u122 122),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4038 u120 120),(R (R Z7808 u44 44) u108 108),(R (R Z402 u68 68) u88 88)⟩,⟨(R u24 Z1196 24),(R (R Z5365 u86 86) u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2121,(R (R Z6215 u44 44) u108 108),Z2121,Z2121⟩,⟨(R Z3095 u44 44),(R (R Z7027 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4784 u86 86) u87 87),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u90 Z1422 90),Z5597,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u38 Z2359 38),(R Z6527 u54 54),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3256 127),Z7253,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5008 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1753,Z5817,Z1753,Z1753⟩,⟨(R u113 Z2535 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z7452 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3763,Z7727,Z165⟩,⟨Z1005,(R (R Z5211 u87 87) u96 96),Z1005,Z1005⟩,⟨Z2007,Z6063,Z2007,Z2007⟩,⟨(R u24 Z2878 24),(R (R (R Z6875 u44 44) u68 68) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4272 u86 86) u96 96),(R (R Z7842 u54 54) u122 122),(R u65 Z450 65)⟩,⟨Z1273,(R Z5396 u86 86),Z1273,Z1273⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R Z7080 u54 54),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4864,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R Z5656 u96 96),Z1478,Z1478⟩,⟨Z2386,(R Z6563 u54 54),Z2386,Z2386⟩,⟨(R u63 Z3273 63),(R (R (R Z7286 u44 44) u108 108) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5076 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1798,(R Z5835 u120 120),Z1798,Z1798⟩,⟨(R Z2593 u122 122),(R Z6714 u68 68),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3572,Z7579,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7645,(R u65 Z19 65)⟩,⟨Z864,Z5130,Z864,Z864⟩,⟨Z1837,(R Z5870 u120 120),Z1837,Z1837⟩,⟨Z2670,(R (R Z6762 u54 54) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u38 Z262 38),Z3847,Z7755,(R u38 Z262 38)⟩,⟨(R u24 Z1077 24),(R (R Z5317 u86 86) u87 87),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z2042 38),Z6118,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2988 u26 26),(R Z6930 u54 54),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4542 u96 96) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1343,(R (R Z5443 u87 87) u96 96),Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6442 u54 54),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3212,(R (R Z7140 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z705,Z4917,Z705,Z705⟩,⟨(R Z1522 u26 26),(R Z5732 u96 96),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2476 u44 44),Z6619,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3375,(R (R Z7365 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R (R Z7678 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z951,Z5168,Z951,Z951⟩,⟨(R u38 Z1881 38),(R Z5988 u68 68),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u49 Z2719 49),(R (R (R Z6834 u44 44) u68 68) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R Z7780 u54 54),(R u79 Z335 79)⟩,⟨Z1155,(R Z5350 u86 86),Z1155,Z1155⟩,⟨(R (R Z2082 u102 102) u120 120),Z6159,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u127 Z3061 127),Z6982,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4712 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1400,(R Z5486 u87 87),Z1400,Z1400⟩,⟨Z2345,Z6500,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z7193,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4951 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5764,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7430,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R (R Z7707 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z980,(R Z5191 u120 120),Z980,Z980⟩,⟨(R u38 Z1937 38),(R (R Z6026 u68 68) u122 122),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z6854 u54 54) u68 68),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z406,(R Z4146 u96 96),(R (R Z7817 u54 54) u122 122),Z406⟩,⟨(R u24 Z1202 24),(R (R Z5369 u86 86) u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2133,Z6222,Z2133,Z2133⟩,⟨Z3115,(R Z7032 u54 54),Z3115,Z3115⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4795 u86 86),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1429,(R Z5603 u96 96),Z1429,Z1429⟩,⟨(R u38 Z2363 38),Z6534,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),(R (R Z7260 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5031,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1761 u102 102),Z5823,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2543 49),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,(R Z7467 u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,(R (R Z7732 u54 54) u122 122),(R u1 Z201 1)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5245,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2024,Z6076,Z2024,Z2024⟩,⟨(R u49 Z2917 49),(R (R Z6881 u54 54) u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z472,(R Z4294 u86 86),(R (R (R Z7846 u44 44) u54 54) u108 108),Z472⟩,⟨(R u90 Z1316 90),(R Z5402 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2169,(R (R Z6329 u44 44) u108 108),Z2169,Z2169⟩,⟨(R u127 Z3154 127),Z7114,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4878,Z669,Z669⟩,⟨Z1494,(R Z5662 u96 96),Z1494,Z1494⟩,⟨(R Z2395 u102 102),Z6578,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3296 127),(R (R Z7292 u54 54) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5081 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,Z5842,Z1809,Z1809⟩,⟨(R u49 Z2607 49),(R Z6721 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3585,(R Z7586 u54 54),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z7651 u122 122),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),Z5136,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1850,(R (R Z5935 u44 44) u108 108),Z1850,Z1850⟩,⟨Z2688,(R Z6782 u68 68),Z2688,Z2688⟩⟩,⟨⟨Z275,Z3858,(R (R (R Z7761 u44 44) u54 54) u108 108),Z275⟩,⟨Z1082,(R (R Z5322 u86 86) u87 87),Z1082,Z1082⟩,⟨(R u38 Z2046 38),Z6131,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3018,(R (R Z6941 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z517 15),Z4574,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1371,(R (R Z5456 u87 87) u96 96),Z1371,Z1371⟩,⟨Z2295,Z6458,Z2295,Z2295⟩,⟨Z3219,(R (R Z7158 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z711,(R Z4926 u96 96),Z711,Z711⟩,⟨(R u90 Z1545 90),(R Z5737 u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2494,(R Z6626 u122 122),Z2494,Z2494⟩,⟨Z3417,(R Z7387 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R Z7683 u54 54),(R u1 Z43 1)⟩,⟨(R Z966 u87 87),(R Z5175 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1917,(R Z6006 u68 68),Z1917,Z1917⟩,⟨(R u113 Z2733 113),(R Z6839 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3883,(R (R (R Z7789 u44 44) u54 54) u108 108),(R u24 Z365 24)⟩,⟨(R u24 Z1186 24),(R Z5355 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2104,Z6194,Z2104,Z2104⟩,⟨Z3071,(R (R Z6996 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z568,(R Z4728 u120 120),Z568,Z568⟩,⟨Z1404,(R (R Z5496 u87 87) u120 120),Z1404,Z1404⟩,⟨(R u38 Z2350 38),Z6512,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3248 127),(R (R Z7222 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4980 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6666 u54 54),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z7436,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,Z7714,(R u65 Z128 65)⟩,⟨Z984,(R (R Z5197 u86 86) u96 96),Z984,Z984⟩,⟨(R (R u38 Z1948 38) u54 54),Z6034,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u63 Z2814 63),(R (R Z6861 u54 54) u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4192 u86 86),(R (R (R Z7825 u44 44) u54 54) u108 108),(R u1 Z426 1)⟩,⟨(R Z1257 u26 26),(R Z5375 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2141,(R Z6232 u122 122),Z2141,Z2141⟩,⟨(R (R Z3121 u108 108) u122 122),Z7057,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4802 u87 87) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1440,Z5615,Z1440,Z1440⟩,⟨Z2367,Z6547,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7270 u54 54),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),Z5040,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,Z5827,Z1770,Z1770⟩,⟨(R u49 Z2550 49),(R Z6694 u54 54),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3533,(R (R Z7480 u44 44) u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3794,Z7737,(R u65 Z225 65)⟩,⟨Z1023,(R Z5255 u120 120),Z1023,Z1023⟩,⟨Z2029,(R (R Z6083 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6902,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,(R Z4306 u86 86),(R (R Z7852 u54 54) u122 122),Z486⟩,⟨(R u90 Z1322 90),(R Z5407 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6338,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3165 127),Z7121,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,Z4883,Z682,Z682⟩,⟨Z1499,Z5694,Z1499,Z1499⟩,⟨(R Z2400 u102 102),Z6586,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3319,(R Z7341 u54 54),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z788 79),(R Z5086 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1815,(R Z5850 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2622 113),(R Z6731 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,(R (R Z7618 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,Z7663,(R u65 Z28 65)⟩,⟨(R Z913 u86 86),(R Z5141 u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5958 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2695 u120 120),(R Z6789 u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3863,(R Z7765 u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1090 24),(R (R Z5326 u86 86) u87 87),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2063,Z6142,Z2063,Z2063⟩,⟨(R u63 Z3035 63),(R Z6969 u54 54),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4640 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,(R (R Z5460 u87 87) u96 96),Z1382,Z1382⟩,⟨Z2319,(R (R Z6475 u44 44) u108 108),Z2319,Z2319⟩,⟨(R Z3226 u122 122),(R (R Z7164 u44 44) u108 108),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z716,(R Z4940 u86 86),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5743 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3434,(R Z7393 u54 54),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,Z7689,(R u65 Z67 65)⟩,⟨(R u24 Z971 24),Z5179,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1922 u102 102),(R (R (R Z6011 u44 44) u68 68) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),(R (R (R Z6843 u44 44) u68 68) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z383,(R Z4006 u96 96),(R (R Z7796 u54 54) u122 122),Z383⟩,⟨(R u24 Z1191 24),(R (R Z5360 u86 86) u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2112,Z6207,Z2112,Z2112⟩,⟨Z3084,(R (R Z7011 u44 44) u108 108),Z3084,Z3084⟩⟩,⟨⟨Z579,(R Z4748 u120 120),Z579,Z579⟩,⟨Z1414,(R (R Z5506 u87 87) u120 120),Z1414,Z1414⟩,⟨Z2355,(R (R Z6516 u44 44) u108 108),Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R (R Z7243 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4990,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7442 u54 54),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z150,Z3759,(R (R Z7723 u44 44) u108 108),Z150⟩,⟨(R u24 Z989 24),(R Z5204 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2001,Z6050,Z2001,Z2001⟩,⟨(R u127 Z2846 127),(R (R Z6867 u54 54) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4254 u86 86) u87 87),(R (R Z7833 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),(R Z5381 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2145,Z6302,Z2145,Z2145⟩,⟨(R u63 Z3125 63),Z7071,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4835 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1456,(R Z5650 u120 120),Z1456,Z1456⟩,⟨Z2378,Z6558,Z2378,Z2378⟩,⟨(R u63 Z3269 63),(R (R Z7278 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,(R Z5057 u86 86),Z758,Z758⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨(R u113 Z2571 113),(R Z6703 u54 54),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3557,(R Z7485 u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3823,Z7745,(R u65 Z233 65)⟩,⟨Z1044,(R Z5267 u96 96),Z1044,Z1044⟩,⟨(R u38 Z2033 38),Z6091,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2958 113),Z6908,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4358 u87 87) u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1331 90),(R Z5413 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3184,(R Z7127 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z690,Z4892,Z690,Z690⟩,⟨Z1504,(R Z5715 u96 96),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6595 u54 54),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R (R Z7348 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5095 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,Z5859,Z1821,Z1821⟩,⟨(R u113 Z2633 113),(R Z6739 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7634,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31102 ok31102)
