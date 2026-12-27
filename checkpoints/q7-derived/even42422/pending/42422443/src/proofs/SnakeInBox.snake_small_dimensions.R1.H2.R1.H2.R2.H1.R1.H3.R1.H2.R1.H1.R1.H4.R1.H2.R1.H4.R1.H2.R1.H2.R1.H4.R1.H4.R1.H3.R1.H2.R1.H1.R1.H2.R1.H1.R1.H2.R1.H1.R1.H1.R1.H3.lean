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
private def s28999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 7305793459875714990136) (lf 57349)) (node (lf 1826967) (lf 756688307798474776) (lf 1826967) (lf 1826967)) (node (lf 97926681115941660810297348) (lf 963883577471844430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564843680) (lf 846767993437601800) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 2885804043) (lf 3195205) (lf 13154287684) (lf 2885804043)) (node (lf 57727112224777) (lf 1116978477548437532) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314768011) (lf 860280996711710732) (lf 129207314768011) (lf 129207314768011)) (node (lf 136904835899561) (lf 8560027917512914272268) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013756563) (lf 3228021) (lf 12013756563) (lf 12013756563)) (node (lf 7583670289) (lf 1135009369000722476) (lf 7583670289) (lf 7583670289)) (node (lf 123159329751184) (lf 882810541734133802) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727329300565) (lf 8560136008302017871892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6107144219) (lf 107214866874426) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 7822257256844736544822) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1004423676470984774) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389369917) (lf 6936741474914936373286) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1204363) (lf 3178789) (lf 120958627840056) (lf 1204363)) (node (lf 15100813465) (lf 819738699360550936) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 8265123247394833252438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 891816085010481160) (lf 1925315) (lf 1925315))) (node (node (lf 1140957195) (lf 3440975) (lf 8560280153176907939914) (lf 1140957195)) (node (lf 32438747504683) (lf 92363272060968) (lf 32438747504683) (lf 32438747504683)) (node (lf 663621) (lf 860277698713649172) (lf 663621) (lf 663621)) (node (lf 16846250187) (lf 7453367388276404027404) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321931657349) (lf 3359103) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308986035) (lf 1008919572671741996) (lf 16308986035) (lf 16308986035)) (node (lf 120410953375891) (lf 882810542673657912) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 114359142055956) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 123156241973344) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 102262098100282) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605853) (lf 990907379560972370) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 8560226090190170095654) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 108864268189756) (lf 11074117765)) (node (lf 11342749829) (lf 1116976278525575192) (lf 11342749829) (lf 11342749829)) (node (lf 44535120453701) (lf 1564767) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 936857579513495560) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301723143) (lf 3359067) (lf 5301723143) (lf 5301723143)) (node (lf 24741897609229) (lf 1116985074618204200) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 1004413777510744084) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 7305649324896429572116) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893331) (lf 1008895937198424092) (lf 10268893331) (lf 10268893331)) (node (lf 101167016476820) (lf 1135030259721961516) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327135043605) (lf 945860937725395004) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259417144) (lf 93469494558756) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506840682645) (lf 963849490866225168) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221912093) (lf 1117005965339246656) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 120959097798748) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 7674728333653995716650) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 7748524331441874059332) (lf 13356032135)) (node (lf 1035920284480454790) (lf 819740898383806492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 107758515421192) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 6272559594774731063308) (lf 16577781959) (lf 16577781959))) (node (node (lf 114358941237388) (lf 3309923) (lf 114358941237388) (lf 114358941237388)) (node (lf 7449468967) (lf 837769590141796396) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434513) (lf 909817291058266148) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986913395) (lf 8560054943508725055508) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 123156241842220) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 123151745286190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 945863686705791044) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 846766897684250660) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 963849492611383312) (lf 221207) (lf 221207)) (node (lf 516143) (lf 927851481917931592) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 765693303332175880) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 8117459203021131530290) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286727) (lf 3490073) (lf 8117450199120411656248) (lf 286727)) (node (lf 1318945) (lf 83567179038744) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 9150566958536455831630) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 846770192460890120) (lf 942187) (lf 942187))) (node (node (lf 5033517067) (lf 3342661) (lf 114362497499206) (lf 5033517067)) (node (lf 57728185999369) (lf 8265069172313467502620) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 882810539720867852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117020816129425576) (lf 7305712370893166362636) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 11215908652483279650832) (lf 117653516058668) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 50033618231379) (lf 12819185706) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798484) (lf 7674728321559367811092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361555) (lf 138549404860480) (lf 10537361555) (lf 10537361555)) (node (lf 12416524441) (lf 981884780365217846) (lf 12416524441) (lf 12416524441)) (node (lf 8191345281055680184474) (lf 13556596799) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468946140) (lf 828753598686363686) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1044936276405190712) (lf 7158066364012550996100)) (node (lf 352291) (lf 954846689523925016) (lf 352291) (lf 352291)) (node (lf 127007486189767) (lf 1117010363386036310) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 12616957960) (lf 1876069) (lf 1876069))) (node (node (lf 3020136461) (lf 3211601) (lf 1044949470544724048) (lf 3020136461)) (node (lf 90068884478223274941366282) (lf 1116985074618040360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 761925) (lf 860280997248581652) (lf 761925) (lf 761925)) (node (lf 925803) (lf 882782500563746828) (lf 925803) (lf 925803))) (node (node (lf 10537312389) (lf 3473791) (lf 10537312389) (lf 10537312389)) (node (lf 12416606373) (lf 1008922871206674476) (lf 12416606373) (lf 12416606373)) (node (lf 8929206032956583854226) (lf 945860937456959544) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 8117513229723985657876) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 136352529055856) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 9298113878533520130106) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389402717) (lf 1044950569250971730) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 127554489745446) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 8560199080687033729084) (lf 13221798021)) (node (lf 30239724216359) (lf 85766202294300) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 81368088477704) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 13556596744) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892722831) (lf 3539291) (lf 13892722831) (lf 13892722831)) (node (lf 3020201997) (lf 100059182383148) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125297806) (lf 945837291984273428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159251) (lf 92369916002344) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 100059853537326) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 14966816828) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477928) (lf 7674647265562168016932) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 121508719730837) (lf 8043681215233716191248) (lf 121508719730837) (lf 121508719730837)) (node (lf 11658900736126696767532) (lf 1135023662652096576) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 139103053717661) (lf 738667307118723080) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 108863060230186) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 7674755369545411149892) (lf 22541666230281)) (node (lf 2751782949) (lf 7600896313666168111132) (lf 2751782949) (lf 2751782949)) (node (lf 127556839325892) (lf 115455096930312) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 7305577262904345001996) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3260777) (lf 1204243) (lf 1204243)) (node (lf 4362461229) (lf 963870381587218476) (lf 4362461229) (lf 4362461229)) (node (lf 7584096337) (lf 11006631972) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 7674647256766074994708) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330428900450345598984) (lf 13087146028) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023607) (lf 954876376337989678) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 14966882372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 8117450188125295378468) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 981863891120898064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 981894677446475848) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450695248) (lf 882786895388639240) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293443) (lf 909824989048946738) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 111063023042616) (lf 1106053)) (node (lf 6509830173) (lf 1008889885857513496) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 9298167932724164952142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 990885382684229640) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3293511) (lf 127556637229126) (lf 13624254603)) (node (lf 128105521160357) (lf 8265105201110486532124) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436432397) (lf 909804096918732812) (lf 5436432397) (lf 5436432397)) (node (lf 1117020815994978472) (lf 7674674273965792755724) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10182981044251920580612) (lf 3449251) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439284424723) (lf 136347495432236) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 891817741525762098) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 882786898610257940) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1008919579315667022) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424628641944) (lf 8043708257722201391158) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1810525) (lf 990902975072010314) (lf 1810525) (lf 1810525)) (node (lf 139104999932092) (lf 846767997195878438) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 7748515319844572790844) (lf 2483101701)) (node (lf 1400995) (lf 1134990677303099416) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 9150593986731289870426) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258149) (lf 909834881834975240) (lf 7047258149) (lf 7047258149))) (node (node (lf 79174300680324) (lf 3277139) (lf 990907374527807570) (lf 79174300680324)) (node (lf 128655344099490) (lf 819747495453573160) (lf 128655344099490) (lf 128655344099490)) (node (lf 44535523139655) (lf 860290892853379092) (lf 44535523139655) (lf 44535523139655)) (node (lf 925797) (lf 909804098328018956) (lf 925797) (lf 925797))) (node (node (lf 7822122132367603810436) (lf 954852740864573456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12013838485) (lf 981902372551442476) (lf 12013838485) (lf 12013838485)) (node (lf 64327672045651) (lf 1004423675531460664) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 9933062164) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 8043465042451602014224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 1135009369001164858) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 14967079004) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 101166478721066) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 115461338054716) (lf 2617319431)) (node (lf 56628540137479) (lf 963856087935975452) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729259970569) (lf 105014769303560) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1044949469739221000) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957193) (lf 3440993) (lf 1140957193) (lf 1140957193)) (node (lf 368653) (lf 113254932529196) (lf 368653) (lf 368653)) (node (lf 5436465225) (lf 1004423673115541524) (lf 5436465225) (lf 5436465225)) (node (lf 131407344877774) (lf 6936741465019331723284) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14429905047) (lf 13086605356) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669491) (lf 102258876825646) (lf 135802102669491) (lf 135802102669491)) (node (lf 120960574963860) (lf 122608163913788) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153058410315186360) (lf 7305739405685070168100) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939732) (lf 7896134284241535614992) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 119854284357696) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 891789696731021320) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657838145) (lf 8560226092389193351210) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 114362363281476) (lf 79791760533807327459983364)) (node (lf 2751782921) (lf 9150422815860589019164) (lf 2751782921) (lf 2751782921)) (node (lf 6107553867) (lf 1826824) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 666609718449569804) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5570256915) (lf 3195245) (lf 5570256915) (lf 5570256915)) (node (lf 7583686697) (lf 1135007169977434156) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192721) (lf 1044940127917113380) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 7231952420594004721684) (lf 16846315699) (lf 16846315699))) (node (node (lf 87971199107220) (lf 13086752814) (lf 87971199107220) (lf 87971199107220)) (node (lf 35737953443865) (lf 1135020364117164078) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 107764958265412) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 111061680865316) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 702645107706527768) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 1117002666804641864) (lf 614467) (lf 614467)) (node (lf 12987084341976450596896) (lf 9932275720) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178761) (lf 8560226096787239862322) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8117504242315940200504) (lf 1597573)) (node (lf 10805813401) (lf 819738698689396760) (lf 10805813401) (lf 10805813401)) (node (lf 56630687899719) (lf 963886876006727764) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990887) (lf 846777889042399240) (lf 1990887) (lf 1990887))) (node (node (lf 13624369291) (lf 3457353) (lf 115462277578826) (lf 13624369291)) (node (lf 1044936279962468516) (lf 9298140883638609985564) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 761931) (lf 14966423564) (lf 761931) (lf 761931)) (node (lf 876587) (lf 7453331359479384997900) (lf 876587) (lf 876587))) (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (node (lf 12550856883) (lf 109958679560236) (lf 12550856883) (lf 12550856883)) (node (lf 118211795902611) (lf 14966734898) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986798647) (lf 111060607123476) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 14698373275) (lf 14698373275)) (node (lf 67623924949035) (lf 900822184887844922) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869909) (lf 1004423677142073424) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 7453376409769309945894) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 882808888842813500) (lf 2483200005)) (node (lf 10773348923201055662114) (lf 8043735262827291246616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8486430125394151096454) (lf 1135030259722092640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 990899676335603720) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 4094009387) (lf 837761893963087912) (lf 4094009387) (lf 4094009387)) (node (lf 131405666967755) (lf 891794096455729172) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594113032236) (lf 8560280119092047478796) (lf 13429788193594113032236) (lf 13429788193594113032236))) (node (node (lf 3691192343) (lf 107212048302096) (lf 3691192343) (lf 3691192343)) (node (lf 12684927125) (lf 1008926169741606956) (lf 12684927125) (lf 12684927125)) (node (lf 64327135158293) (lf 891817742196850748) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 6936741473815424745508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230805) (lf 837748699420786704) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 954876376337989696) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 15571083368) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 8560136020396645777450) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 12617416764) (lf 11208351879)) (node (lf 100616656707719) (lf 1134992876326191132) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532530700077006856) (lf 105015977410568) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257863) (lf 15570108424) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059469) (lf 3539297) (lf 114908697059469) (lf 114908697059469)) (node (lf 3154468903) (lf 123151745138732) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 860285396368900132) (lf 53331750412361) (lf 53331750412361)) (node (lf 1056881) (lf 7674611227969055965204) (lf 1056881) (lf 1056881))) (node (node (lf 31337759301653) (lf 109962102112300) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 113254932676654) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 909834883244310596) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 7231970443788607258660) (lf 8389615723) (lf 8389615723))) (node (node (lf 270363) (lf 9298086833846011674640) (lf 270363) (lf 270363)) (node (lf 1564735) (lf 138546787516480) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 9395339272) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 101167015591986) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 79791760605869320014209028) (lf 3506497) (lf 8117513256112264724548) (lf 79791760605869320014209028)) (node (lf 3825541157) (lf 954848888547180572) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 14966226952) (lf 6107521035) (lf 6107521035)) (node (lf 108807456308923179341512744) (lf 7305649320498383061004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 4362444841) (lf 954865381221548076) (lf 4362444841) (lf 4362444841)) (node (lf 123709085524113) (lf 860285396771553322) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528306159701) (lf 828743703081713684) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101165808427156) (lf 1008906383028650038) (lf 101165808427156) (lf 101165808427156)) (node (lf 11511308769138242404392) (lf 123152819290158) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 104576584825608357357961242) (lf 13289119814) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067573) (lf 936838890231824420) (lf 8658067573) (lf 8658067573))) (node (node (lf 1564827) (lf 9150287705672744402968) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 8265096221399022469198) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 828752495148040200) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326217) (lf 127555295051826) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 7453367412465659838520) (lf 155653)) (node (lf 1564815) (lf 9150341748868272947224) (lf 1564815) (lf 1564815)) (node (lf 125908377215173) (lf 9298122896727891165262) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 882796790993436680) (lf 876647) (lf 876647))) (node (node (lf 5033287691) (lf 3227973) (lf 990899677946413124) (lf 5033287691)) (node (lf 3825541129) (lf 1134992876326354972) (lf 3825541129) (lf 3825541129)) (node (lf 1053962173398212802) (lf 860285394758287372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108474212521) (lf 738667312487628812) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14161240211) (lf 3277173) (lf 14161240211) (lf 14161240211)) (node (lf 7583834153) (lf 109955995140140) (lf 7583834153) (lf 7583834153)) (node (lf 1008921229322158224) (lf 891817740988891178) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 112434676557187077582389332) (lf 846758101591228436) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3959644179) (lf 123156241842240) (lf 3959644179) (lf 3959644179)) (node (lf 16711622839) (lf 9297996782744185028662) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1044943978019749958) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 97867675353126) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3195173) (lf 127555697705016) (lf 1335435)) (node (lf 15100813457) (lf 819738702581776408) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 981902374027870294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 909830483788398600) (lf 1925283) (lf 1925283))) (node (node (lf 1946263563) (lf 3457359) (lf 120960238452816) (lf 1946263563)) (node (lf 32438747488267) (lf 900812289283031080) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436383245) (lf 738671709124853780) (lf 5436383245) (lf 5436383245)) (node (lf 16846250155) (lf 107761535320076) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537345173) (lf 3383707) (lf 10537345173) (lf 10537345173)) (node (lf 102816619585683) (lf 113257214492716) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056162730178) (lf 891817741928415288) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 8117504222524730900500) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 123158389456992) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648939) (lf 1116994970222854202) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 990907373118521426) (lf 6510321749) (lf 6510321749)) (node (lf 2105591) (lf 115459861659686) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 8117459208518689669180) (lf 13221601413)) (node (lf 15369314469) (lf 9298275989428408090648) (lf 15369314469) (lf 15369314469)) (node (lf 57729259987013) (lf 127556167467103) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 13288128520) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301985295) (lf 3391835) (lf 5301985295) (lf 5301985295)) (node (lf 3020251173) (lf 8265069178910537269288) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717199) (lf 936853735786283028) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 7674584206371291693076) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893319) (lf 107212853608476) (lf 10268893319) (lf 10268893319)) (node (lf 103366039732372) (lf 136347495825452) (lf 103366039732372) (lf 103366039732372)) (node (lf 12544200348022960848916) (lf 12616982588) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710125199416) (lf 8560054952304818077732) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506840682637) (lf 79172353769488) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 1135020364117164096) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 122610311397468) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067553) (lf 107763548586026) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 891803995751956615) (lf 3391803) (lf 108864805060676) (lf 891803995751956615)) (node (lf 8486322021408760414342) (lf 9297978754052024352796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 108864469516296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 6567707499954620760076) (lf 16577781927) (lf 16577781927))) (node (node (lf 936836693155233932) (lf 3342691) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 61026049777679) (lf 100059853537324) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 945860936114782244) (lf 6510223433) (lf 6510223433)) (node (lf 8255348851) (lf 7231925398996240449556) (lf 8255348851) (lf 8255348851))) (node (node (lf 31338296188937) (lf 7516553251) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 7516717102) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 945863680263340100) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599019) (lf 7453367401470543560740) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 9150548910053085855760) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 8265105225299742343240) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 801722100888010760) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 891810590539431986) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3522841) (lf 882806689819557944) (lf 548871)) (node (lf 2214830105) (lf 900803493190008856) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276696404162) (lf 9298140911126400680014) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 106994141370981130044981282) (lf 882798990016725000) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3162439) (lf 8560226107782356140102) (lf 9597722763)) (node (lf 101716168335525) (lf 7896161312436369653788) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436432453) (lf 882782499154460684) (lf 5436432453) (lf 5436432453)) (node (lf 1049465172316979368) (lf 97865930522636) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46730922074131) (lf 3375481) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124825265393434640) (lf 119852807749676) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 63227757764691) (lf 14966669354) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172250566740) (lf 7748515297854340235284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537361547) (lf 1008916278633300040) (lf 10537361547) (lf 10537361547)) (node (lf 16711622825) (lf 100063074844726) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 13557555274) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468946108) (lf 7231970444888118886438) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1089541) (lf 3326245) (lf 7305793462074738245692) (lf 1089541)) (node (lf 417827) (lf 1008889885857677336) (lf 417827) (lf 417827)) (node (lf 113812943986823) (lf 1135024762163953750) (lf 113812943986823) (lf 113812943986823)) (node (lf 860261) (lf 990895278289027080) (lf 860261) (lf 860261))) (node (node (lf 86321394720907) (lf 3244369) (lf 120960372670546) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 1134999473395957800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 565261) (lf 860285395295158292) (lf 565261) (lf 565261)) (node (lf 7584178221) (lf 108861046964236) (lf 7584178221) (lf 7584178221))) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416606357) (lf 116555749425196) (lf 12416606357) (lf 12416606357)) (node (lf 8929206034056095482002) (lf 12348547128) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 945837293393559572) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 138551552344176) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 8265105217603160948794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321693) (lf 115461539659858) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 11141021734) (lf 2056439) (lf 2056439)))) (node (node (node (lf 882795696851353733) (lf 3195187) (lf 114361826410556) (lf 882795696851353733)) (node (lf 30239724199943) (lf 900805692213264412) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 105013292728328) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1044946171204288520) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892706443) (lf 3318163) (lf 13892706443) (lf 13892706443)) (node (lf 368677) (lf 102258474074156) (lf 368677) (lf 368677)) (node (lf 8781650092566125265038) (lf 12819005460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110620845065368920025317422) (lf 7231871355800711905300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429642899) (lf 107213658521640) (lf 14429642899) (lf 14429642899)) (node (lf 65424633258023) (lf 954863182198259758) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 1004423675799896124) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315186360) (lf 97867541135396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121508719730829) (lf 8265042144118633463824) (lf 121508719730829) (lf 121508719730829)) (node (lf 11658900736126696767516) (lf 981902372551442496) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1135030266232520916) (lf 765688905285599240) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034753) (lf 7674755355251759988778) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133852274697) (lf 3244349) (lf 111063828348996) (lf 40133852274697)) (node (lf 31338833174565) (lf 7822257242551085383708) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557309112518) (lf 122609640030216) (lf 127557309112518) (lf 127557309112518)) (node (lf 66528037642343) (lf 7453151215494289850380) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 3309929) (lf 1812111379) (lf 1812111379)) (node (lf 3154485265) (lf 1008906378532012076) (lf 3154485265) (lf 3154485265)) (node (lf 6510223377) (lf 14966620196) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 7748434233061047418900) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 136350381572140) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 981897974504865838) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 990899676537126980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 8560172045895129923620) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 1008885488885170192) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 9298140907827865796680) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 891794094777597960) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3318163) (lf 7748569357542543196210) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 8117477220718175928376) (lf 1138821)) (node (lf 4362346521) (lf 83570400264216) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 1117005965339525198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 846774590507466760) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3342663) (lf 13288505414) (lf 11476787339)) (node (lf 101166412513444) (lf 963856089681149980) (lf 101166412513444) (lf 101166412513444)) (node (lf 6241738821) (lf 945860934504169484) (lf 6241738821) (lf 6241738821)) (node (lf 1925227) (lf 101164465455116) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046450943836164) (lf 3506553) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11289920815357227327522) (lf 138546787123244) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020455122562727954) (lf 909832140035276850) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 108861583835156) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 113262784806990) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 8265123229802647207990) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 13960208464) (lf 6510321755) (lf 6510321755)) (node (lf 140754468700348) (lf 7748515307749944885286) (lf 140754468700348) (lf 140754468700348)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 107764756545596) (lf 4630585349)) (node (lf 1466531) (lf 8043708241229526974488) (lf 1466531) (lf 1466531)) (node (lf 118211393151111) (lf 9298167939321234718810) (lf 118211393151111) (lf 118211393151111)) (node (lf 958565) (lf 936856480001851400) (lf 958565) (lf 958565))) (node (node (lf 85771571798154) (lf 3293523) (lf 127558113624156) (lf 85771571798154)) (node (lf 128654337392778) (lf 819747498674798632) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929465358) (lf 882810540257738772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1024113) (lf 120955675049996) (lf 1024113) (lf 1024113))) (node (node (lf 1237015) (lf 954870333050617872) (lf 1237015) (lf 1237015)) (node (lf 12685090981) (lf 117655261069356) (lf 12685090981) (lf 12685090981)) (node (lf 51132995624981) (lf 1044940129259290680) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 990873289667346452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663780156267462668) (lf 684626315713904656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 109958679560256) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 15570108479) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 7231970447087142141994) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 945859283626115132) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 1008892084880769052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 105015306240008) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 14093533192) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 3473761) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094009381) (lf 116553870065708) (lf 4094009381) (lf 4094009381)) (node (lf 6510223439) (lf 1044940126843371540) (lf 6510223439) (lf 6510223439)) (node (lf 7584211049) (lf 7231889370199221420052) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026202252887867526) (lf 10939269164) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 102262098051118) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112082825364) (lf 891820483057057855) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200363192) (lf 7674674287159932289060) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8117414157133615939724) (lf 8043708236831480463376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 123152819290176) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232471708) (lf 909804095508938760) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050873) (lf 120957688315946) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 8560226106682844512324) (lf 79791760605864921497911300)) (node (lf 7046766631) (lf 9297996768450533867548) (lf 7046766631) (lf 7046766631)) (node (lf 7181295691) (lf 120959097602056) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642313) (lf 6272631652368769122316) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570453523) (lf 3244397) (lf 5570453523) (lf 5570453523)) (node (lf 4362461201) (lf 102258876825644) (lf 4362461201) (lf 4362461201)) (node (lf 101553901350691461298454544) (lf 105014367256612) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16309182643) (lf 7674674278363839266836) (lf 16309182643) (lf 16309182643))) (node (node (lf 828750302635278484) (lf 109964249595950) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524816023593) (lf 116555749425198) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278219) (lf 909835989198389318) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8117477209723059650596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 702645109048705048) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1135017065582559304) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 990873288056143880) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211529) (lf 115460666966066) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 8560226100085774745656) (lf 1138823)) (node (lf 10805813393) (lf 83567179055128) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 9298122900026426048596) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892547) (lf 882806686598234120) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3162443) (lf 120959835799626) (lf 13624500363)) (node (lf 127555698237606) (lf 9298167905236374257692) (lf 127555698237606) (lf 127555698237606)) (node (lf 6241738765) (lf 990896930777956364) (lf 6241738765) (lf 6241738765)) (node (lf 7181262891) (lf 103363488743436) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312403) (lf 3375485) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 1117002666804314156) (lf 12282388627) (lf 12282388627)) (node (lf 133605361361107) (lf 1044940128856637490) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 8117477200926966628372) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 117658683834454) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 927843783054721082) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 14094426194) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 108862791794726) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 7453376421863937851452) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1135043453861691504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1044942872669356040) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301739535) (lf 3408215) (lf 5301739535) (lf 5301739535)) (node (lf 3020251149) (lf 7822257249148155150376) (lf 3020251149) (lf 3020251149)) (node (lf 114912858300559) (lf 1004411578487455764) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 89620398571544) (lf 5838675991) (lf 5838675991)) (node (lf 846777896962130068) (lf 119854284357676) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 64327672045637) (lf 891816086688284732) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 7231889378995314442276) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 103914386186381) (lf 79169132527632) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 981897974504865856) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 1564788) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 846770196219133994) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 1044938475428446268) (lf 13355835527)) (node (lf 127005875314855) (lf 85766202310684) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 122608163454984) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 950280) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817677) (lf 3162467) (lf 114909770817677) (lf 114909770817677)) (node (lf 3154468879) (lf 7516569644) (lf 3154468879) (lf 3154468879)) (node (lf 62127843434569) (lf 882810541331480612) (lf 62127843434569) (lf 62127843434569)) (node (lf 925777) (lf 7748398204264028389396) (lf 925777) (lf 925777))) (node (node (lf 31337759301641) (lf 109964249595948) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 116553870213166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 936856480001851455) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 7305757420083579682852) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 7896161305839299887120) (lf 270359) (lf 270359)) (node (lf 532543) (lf 1135043453861691456) (lf 532543) (lf 532543)) (node (lf 778327) (lf 990868890009567240) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 103366038880306) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138699) (lf 3522881) (lf 945863681672626244) (lf 1138699)) (node (lf 2751766537) (lf 963856087936139292) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233317385788735498) (lf 860268902083624972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751456828358694338600) (lf 7453223273088327909388) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 7583670313) (lf 1008908577555300396) (lf 7583670313) (lf 7583670313)) (node (lf 123159329751240) (lf 860288695306485802) (lf 123159329751240) (lf 123159329751240)) (node (lf 68727329415253) (lf 7231970434992514236436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 102265520652346) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 136347495825454) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357895706) (lf 13288333382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389566557) (lf 127554355527716) (lf 8389566557) (lf 8389566557))) (node (node (lf 1826971) (lf 756688303235072024) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 954876378217087054) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 909817289648668680) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178773) (lf 11946328114) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 7674728341350577111096) (lf 286725)) (node (lf 1826959) (lf 83565971079192) (lf 1826959) (lf 1826959)) (node (lf 117111478853765) (lf 8265123242996786741326) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 909818389160312840) (lf 942183) (lf 942183))) (node (node (lf 2885902347) (lf 3260741) (lf 1044942873474957380) (lf 2885902347)) (node (lf 7046897705) (lf 9298059818845317169180) (lf 7046897705) (lf 7046897705)) (node (lf 981897982089117834) (lf 860288693293219852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835670185) (lf 7305676342096147333132) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161436819) (lf 3309941) (lf 14161436819) (lf 14161436819)) (node (lf 7583637521) (lf 113254932676652) (lf 7583637521) (lf 7583637521)) (node (lf 123159329702032) (lf 909832139498405930) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724936103172250681444) (lf 7305793440084505690132) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959644171) (lf 10939662400) (lf 3959644171) (lf 3959644171)) (node (lf 101717107875993) (lf 954863182198341686) (lf 101717107875993) (lf 101717107875993)) (node (lf 120410684874907) (lf 108864469893190) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 6936804525309719674918) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3227941) (lf 12348981304) (lf 1597579)) (node (lf 303139) (lf 9150404799263056248856) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 1008923971792142422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 936852081955274760) (lf 1990851) (lf 1990851))) (node (node (lf 1946296333) (lf 3490127) (lf 127557308317776) (lf 1946296333)) (node (lf 58827831894059) (lf 954855485616783400) (lf 58827831894059) (lf 58827831894059)) (node (lf 761937) (lf 747678908379611156) (lf 761937) (lf 761937)) (node (lf 15772246187) (lf 8117450174931155845132) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876933) (lf 3408255) (lf 10268876933) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 1117005965339246636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8043744303020015894674) (lf 909832140437930040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 936830094138802196) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 1117015863829921888) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 1135009369000771642) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 1004423677276291154) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 945847188998209574) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 111063291478076) (lf 11074183301)) (node (lf 1026913085091496068) (lf 85764994334748) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 40136939708425) (lf 12818743391) (lf 40136939708425) (lf 40136939708425)) (node (lf 127558718357668) (lf 1044943972181000200) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 9731956875) (lf 3440987) (lf 9731956875) (lf 9731956875)) (node (lf 4094009387) (lf 1116985074618597416) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092566125297862) (lf 1004417076045676564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960527) (lf 90169885884436) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282175639) (lf 92369915838504) (lf 12282175639) (lf 12282175639)) (node (lf 103366442385556) (lf 138546787516460) (lf 103366442385556) (lf 103366442385556)) (node (lf 12544308438262509879316) (lf 12819333180) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775456441) (lf 7305712384087305895972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386137229) (lf 963849490866372624) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 963886874261880896) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 127556167565416) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067521) (lf 8560172049193664806954) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13745036271623) (lf 3440955) (lf 8560181070686570725444) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 837755296893321244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362699792580) (lf 111063492804616) (lf 114362699792580) (lf 114362699792580)) (node (lf 15503777959) (lf 6936642381429482881036) (lf 15503777959) (lf 15503777959))) (node (node (lf 114359947894926) (lf 3178857) (lf 114359947894926) (lf 114359947894926)) (node (lf 91277957943849737030778894) (lf 900819985864507436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965257) (lf 945846088077295652) (lf 7583965257) (lf 7583965257)) (node (lf 7852679251) (lf 7305712375291212873748) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330320810210796666888) (lf 10939662380) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737953558569) (lf 136347495432238) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 13154902084) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 7674728330355460833316) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 9298122862643030704144) (lf 778267) (lf 778267)) (node (lf 1564855) (lf 963880278936961096) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 828743699054886920) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 111062620389426) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 108863999754296) (lf 155659)) (node (lf 2214830097) (lf 927825091356885016) (lf 2214830097) (lf 2214830097)) (node (lf 954873085387358340) (lf 1008919573745631310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892581) (lf 909820588183601160) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3211591) (lf 115462009143366) (lf 10403029131)) (node (lf 128104447402149) (lf 8265096193911231774748) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241787979) (lf 891817738975625228) (lf 6241787979) (lf 6241787979)) (node (lf 9150634525732254580904) (lf 7231952416195958210572) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835160998084624) (lf 123151745286188) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 50033618214931) (lf 105014769909802) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 109964249923656) (lf 12550643867) (lf 12550643867)) (node (lf 16711622809) (lf 1116992771199598646) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 13556768842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 7305757421183091310630) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 872488965) (lf 3162407) (lf 7453367414664683094076) (lf 872488965)) (node (lf 1351843) (lf 83570400428056) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 9298276023513268551766) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 103361878130696) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 3162451) (lf 127557442535506) (lf 86321394720901)) (node (lf 129205167022219) (lf 92363272077352) (lf 129205167022219) (lf 129205167022219)) (node (lf 761869) (lf 860288693830090772) (lf 761869) (lf 761869)) (node (lf 1024107) (lf 111060070252556) (lf 1024107) (lf 1024107))) (node (node (lf 14295474325) (lf 89619861700624) (lf 14295474325) (lf 14295474325)) (node (lf 12685041829) (lf 1117009263874179116) (lf 12685041829) (lf 12685041829)) (node (lf 1744981) (lf 12819300408) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 120956211920916) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127537679366701088780) (lf 684626311284719632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 9298140900131284402234) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 14765514844) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 97867943788586) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3227955) (lf 8560226102284798001212) (lf 1105927)) (node (lf 56628540203047) (lf 927827290380140572) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 81370235961352) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 13959299080) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 3375457) (lf 13892706439) (lf 13892706439)) (node (lf 4094009357) (lf 4295344172) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092016033906830) (lf 9932890132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 7748380189865518874644) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159239) (lf 107213658914856) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 100063074762798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1044940129527726140) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477880) (lf 6936804524210208047140) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6936696433977169445004) (lf 900799097828081680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11658900734477227884572) (lf 117655261069376) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1008927827197329564) (lf 846753699786227720) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969249) (lf 111062083518506) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40134926082057) (lf 3277117) (lf 909834884653596740) (lf 40134926082057)) (node (lf 22542605918217) (lf 8264979100320919928860) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557309112516) (lf 1564680) (lf 127557309112516) (lf 127557309112516)) (node (lf 62129454243881) (lf 7674512144379207122956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 7583686701) (lf 100063074762796) (lf 7583686701) (lf 7583686701)) (node (lf 7583965201) (lf 990896932388569124) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 97866467393556) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715631349909) (lf 138546787147820) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136297) (lf 113257214492718) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 1044942878508122180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 882795694703280164) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 9150593946049359642640) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 1008916275210747976) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 909808493555515400) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 114361155321906) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7748569360841078079544) (lf 1204357)) (node (lf 6509830169) (lf 1116976278525018136) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1135020364117442638) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 945853783786012680) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3375433) (lf 114362765934666) (lf 13624270987)) (node (lf 1044936279962468516) (lf 9298122869240100470812) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 614469) (lf 12818939916) (lf 614469) (lf 614469)) (node (lf 909419) (lf 7231970430594467725324) (lf 909419) (lf 909419))) (node (node (lf 10182981046451145187332) (lf 3539321) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11289920813158002606098) (lf 954873077803057196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410953392339) (lf 945860937054306354) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 891794097865015316) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1008922875703066708) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 1116992771199991862) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 13959422032) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 107763280150566) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 8117450201319434911804) (lf 1409392645)) (node (lf 1351717) (lf 8265069170114444247064) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093634) (lf 1135026961187209306) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 827461) (lf 945863679390810120) (lf 827461) (lf 827461))) (node (node (lf 85771370446980) (lf 3342675) (lf 14764900444) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 9150404808059149271080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 882786897200971796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 925741) (lf 127552744914956) (lf 925741) (lf 925741))) (node (node (lf 1677910035) (lf 1008895936393117712) (lf 1677910035) (lf 1677910035)) (node (lf 12685090965) (lf 1117010363385823276) (lf 12685090965) (lf 12685090965)) (node (lf 64327135158341) (lf 105015709433912) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 6936723459416915230756) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736230924) (lf 702640709660016656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 1117002666804314176) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369885) (lf 15570821224) (lf 8389369885) (lf 8389369885)) (node (lf 2023647) (lf 7674692304856976687146) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 120958896275516) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 85769423519772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023300) (lf 122607492284424) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040927463) (lf 115456506216456) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957261) (lf 3490145) (lf 5435957261) (lf 5435957261)) (node (lf 3020201997) (lf 117653515911212) (lf 3020201997) (lf 3020201997)) (node (lf 7583965263) (lf 105013293514772) (lf 7583965263) (lf 7583965263)) (node (lf 7584161873) (lf 7305676346494193844244) (lf 7584161873) (lf 7584161873))) (node (node (lf 1253401) (lf 4496818220) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1135009369000722478) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 891820491177246788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 101166076067876) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 8265069165716397735952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 1135030259721961536) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 936825693675814920) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 127554758180906) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 936856482417868868) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 900805692213428252) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 127556167467016) (lf 5302214667) (lf 5302214667)) (node (lf 66527500509225) (lf 6936714439023520940044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3260781) (lf 10134659219) (lf 10134659219)) (node (lf 7583834159) (lf 900822184887795756) (lf 7583834159) (lf 7583834159)) (node (lf 114912858284177) (lf 12819152934) (lf 114912858284177) (lf 114912858284177)) (node (lf 1126035163082014898) (lf 101165002326036) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 101165338640532) (lf 10939662382) (lf 101165338640532) (lf 101165338640532)) (node (lf 66524816023577) (lf 1008923970718318638) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278171) (lf 945864786217418822) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 909817292467552292) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 8043483061248158040088) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 7896161339924160348238) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 81371645247496) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260681) (lf 8560235103986494619698) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 936849885348102200) (lf 1204359)) (node (lf 15100813469) (lf 83570400280600) (lf 15100813469) (lf 15100813469)) (node (lf 56630687883271) (lf 1008922872280514644) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892515) (lf 12348489736) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 127556905664586) (lf 7453250302387237781643)) (node (lf 127555698237604) (lf 1134992876326748188) (lf 127555698237604) (lf 127555698237604)) (node (lf 614413) (lf 1044940126306500620) (lf 614413) (lf 614413)) (node (lf 16040943819) (lf 8560136003903971360780) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308953267) (lf 1135017065582231596) (lf 16308953267) (lf 16308953267)) (node (lf 120410819158163) (lf 122607492825138) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 909808496374530068) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 117660831318102) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 954865381221597242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 14093639762) (lf 8389369947) (lf 8389369947)) (node (lf 974943) (lf 111061815083046) (lf 974943) (lf 974943)))) (node (node (node (lf 4630814725) (lf 3260715) (lf 7674737350748855124028) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 8265123213309972791320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 105012756471820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 107759924707336) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301723147) (lf 3424599) (lf 5301723147) (lf 5301723147)) (node (lf 368683) (lf 954855485616947240) (lf 368683) (lf 368683)) (node (lf 131405666967751) (lf 909832138022010900) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211051) (lf 6567779561946705330196) (lf 7584211051) (lf 7584211051))) (node (node (lf 5838659591) (lf 954870333587488792) (lf 5838659591) (lf 5838659591)) (node (lf 103366442500260) (lf 123152819290156) (lf 103366442500260) (lf 103366442500260)) (node (lf 51132995510293) (lf 909830485197799484) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 7305676355290286866468) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572230797) (lf 79172353753104) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 1008919572671742016) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766869) (lf 950367) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445859000902036996286) (lf 7305793452179133595690) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 7453376426261984362564) (lf 11208417415)) (node (lf 819747502366670982) (lf 85769423536156) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 107756703440904) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 120954064437256) (lf 16040911047) (lf 16040911047))) (node (node (lf 87970662170764) (lf 3195235) (lf 87970662170764) (lf 87970662170764)) (node (lf 7449468971) (lf 136347495284780) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192783) (lf 891817740586237988) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584161873) (lf 93468420816916) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143619751945) (lf 113260637044780) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 117653516058670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248573974) (lf 936856481008582724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 103365099356196) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 8043744265628499492880) (lf 270351) (lf 270351)) (node (lf 516155) (lf 8043708267617806041160) (lf 516155) (lf 516155)) (node (lf 778319) (lf 1044912086343319560) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 107764085456946) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 120959433146436) (lf 2885787659)) (node (lf 7046766629) (lf 1008892084880932892) (lf 7046766629) (lf 7046766629)) (node (lf 129207314800843) (lf 1004384090159480844) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915945) (lf 7674584201973245181964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 4362444817) (lf 102262098051116) (lf 4362444817) (lf 4362444817)) (node (lf 1008921229322158224) (lf 860290894329774122) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727597867109) (lf 7674692292762348781588) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378251) (lf 1008908582051905594) (lf 1946378251) (lf 1946378251)) (node (lf 11511308769138242289688) (lf 138546787516462) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 121510733439179) (lf 14966898758) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389566525) (lf 11006804004) (lf 8389566525) (lf 8389566525))) (node (node (lf 1237135) (lf 6715371531134182948888) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 8043744299713359953998) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 11006148616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 103366441533496) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 107764488110136) (lf 155655)) (node (lf 8191210140627507527822) (lf 819738698689380376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125907571875973) (lf 981897975981359182) (lf 125907571875973) (lf 125907571875973)) (node (lf 843811) (lf 11140382728) (lf 843811) (lf 843811))) (node (node (lf 5033385995) (lf 3293509) (lf 111063962566726) (lf 5033385995)) (node (lf 7046766601) (lf 8043708243428550230044) (lf 7046766601) (lf 7046766601)) (node (lf 1053955576127045770) (lf 846753702135431180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117020816129425608) (lf 8560054939110678544396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834129) (lf 116553870213164) (lf 7583834129) (lf 7583834129)) (node (lf 1728595) (lf 945860936517435434) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316500) (lf 7453367392674450538516) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107389979) (lf 13087146048) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297257) (lf 963870381587300406) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675210) (lf 945866978798223434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 101166210285606) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597587) (lf 3260709) (lf 990893080876646456) (lf 1597587)) (node (lf 319523) (lf 9297978751853001097240) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 9298167937122211463254) (lf 118211393167559) (lf 118211393167559)) (node (lf 8929278100447367282850) (lf 945859281344233480) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3020038157) (lf 3539279) (lf 13959594064) (lf 3020038157)) (node (lf 90068884532267570048622626) (lf 92366493286440) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 663565) (lf 1004393986301149204) (lf 663565) (lf 663565)) (node (lf 1126030764498567338) (lf 8560172032700990390284) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14295441557) (lf 3441023) (lf 14295441557) (lf 14295441557)) (node (lf 12685090995) (lf 1135020364117164076) (lf 12685090995) (lf 12685090995)) (node (lf 8929188018558074372242) (lf 936853738202202168) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 115458653700116) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 1117015865977405536) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393259) (lf 8265069188806141919290) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 1044950575089516626) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 120957419880486) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3326257) (lf 8117477222917199183932) (lf 13221666949)) (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 105012755791880) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 936859778536783880) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3490139) (lf 9731956871) (lf 9731956871)) (node (lf 3020251149) (lf 1134999473396514856) (lf 3020251149) (lf 3020251149)) (node (lf 8191291231262545068174) (lf 945860935041040404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 738671710534139924) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429659287) (lf 107213658357800) (lf 14429659287) (lf 14429659287)) (node (lf 1499191) (lf 1135043453861691436) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 12617244732) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956185273) (lf 7453286336677250744356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572181645) (lf 79172353916944) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 116555749425216) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 666609712007053320) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 7453376411968333201450) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 40133852209159) (lf 3506491) (lf 891820486144081988) (lf 40133852209159)) (node (lf 1384489) (lf 7379535384781250838556) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 115461539381256) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 7231790286609372577804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114359947894924) (lf 3211625) (lf 114359947894924) (lf 114359947894924)) (node (lf 3154485289) (lf 954863182198259756) (lf 3154485289) (lf 3154485289)) (node (lf 5436416017) (lf 12819136548) (lf 5436416017) (lf 5436416017)) (node (lf 7852679219) (lf 7453286327881157722132) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428900450345598996) (lf 7516741676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558553) (lf 109958679560238) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 13154115652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 107763145932836) (lf 16980598971) (lf 16980598971))) (node (node (lf 778263) (lf 8265123208911926280208) (lf 778263) (lf 778263)) (node (lf 4362575929) (lf 8265123239698251857992) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 846758097832804360) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 8117477217419641045042) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 7674755362948341383224) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 954846689523761176) (lf 4362346525) (lf 4362346525)) (node (lf 1026930679425286276) (lf 9150593980134220103758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 11408850952) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3260743) (lf 120959567364166) (lf 11476770955)) (node (lf 128105521160359) (lf 9298113862040845713436) (lf 128105521160359) (lf 128105521160359)) (node (lf 663627) (lf 909832137485139980) (lf 663627) (lf 663627)) (node (lf 1117020816129196200) (lf 7453313345080875483148) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10182981046451145187346) (lf 3424633) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1466419) (lf 7516717100) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 882810542271004722) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 8117450179329202356244) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698127515) (lf 1008919577168183374) (lf 14698127515) (lf 14698127515)) (node (lf 136901614182553) (lf 1135007169977516086) (lf 136901614182553) (lf 136901614182553)) (node (lf 9224371956382669815962) (lf 14966931530) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 103365233573926) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 7674728343549600366652) (lf 1409359877)) (node (lf 1368227) (lf 1116976278525181976) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 1008926170815397978) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 891820483057057800) (lf 7047258181) (lf 7047258181))) (node (node (lf 702640716170477700) (lf 3195219) (lf 14093811794) (lf 702640716170477700)) (node (lf 102266058326154) (lf 92366493302824) (lf 102266058326154) (lf 102266058326154)) (node (lf 1695823) (lf 828743701672427540) (lf 1695823) (lf 1695823)) (node (lf 8389484589) (lf 8117477196528920117260) (lf 8389484589) (lf 8389484589))) (node (node (lf 14295408773) (lf 89619861864464) (lf 14295408773) (lf 14295408773)) (node (lf 12685041813) (lf 1135023662652096556) (lf 12685041813) (lf 12685041813)) (node (lf 51132995625029) (lf 14966784056) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 127553281785876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 684626312492679184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 9298167921729048674362) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369941) (lf 14764728412) (lf 8389369941) (lf 8389369941)) (node (lf 2056415) (lf 6936804527508742930474) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 936852084371357756) (lf 1006706695)) (node (lf 56628003266567) (lf 954848888547016732) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120437257) (lf 105014366601224) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 990906273405468680) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 499757) (lf 109955994992684) (lf 499757) (lf 499757)) (node (lf 1712209) (lf 14966489108) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 747678909788897300) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642887) (lf 10939121708) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 1116992771199516718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960574963908) (lf 105015977869372) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905708339384) (lf 7231952429390097743908) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 8117288054694580748428) (lf 7822347307946563190800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 1117010363385823296) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 882782497342062600) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 114360618450986) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 79790579942186610048679940) (lf 3326269) (lf 7748569367438147846212) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 837755300114546716) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 778248) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 81373255860236) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5570207763) (lf 3178861) (lf 5570207763) (lf 5570207763)) (node (lf 4362461225) (lf 1116992771199516716) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192777) (lf 990882084351082532) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 8560090972305744085012) (lf 16846315731) (lf 16846315731))) (node (node (lf 828750302635278484) (lf 10939269166) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279136281) (lf 1117005965339246638) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 1044942872669577284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 108862657576996) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 1116971880479064080) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 9298167929425630068808) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 945837291111350280) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457287) (lf 8117504239017405317170) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 114361557975096) (lf 1335429)) (node (lf 6510092321) (lf 1134990677302935576) (lf 6510092321) (lf 6510092321)) (node (lf 47834058006599) (lf 8265105231896812109908) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 11945787400) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3424585) (lf 8117504252211544850506) (lf 11476885643)) (node (lf 127554691580068) (lf 8265123215508996046876) (lf 127554691580068) (lf 127554691580068)) (node (lf 5033730061) (lf 9396019212) (lf 5033730061) (lf 5033730061)) (node (lf 876619) (lf 7305757406889440149516) (lf 876619) (lf 876619))) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289920815357025861650) (lf 1008916274136809516) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 133605092925651) (lf 12819251250) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798679) (lf 7674755343157132083220) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 116561319690324) (lf 14698111115) (lf 14698111115)) (node (lf 32439015923739) (lf 9298276005921082507318) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 14966980688) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 882796794214907942) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 8560172059089269456956) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 7896161310237346398232) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7896134315035445444742) (lf 1117015860944175200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 827429) (lf 13153894408) (lf 827429) (lf 827429))) (node (node (lf 85771571798148) (lf 3424597) (lf 15570206824) (lf 85771571798148)) (node (lf 3020251173) (lf 9297978760649094119464) (lf 3020251173) (lf 3020251173)) (node (lf 114912858300615) (lf 891817739512496148) (lf 114912858300615) (lf 114912858300615)) (node (lf 1024045) (lf 9396191244) (lf 1024045) (lf 1024045))) (node (node (lf 1677910023) (lf 89619862257680) (lf 1677910023) (lf 1677910023)) (node (lf 12416491669) (lf 1135024762163740716) (lf 12416491669) (lf 12416491669)) (node (lf 46734814781461) (lf 882810542942093372) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122617) (lf 91270471270436) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 86322065875085) (lf 79167924568080) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 1135017065582231616) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 15570108511) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023615) (lf 103365502009386) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79187223900077411688054791) (lf 3408183) (lf 127555966140476) (lf 79187223900077411688054791)) (node (lf 88859811120682653817520134) (lf 1116978477548273692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532530700077023240) (lf 105015708942344) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577798375) (lf 14764703752) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957257) (lf 3514795) (lf 5435957257) (lf 5435957257)) (node (lf 4094009357) (lf 119852807602220) (lf 4094009357) (lf 4094009357)) (node (lf 5436465169) (lf 860280998322323492) (lf 5436465169) (lf 5436465169)) (node (lf 925801) (lf 7453250299084138692628) (lf 925801) (lf 925801))) (node (node (lf 13745439023113) (lf 13086752812) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 109955995140142) (lf 135801968418983) (lf 135801968418983)) (node (lf 120960574849172) (lf 891820484734795844) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389615731) (lf 828752499174735908) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615890572) (lf 9150512881256066826256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551150198940) (lf 136347495825472) (lf 138551150198940) (lf 138551150198940)) (node (lf 794719) (lf 945832893064773640) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 11409457194) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79791760605869320014209030) (lf 3440961) (lf 115461874925636) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 927827290380304412) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181393995) (lf 12818743304) (lf 7181393995) (lf 7181393995)) (node (lf 108807751488355205487820840) (lf 7231862344203410636812) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (node (lf 7583686673) (lf 927843783054671916) (lf 7583686673) (lf 7583686673)) (node (lf 123709085573265) (lf 14966636582) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867123) (lf 8117396136133673811988) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101165808427158) (lf 13087146030) (lf 101165808427158) (lf 101165808427158)) (node (lf 66524279021593) (lf 117655261069358) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357961290) (lf 945864779774967878) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615733) (lf 114360215797796) (lf 8389615733) (lf 8389615733))) (node (node (lf 1269903) (lf 8264843990133075312664) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 8043735292514105196622) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 765702099425329160) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 120958225186866) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 115461069619256) (lf 1597575)) (node (lf 10805780625) (lf 1116976278525034520) (lf 10805780625) (lf 10805780625)) (node (lf 98530627489893313900199942) (lf 9298167936022699835476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 882808885621522440) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3408207) (lf 13556940874) (lf 1155085)) (node (lf 1400875) (lf 92362064101416) (lf 1400875) (lf 1400875)) (node (lf 6241787973) (lf 105012756643852) (lf 6241787973) (lf 6241787973)) (node (lf 16040943787) (lf 7305793435686459179020) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 963883575726948396) (lf 12550824083) (lf 12550824083)) (node (lf 133605361377491) (lf 860290895269298232) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 7748569341049868779540) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 119859854573658) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 1008908577555349562) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 14966997074) (lf 6241869853) (lf 6241869853)) (node (lf 115457138689183988937637950) (lf 114360350015526) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 7748524327043827548220) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 981868289167409176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 115461539487826) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 909835981346619400) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239495) (lf 3473751) (lf 3154239495) (lf 3154239495)) (node (lf 33538124898341) (lf 92366493450280) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717255) (lf 909808494965243924) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 7231862348601457147924) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838921751) (lf 89620667170844) (lf 5838921751) (lf 5838921751)) (node (lf 103366442500244) (lf 1117015860944044076) (lf 103366442500244) (lf 103366442500244)) (node (lf 64327672045589) (lf 936852082962071612) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 7674611236765148987428) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521223348365) (lf 79169132544016) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 113257214492736) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 1826932) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 7453367404769078444074) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 1035927981128999074) (lf 6863008536317934354460) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035271) (lf 107764957872136) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015))) (node (node (lf 936836693155233932) (lf 3260771) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3154436111) (lf 138546786975788) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412305) (lf 909832139095752740) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 8117333085738890510356) (lf 1990771) (lf 1990771))) (node (node (lf 31338296188949) (lf 119857706909740) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925142) (lf 119852807749678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1004417079266902084) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 8560136017098110894116) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 8265105194513416765456) (lf 778273) (lf 778273)) (node (lf 516151) (lf 8265069196502723313736) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 738671705165299720) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 108863597101106) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5033271307) (lf 3178821) (lf 127556503011396) (lf 5033271307)) (node (lf 31338833158153) (lf 85769423683612) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416439435) (lf 860277698176778252) (lf 120410416439435) (lf 120410416439435)) (node (lf 128108608430249) (lf 90169349013516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161207443) (lf 3195253) (lf 14161207443) (lf 14161207443)) (node (lf 7583834157) (lf 1116994970222805036) (lf 7583834157) (lf 7583834157)) (node (lf 114912791167120) (lf 846770194809847850) (lf 114912791167120) (lf 114912791167120)) (node (lf 68727597867093) (lf 103364025614356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959660571) (lf 102265521045562) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 837769590544482358) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 990900782491205702) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 1044925281288912932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564823) (lf 756688304577249304) (lf 1564823) (lf 1564823)) (node (lf 5704851525) (lf 8265105228598277226574) (lf 5704851525) (lf 5704851525)) (node (lf 9445746397716005126304) (lf 90167738400776) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277077) (lf 8560136028093227171896) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p28999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44541549157906e20827b2c6db1ec9455642487faa2a744bc3e987bc8e8f0fdc2f285e308791d163a287470f79454604482a89093245c42440e78d6a1acc5a040e181ce07bc07041798c6e18cc7b6417582ea07b40bc514f820a14aa1a6c3df0699453637b8880a29719048a4c041016d451e0488484a28b063c0c58484a287178c86880290312081a420c923108145060f8820301bd44fe2eb85ef035a44e64679135923e203a898c14702ed44be3b187610c4d091634e86d0816f08b412240b38166004c05b4261845e0982893c091090d433611790cca2371a84243848300461da43134e479c6612547235119830215ea88bc0910911443e3b4851b0b15442643c88d591ae23527ecc03f21d600a2552c75f030e0e72551c5df0b8a17f20ebc047081d07560ea81eb03ad23ce2a080ed0225239e318823c905b194c02a84228fe7087c0bb47ed84761fae03987e390461bde48c87f2892718a424990230c8218fc7aa9007044a00f437b823f0926408c32082cb1ea91f76169823e8def124c811863f200e20a43f58887092a404488d8e1d0926408c31f900707da19047aa803d204a184c3079117088a113c8069017096e121a249ce1d22323d5414088e70fda404481286290d2e1bdc11d8493104a3ff43f1877d11e61f8237bd1191eaa185430782c322120acc7d844939c3a124c7c380510c9a19a488c82991eaa0a04112874f11ce1fb480890250c521854308823b10421f7441688db04ae44c41a386e7225e3f6419283d115521bdc55547e18dae1ae2337c19d0ba112c627c86008927387488c8f550502239c3148493059608ec41287e311e620843ee88db0fda404434b82250cd21d3c812829d0dae2aa435c86ff0dee2a9489884030cde2a8a249ce1d22323d54140822511ce18a411e87e11c3a401c22888e70fda40441f890250c5220a43f588870802125c249852d0a8214d42588e9320423bd480f8061007e071c8938561026205dc10f80b68fc33874803845111ce1fb480883f1204a18a43098611096201843f088290fd6221c200852d0a8214d477a901f224e149a3f0ce1d22323d54140822511ce18a411e44b19c3a401c22891191eaa0a0411288e70c524034029888b0fba12c406780730fe61f84411823c91170894410823c8963387480680530cd211a4803845111ce1fb480883f11116437425784b1221d1d4e17b86788e9f1d4c3d1874ea247072c05a51199c3a190c80388e70fda442e24a901091cf00cc0189123200d1fb688586130c1e1fb41f783f3201a407c24484870afa12dc81084a5202d1fb68858e1d0c52184c3079135200e190c7aa8281090e44e47498043227a208441587dd0fda22d444588e72232405a89ec2250479239e36a8e1d08a6184c307910b091215c481286290c2a208c3f088e70cf21814325864d201a3e1c030802901d21294810857d203e144c29c8ef52277071c05a513985020b5411d88210fba222c88c9137894e405a88cd119096e112c8065135a04a442c70e8451222e21fc3ee888b0c26183c24391192267128480b51178c52184c30784010a7614d488b8488a2230a0411d510ba216446c803510b9c3a0244749802d01363ec416382290042006c81286290c2618343218f5505021a6411d88210fba236c2539017095a4084888901f07e61b94305864b201a116c88551118c2618442a39110a2630fc434b860aa25f1b94373901f020a3f62896c77b0a7e1c2288ac225006e4452893c0e910521fac44388210fba22b41f690250c5203e407d8fd9203e1b9c29a851108021564893512b833a044a894c225057e08fa893c6130c1a10fc221843b2019220e4419125921223ca891c6431ea9448616c8fb0a23f1df4384511d84fa08ea88dc495095640440488e92a23312bc25b900d0c96014c2105117a04215f480f47e78fce240c384511585aa08fa889c72d02a20d7a888c57d0a51443e27f9016a21b034470e510b896e10e2884c2c305aa3ec40478e92a20f0094009840e8c4b18943088412a20b14e40778112a20718ec11f51018e5a05442b550ff842207a42f688171246233287ec11321f7209c3ffc8f90ffd43e6021840ea1ef04ec38990f582d21d04879c80911ae244a878c3df02721c541a7874110aa248c48550ef85960b446e446018bbe1802873c3f921cd43b632d828f06a6017413150e78d4a026c2434ef99e060ccc77c4005800a000c87350eb81ee03d410350e19092245c47e4793a1c220b23c8c7910f421e4a874c05f0051439e3738314a1cb179426448919196224244dc9171135438e3ee888a911b0014001888ca1c3245c4724837922e20da7dfc6990d2e3efa86fc7e7116143763258420a1b719ec86cc7e111cd3d6631f8f58911b0e543738316909f1f9c427484b8fc22232417c82f1232212a86bc919105d3d661fa8461081d20e6417891910713afe75f8f4f066a3d62753cea71cee18fc74050d5922e20b2869c84d1077242441d4ea78c82190c75350d18296053c01450cf829a052401441418286050401450cd80c2098a865c22f055d43261688e7ea18f12742559002a18b07bc0fb81d2a187110c2288e428477089411d49cda182430c5f684eb1399430e27184e709a22752860c4e509d213545ef50bf80b2017410350bd8086104a85dc4ab09523aca85cc21707d1) (ReplayFast.packedGroup 6 0x8da153c229054d0aae11482aa855308a4154447b87e211ea2f7c5d70bdd108e1f78422869f0f7c1a74257844e095a12ac22704a9094e113825287370f741cd42e587c20b9211cc225047108fe112823e862f08ac18b431384560c4a43ec3db21710fa61ed83e88a230fcc288441f87de107a210c3ef084110961f784248a1f0fcc287457b8bb215ea259c5dd096515de2ec8576902f21f440b487b90fa21ea42ec87d10b9202e43e880a83d3235c0f4481391ae204a452c8d7114921c646b88c69013235c404486f90e221ba423c871108d20ae438882a8ff321c43fc485390e2214a007c8cb001d22ce46588b280af23ec02b48a391f6228a44cc8fb113122de48888b6917b244445e48979222225a47cc91f1239230e48f88c290c7247c43148dd924623723f4c9230fd1230649188c09173248c45c489d92462272430c92310c12156491885491ef23e4481486d91f221b242fc8f910bd22ae48488aa90d7242443548439212210a365c9190d9522a648c88a8903f245c40f47db922e1f6a456c91711591e7e494879e91c724943cf48e192561e7a46fc9270f3d2376490879e8d9723dc365460b91be182a46dc8dd0c15207e46d860a903b238c305481b91c2182a0f4c81d03d1205e40f81e88fdf206c0f447e9902e07a202bc7ef00ad003e3f4800e8fcb1f9400747df8fbe003a3edc7db001d1f7611286330fb946d6023854d08250e861ee83a0873b0f741ce439f87ba0e7a2bcc5d90af1156e2ed855a8abb176c2ae44b58bba12d2289c3f30a2546ce2eb85ec8bd3175c2f445eb8bae17aa8c6c217231937ce1f18df2956b177c55a51818f5a460285ec3f52179280e1fa8a0295ff08c457f517787c645da8c1c3fb2305458634d9160a28b0fe48a2514787f2451a8a7c6f3229d445e1fc9116a22b18dc88a4aa3843a2a8a552c3dd1549449e1fc9126905b0fbc4164625808618920ebc3f503ad43e61fa90f8a21f178488744cd8bca1332157c231055d0ace11882b2856308c415851b187f242f2208c3f50821103e1fa840e8b0f17842c3440d87ea1032209c3f50825102e1fa840a890b0fe4242448387f2120a263c5e5098d13162f284c489971794265435d87ca0d721b0c3e506c1148e1fd852287630f8c1d843ab87c60eaa1d4c3e30751098e117826284bf08bc12f4265845e0992865c093219514ae1fd852a8a4b0fec292425d845e097221dc3f7087515be2f1856e8adb178c2b6456b8bc615aa1adc3e506b50d7e1f2835e864b08cc19242b584620ad221ec3f7087910e61fb8438886b0fdc21a443787ee10da243c3f9090d12261fc84888a530fec29445678bc6159a2b4c5e30ad117f62ef85fc8b1f17842c7458b8bc2162a2c4c5e10b1116362f0858c8bf7177c2fd45f98bbe17e22ffc5df0bfd46561fb9194a2ff0fec8bf51018bc64402889c3e5222546be0218f58a1db08bc876515581da0c548aa8112a35b039402c8260901f175c2f688cf123e203c1ee817f21fe06c405c809f01b946ae0b391a991a2201e4888806903320640f451a7807610028d2c1132347457c2004859922221628d0c059040d467e10f80e4a33b1c1c8cdc4012333221c4824ecf81da149a765cecb1d9d465e4008904a32b0184332843ca32708cc3b38761064910061f68400a323006430980b6a31f186c00f8260a31b175c3e885eca317170c2fe4f938fa2169c08689fd22724612766cecd0a7214d47864ecd9e4e150483b436b87f60daa765cecb1d9a15047c94ecb8a7214d47655189828e3c0a8c3c60d016d461610783b702fe06ba83cc53920f145760cb80c5040d42c60bf85db2162142446088c31246247c40688bb035e076c2ad48158f92169c4fe821111b206bc43e8814a163061c3af85090af1414e10f816e9be71d9c1d545f18bae17c2558c8d1121f244448749fd8bae08442d385ec86db0db455889ff06d227f2558c37506de2ac21b6c37706da0dcc51041aba0a637cc0d481ab1b8d37ce6f981a51bb5420e32d8688a0a7379c6e681a71c553ac624a84ab1d6140e6321915c9f4b3ccc841853721613e5e3d187ab0f11149e1f6803b0222457c200436b8de6149a1b2c36b06c92b061fd83f50aa529c65608a8114e20ed452b4f038bc61ca4216856c9d9f3b3c7d285371f2d2e8e78190530a6e40e2293c1050a4d2bfe1fc86a50c4d2b065d18b11076e2bfa1d6c3e307592ad611085fc907f21c441f436b86d60dc41b38ab486d72b041b58b8c940701242094365944a280c1b28a2ea2f745ec10c81f503a1460e07d8528a3031e943c7517f8bc2178c291517d8cc6197c3de431584560c528bdc21902dd2e8e1dd83c1174545e61fd80fb0a4d45de3b383aca2eb0fec29351738c96014c33d807522e323ac3fbc8cb0fed45be117865b04bd0ebe1f183aea2db0f8c3b383aea2d706340e951698c5e19ea8b3c22900fa0aaa757ceaf20fe112c8314eaf88a211148484ea59d2605847374ea19d423abc24a8ea4a2cb11443178400a2c708b4145835f04c93abe24c8ea19d5e12a475051618452022415548879196221a458c1eb03ea05da400c8cb100108f631d8225116222b447c8917104e23f411e83770e0d457e444880390e2200a8aec049016d1dce30b86190ee5433633290cc8993177c27b80c90991456e3e283e8a2b318dc34c822900fa)) (q (ReplayFast.packedGroup 6 0x438c3ed842301de03b42ac91751a29029e3f8882100e6029c948448da5be0f8c3dd820307ca133c265848d1406104c20580110026005401580470086097413282670c2e186433f82b5090e0c946408491197a35cc6828c6519be344c1f78229058201f402980ed22824a42640cc9d18f632346418c8f188e31fc64083ef045603b4029808911ae45060078828891b133c10187bb25be132c3d481f1091a010c20291410c022732246c4cf25be0f8c1f2840f259e4b5424692d922de0a3432d828f04ca006c00e84870c3e0c941a0448d881e4b6c6d6848d1b154b7e1f292dd8cca018413252dba5aa133c967843f03fe0f943db85470ad6465496c916f051a196c1478265009a36ec6368ccb1a5a339c0b09286a5b3133c23552d79a5a36ec39c8db4a5ab46d42528daca5a7120c24292d18c2e006c13252cf8f76080c1f284cb085210ac13252cd803602ba965c4b721cd4b262be9116a58f06743ba83d6a58b216c4048166a5870f94960cb4906de286a95fc3d514914af61f183e5257704143798324a573449435c52b797ae0dbc5c552b587c64a9a959c3e314e24ac40918a14a5630f94957cb1106ce2bba4dac0dd059a03444da52ad86d20d9c08891970e0d4aae1c787f2a5530e5434c9166a54f023c15752a58896192c951c05308454a860ff81f102ed43ee01c811121f644f294fc4430c9645a294ec65908754a6e37480f30a214a663d487b70e994a5e47b8826a52b1b9c383529387ba1d7446e51fb90aa21ca378d1fb04751bb637886eca52300e411b420d814a08340d8528f8442051c2fe87a30ad94a360fa858ea41f030c907528b89563c32944c71302761572943c03104fe18ec942c0750fc644f2874c20701fe43a2941c7d30e994a063eb874ca4ff03140638028a2c717143eb916282fb028c0be81b0a4fb05fc93dc75d073916563e185950bdd49e62c9847109a6425a93bc71b027e0d3a93ac3c70542480a939c13b0e26156a938c82b103949be187834290bb17c4934885d11b149b6867802906360d7a7ecc08f04623f6285dc08f0169039e85d80e7167949ae10881810b2e46fe8df91b28d230844348526986de04e438a834ea177039c35b8c389d433a8424e90bb20d5432616590c8a4cf05442b752658e261cf2931c13902762ba2930c6d720ad03fe08180ff040d497e35a86b3168d2a662d485ab0b262a6292eca170d66284a92dc5150acd496626684faa4af047c0145255a17641f2929d1e3028a0cbc0b952518b5216ac2d18a8ea4731f248d4c215235148ae0089215803602d261bc18d079e07324f7c21d0b8a17ea4f6c18d075d13c615986cd2455138691c8c3689bf138461b89ef09be304a270c9ed09e2138460749ed93da13744eb43d387a64852927c75f23b148e62698c128d2305fc3af8597073e48e40d8468f8d1e1834348524d8a2a15aa88dc5d70276446c2f8524b80a2095a924c6a30569491e0f0839ea48b05a4404885aa3bb47740da5243a47206ba469c8a311a544b62d28215225949060a8856ca25b46cc8968782a47f0fec1fc8588a3ff06340e848a1a3fe2282453c817114d48f63d087a50b1a48ee0fb90e4a473204c433523787ba21843f4839d02660c3c1af523583ee1632919d0d911b548c6334829aa45f416477f8541206548b60fb80e4a4571a94872522983320eb2913c2230faa1802912c8bd11a1488e0d89221902621e290fd1fb0801473e3ea91cea43b22e446685f0a437190434651c18faa47028a1c0ad228548660c4818b0051485e123829a913f230c44f5215831a45b2909c7250f794846238920f8d9212ca376c6ed0f79483643c88d50be1482e3b783aea41308640bb52078eca16e43c7520582fe0edc0d8520382fe1d741cf487591f221d244cc89911a548060908117005147fe45e855ca35317c48d4816891e3436447851fd808610328fdc82b111147e610f91e503fa05ba8fbc5b90bf947d63af84710af545961f4916502d147ce8678360a3e3030c25a51ef8ee2163a8f6c58f0b1a14542e951eb882e47a638d91e7827e15728f2c21f01b9478e0a2835ea3c300fc05751df818e03928eec811100e059a40cd1351031476e0c3875f073d47660c3857aa3af10a431351d58cb609828e9d1350369474609d8168a39f08742e385fea39b087430051cb831e1632837c53920dd4726332843aa38f07dc06f51c5830216843ad857a919304340d7480b901623228e1c2110bdd47062e39162a37f44e40d851bda21217ba8ddc14502e546e60bf81b0a36f024405a519d8eca1632360c6c1082e12d2258c2210961462e11185fca2e7088c3005165901221e28b1c21d0bf945760c0875b0a1215e28adc63f0815456686f8884a2a322f42ad513f83fa05da896c8f9119d206e443881a907f20fc40e512991ba233288dc7e911994466007881a91c307a447051038c72467287fc4270ad943c63e185ad2365437604f80e0901f084440750b98c72222a858c59b216124ae8b182609253175c87f4927889645ca492c211227d17b63e485ec924718cc89649218c76447a48fc36f21e124762ef918a923317848ae4917806645921b2c36d06c90f6e1ed915a92230b548ac49098d364542481c5d9223123ee1f790dc91e700e488148e78c7644a246bc22511cd232e1fc911a918f00ec4794237844a) (ReplayFast.packedGroup 6 0x1edc0298c6500e61d2c0aa83e521724ac4879c36f06ea2b8a85cc2fd05d64b0c5b2481b8482097212fcd23190a014c40d425d87ca0974008825e9d9f315c3d483e50f6e1d2c63b8c631d9e0044120825c9d9f3b3c6c18c5125d64b7c978825f04ce45a4475888708021504625833918b20ae49594ecf9b06314497592df25e200ac01d8c4b04be099c8b488e510920cc419c8c53111a316212fc3e5230e097a4dcc7f911da26e4019803b25d6312c19b8c5718c60a148b449b99b064b7c85c8ecf04ce0a2c3fc888908020f8c3d487b70e9626e487992911b0a1ce429d85411afe32dc19c81c714e234e2948c7f911da4a1632592cea1e723b487949b991da0fb41f1820303e203749428d3518ae348c67d8c850c964a7c11482bb01a21be44dc89b7054a2072942c4ab250942e61f290b8a50b323464f8739253d43ce691864b25dd42e6306824304bd3b3e1f2825d002202da6c1c3e307ca35b615892d1055d33c66788d6d0c723712678c62f0c5a35c2246c0a7091a33c4318862f19b533c66b6863d19e122fe42c87ee891b33d4053848c9147228c45f4d1b9a020afc69b4d0587c60f9407c832499b304ec9328cd7a1e6059a5adc30705ee2d6a291c57d0a4531d62a08ece98cb014c03a4c6398ee1ce462b427f8072058413f928490370344039448da5be12346aa8d6d19b6192c62f844b050200c496b913c891b31942468d051b6a339c37383e307ca3364133828104ba097c631801b0c2e1a6415a8c50891b319496f881b1b0633c468d803d257a12346d382670a6a44f441488870802111463a481b87da4b7c40d8cdd1a22089401e92bd091a35d413386e50a6a44f44108829104e221c47b89170e124bac64ec6ad103d206e2218c9d091a099c95e84430c960fb41f183e519b2338c37285352172099430b8619064a008407c82b51942335c01d82290d32206c20050b987da0f8c1f2801b003a0c94627861f122e0ad443f8cd704524a42246c3e307ca097412f801d0919336601e82250886192c1f6913d217220a4411888721b2100494f86790df21aa440f4c65a5be0f8c1f28c651b8a4be464e8cd9003a0c9430c825f1ae2361463b8cf304ce00cc9714cd9993a33646b852d580a6058403a4cd987c60f941328619064a03e412e8267257a4b7c66c8cdd1aea32dc01e88d70a6e487a66cc3e307ca099430c832501f2191c12e8267257a33646718ca10a6e00ec20092d51101336601e88d725c24bca64ed2df07ca343c6888cd9007a327412e826711ae099c32592d6993b327430b803d07c6006c15a8c5319f20a0497082c30475327601e83e307ca097c13282670036314c970823b0586327297ccd7125be4bc297bc829100204440b08c7498cb31946da52e9811e0ad2972c6170c8e449c257842098cb4b949748d65092a319496d92f70d32314297bc49518ca318c37483e525e6099c12e825f0036185c63384890afa4bd62548c72a5e700f497592df059608ec41190d90dae19e4978c4431af14bbe6918443259d318e24a803d07da4bac11588db103a212c4158c6304ce235a631d2df07ca097412f804d0036185c6318c65090e110c976c4af11f54bae96f864b18c54ba662792e5a5ca0a0467952e59a0a4b9467352e78c2e0992972c03125c7235c970c64b08964b5a96dc3e325b31a9404d82b4a5af208c96ad0d9259f1b5c33c4c8f991e1442948c64b07de344a053ccf525be029c31486430c7e0f94306825f04ce09941f1860f00360ad4308801d064a4a446da8d7907c60ad46848ce7006236ec114864b07de4b3c46b8d1310414b3e3738d16a52331dc6318c75189e3144629869907de192c11282c30dce207c41082389a271a6440f4cd38022104a623c0150825222e3ed888a8e07185c24344ff8502235a246c6190649029e67a87a907ca1edc24680a709fe103c6c9846119a61c0c623875106ca34b2381ccf51a2631b424680a709fe103c6c984610e06332c017805304ce10fc6da8dbb0c964a4431688ed0cf619e496b828b19ce235c41487f700e60c0417b830715994a4601782670ff220ac03a81611a5a0a2c46b8ce69a2b437c4474d1399ea341696f8d788e07123405384ff081e10fc29692df236a152c6368d7903e21ea42fe81f90f62162c3db874904ce36d46dd8dad1b36192c31686e50e064b5c145833519ce351401888d70efe1f9c41347038c5a19ec47488f70e0616a42ce8c3099bf00c446b4cd383fe07c409381708fc71f8c11d4c478f520f943db8c46998f1ffc0884c9d855e33e2623c749072113fe96f83e307ca004400980150056011c0248043080a097413282670c2e1864323865b064a311c6bc83e3056a32746698cc31896328465486310896014c160823b104220a487187f7084201cc25780cf09fd327663683ef07c60f9419280530a5a345c673822501da320446b913d0c763712640c82110521f6c40080a30225311e1f182b5193a32346238c7f1902112c029848711ae12bc41090e311f5029e96f83e307ca280c209840b0022004c00a802b008e010c12e826504ce185c30c86470cfe0ad464a87b703fe15b48ba83e307ca0c946bc83ef014e334c6258ca1195232ac663863100a60894160807d01e6450411d40a79a120fbc03e80a718d9323e4598828814f10fc673805307c60f941928225014e))) (q (q (ReplayFast.packedGroup 6 0xc9c6a0839104ce44f463388211052014486a880104ae0954088811302720d3416f815d034222fa1c8c03d014e0f941c8815502221ffc4138c6704da44f255cc363007a4af405383e518a60e440aa832704d20f8c89e8c571052209c6a0880111ee045438483bf078a2ae2629c363007a4af4133913d18ae209c47b8921064e350255dc26f1996314c6b280a7007a033c135913d10521fdc55d8c6c98bf008405a455586de0dd42aa83bf16fd155695e830f07c60f941b7837516fe2e140bf85550b2206c44068861073a49f4371870898a73594137816910e2314a62bd13d104222b4077857b0dca176c2884c5399964af401e8dbb1882366c2bdc57b227921c613480a68af71b9429c80ef07e6029c11383d9104220a441388ad100223dc2888513220a044438387090e2604ec3ad85a10302082c3e0874121ee244c028887103d21f6c041857a957701440b0806e86db14e4372911e84df05a4682861f06560cbc1378c891a4234dc1b68d01057e0db46808abb1a6d2af634c86b89577029c481c2d907ce2b32137c0a7007a09bc483882b101709a489e426f84de32521bec36906ea28621b6c3e325d109be01f803d065e0cac68286110dbe186407c92bd101644f41b6882710be09bc481852d157614d429d8d4106fa368255dc9030a5a00f4405913d104e217c01f8dab1a9e14bc6e0837d838e04c40aa83e706f9240e01e880b227a20a444387a90f6e10043838dc50e9a2af2137c32b1a0a1b7c69a826f0e0d202e053826b04da315a1b6c731007a0f94197832b1a0a184436f8619046a4af40538247227a20a43fb888706da2af4200826f1016014403a815505260d921b6c0a7048e0f8c1f28da71b8a34cc6a682990a6a1c241b68903024e0ee455d4abd814e091c11a843f0d19240e1f2836d024e2af2346c2930d19202e633853518ed09be19592bd1a6a14d46944169a57a029c137864d18a600f40b48d050dbe0cac46b88211052209c41190d50fee23dc86c880b00a211443a9c0730ea60952405cc6718ee318c29a870688ef1ce438341699996314c01e83ed014e193413792bd044e235c4108829104e200444388f718be150448b8d9b115a03bc37291050222207c28885130e0e1c24105813b08ee1d6c2cf89030e72202c0b44c5f807a029c13788d7257a366c414888707da14dc48b8c7698a73224053826f18a6235c11c803919664ad41978d1a98a7029c137864d1046436441388f718a61b5c33b4c539ae24af46b087390dca3484193832b1a6e32cc29c8920989f0b5411d488d80e620fe8b8867885fb0bac17e8b629037192c33c448d85ee0c1c50d425d86ce2b22053ccf507ca029c12e916f051a206c2468d65107e00f40198c4e907f0f948b7828d19e618f41f2916f04ce44f441488870fee0f9432d8265009a45bc13392df111a31b441f8074911b31b40aa83e50cb6099400e804d002245bc133828f051a4b7c6c2844500e61004068852d193e04c40e381c51b820cf42978c4a891b206c246888d1ac926e60778c4a911b0f948b7828f0cb6099400d804d0022099c14692df1372332c01e863d227a20a440087f7111a31cc088811501da03bc0ce8c4b18be314a446c53718962234639c16118d9312e95e8daa911b00f431e913d10521fdc29e8c4b18da223462f81cb0675317e446806f019e02ba625cd7f18e6111463249b987ca45bc1468ce6903712341f2865b04ca006c026801122de099c14692df103626e431c8c4b19ba313c6508445006605842a08c65229a1002625cc4b18da05846654c4b8c7200f489e88290fee200462f80cf00de312c2a0811101da03bc62992bd18cd317e31c803d227a20a43fb880118be31b263fc19d015d317e03a888d088a02bc65b819d0a8204524dcccdb18be32cc31d803102c244f441487f700de033c06880b11911206e2468d6507ca196c132801d00360134008916f04ce0a3c14692df0c72206c4dc852d0a7614d46768c731afe368401e8445257a44f4943882902aa1fdc0988073067a03440e28c9a937318e497a8033137210046468889019e20ac058913d01a231fa4dcc445095235fa40dc63907ca196c132801d00360134008916f04ce0a3c14692df103626e40e380af019e31b441f8c8d806632324dcc639137233746278c7f006611140688c8d8802453403949b98c7200f489e8829110e1004636883f888a35e240dc6390a5a14d441f881b0392323401e913d10521fdc67189b918cd338e19e92bd192635d4068844500e522364468074991b338c4dcd2bd0679206e0ff81f110352236037844501a2323241fc52d03fe07c40e3881b82ee04c2246c3e522de0a3c696425d814e33d412e848c8cf71a6c41f916084bf028c3ed425d9b6a33c496f8d8304ba099c145825f1aaa317c33d88e511d621243fb844b1a02348485c802f196635c419883391a1e223469b467ba5be355462f844b0c960a2c690826719e219ec39c8d7084bf0974145826725be4bc44dc8ecf0066206c6818d2304be014c03980cf0162024424a8d249a074b7c97889b904ba0a2c767881b00660fb41338d8307c60f9485c8d03045234e403a8079009a033c0688265191a186432380b1004202446c283251ae61ce4688869b22d21b9c9194d398f521edc0b08cb70e96361439c833925620ae469c50b98f52) (ReplayFast.packedGroup 6 0xe4c192466f8c2200541d19101064915ce24484870ae212bc28781a30ab210ec73442c785021b940798c8f19bd069e30786290c1a3b14253828105aa08ec41090e3034e3c9424e8f1d090e12dc25781a31e29069e0d3849d1e31069e372828105aa08ec41088ad21c612242438571095e144c28780070ab210ec47d8f12833f183c3148ddf1bea371c37291151042209c45688f70e0e248439c8de71bca0c9c6f18a5f0ae2122424e8dec801f183c314860d0056004c0088b4b001e37f437280ef07e60894032819f0a22144c2ac8571087612246e88dd30c961a5c2b9860b1bb623dc3ff8709220a1dd4337419f844a22d486f88ad105623f446b88f30e121c1c33886af0c15019637280ef222a20844148827115a200447b8513220a1c244918571033a1dd42e88e56801f1b94077860f0c522e044dc800f050244f44108829104e22b440088f70a2644143848571033a069c3ba84890ba2127484d400f8dca03bc30786290c1a0fcc0cf822b00ca200445991051886014c051800e833f129c3078f49033e22bc425849d1e8e121c25b84af1e8a068e325844b00a610820cfc5130ae2122424e8f4680cb01943fd88ad187d019648286e50e0e1ccc39c87090eee312c07783f3220a04440d1819f02ae30f486f8f4b10a208ac18a831700ca19c4356860a80cb0e4c3e080650c9a182c34c82b51e810196422834f10ae21544318873073e0fa434c82c700fa182c3f2866b00ca0c32625c36d034a24144009104988b1a641639166988714442ac843b1edd26e6306862913721b940778c4511fa241445688010a2244140888559034a310c0b0843b08963d441938f5a988b18a44dc86e50c1e1c1c39c8c3f116a200c88281a51eba0c9c2494c4381522c5261fc6e501de30f62898571091212747b849b981de0fcc1128281227a20a44dc8801015244125c0c6e501de39fc140913d104220a441388ad100223dc28991050e1215c40ce87750b4217447594b4b9d6e396c2538f7d05aa12748538b150896427c55dc3d9212523ee22588fa937320a440081111902019c58a488b9e5e42dc077862900561b947bd8eb5044a0b5441888f30a2620a44138571100223dc8828709124606743ba85d1216520c611288b5115a20ac47e88f30d6e1c2240cc7ab0f461e2a408c09901360eba405c72d24cd0f66307860d096e10e41cbc01b090d0c4601b80311b9d0a8e12a830b108620c2125c57d230505f60b4817d068509261df870882fb339c124852d02d205f46418c7b193e1b9c07680a704d20c420becce71aca09240b492b50c7a00f41f6852d014e089c0ff87b702fa32ac6548cd505861a64373823f104220a440f88870c8e194c2008cb70942125421f8cc3197a024425b8485249a10d20bed2b5076618f401e83ed0a5a029c11383d91a2e03b41258d0d188a0b0c11f8821105220040898111041612a463b805102ae1f6c0408085103205f2125c3b30c7a00f4053824b059608fa125c6e701da0fb411388211052209c424880111ee231c38486ad103e193412582a2849309246b2434b8c761b9c89e831510922082188c0390c760c4489e42499372339c0b48c950492332c2a08dba84934ad41248ca9256a33e4076863d007a029c68686e710160c461f18829104e200447b8113258e1c22151c6e7062a0c5c384870706920d2c90187790e82243c43242498492345a125c6e701da208441488271092200447b8315062e231c08887090e0e0d241a58397041616d43e081b10e82243c4084249856e2aec05383e315f22b4c18882a30c7a00f41f682270492092c4454abb87c60f945c08b4b05422b9a52fc0f314bd2ae631e803d047d0ae632c82b894bf1ba428949b982d20d0a481c00d062d23d616c82a690e34ad4684485390f6245240ec8f711e91b7e18b8853103915ee424886885c3029c1ec82df05c223822aac3c516010ae625b843484df15f424241a187c60f945bf8b83078a297a0b4c16919ce0cc413792bd014e089c1968329057206846908cad1a52321468f83ed0076150437280ef256a0db467d88fd120a1a64456881f110e144432386530802156469184a1092a10fc21a8d27096e34920d0c2b9065a0cc413792bd0aaa322469b92b5034234022aac55518f632c495a81a1195115563d487b10f16155464a92b50af633f43be83e7059e2c4a2bdc0ef0dca150401d80a7057a0b642bd92ad159915ee1f28ac88aab324c6a092b50342341a15cc329065a327c6a78d35256a34340d0c1a1014d09be31986351ae1068615c890282d305a431e8d6482d305a41378d651576068464f8d6504de05a455d81a118f64af4649853701de30f401e83e307ca1b94438913d0af620a4413880111ee044408987070e12082c2aa41a1a57a029c66581a11b4e3714134853701de310c01e913d25ee15ea0d0c1a10e6236ec01e83e307ca1504438913d1052209c40088f70e0e1b7c19280e922560e4245fc871227906860d085370a82312a346c021002a02c20d0c03d257a0684438868d227a20a440080b3033a441408a8d2902c2319a370c01b01611a36438803d046a029c12383e307ca26e489e88291002221c0898401033a10fc1c883250c3218443464391802a008405741a19b760d8c01e92bd061e029c1f183d907ca2ae430286df0dca1b841928c3f01d2)) (q (ReplayFast.packedGroup 6 0x8400a80db038602ba660c18f0b1532f610e85fa9977186c3098686996732cc227844920c532ce72184411c6d32c602d820693d7138c27384e513d532b612c83609957086c0638206888732c42218cad089632aa221ccb1088638cc2238e3a996332cc6568cb1195532ce2218e2e996332b4229905e995732ac8394cad889e1144222908a9957114c2249064888732ac72884431c8132ae22684411c89329e195832703a132862f280c9040d327e10981669937165c8d94c93992612a424a9046992740d424c902c991f1b343134c898f4a1eb43c44219843247e405680ab028205ba642c181036308440d84c83841e4812442c5e30bc236c42a3888499031b9c18a4c7d8f92085490e927298e7451c6c745018bbe17942804c67807243f489e4c639172242a629c7c924d5312611288f322ae2422621c35f06c930e60d18891105130d601792d49697178c2f08c4289fb177c2f284fc8a4f00ec200887f109203b418a92690a4d2aee94b913c93731bdc3fe48a78072044242bd0d50fe11f8604782b28cef0304667441b8e0e215c33b40c1883603040e387af0f4e177c2f08c630b9d1e063c585ce8183030464c47478d2e207a24dc2290c56344a20dc7af0f4e106c55d841b09361d1c6e1878118e51d1e3bd877d0672352a24dc41b0f4e36e43da83370e961b5c24d85df0bc230d42c98c388937370c69886d70e7230ea20dc0c10bc2179463e8cd1228e126466040c1999e106c675849b018212ac6b444df8c9a192c62640c19b7e030404f8db90e8e1ed43d387490f5e15343c48db9040a177c0f985e5189208142ef81f30bca038c26f8d990ef61b5c61d4747866e1432151c2d90545172e3728706883736e463d882321b209f4318849b0bbe179420d88a70dae129c33c8cc508c710fc27d441b9b72118c63d8821059200dc11285e30bc217945a58485090601ec00d86170e8e1b5c5998b3b1646259c2568da508363602231cdb90b96153404f82050bbe07cc2f085e5090a120c00d86170e8e312404f82050bbe07cc2f280e308c627342558d5e8b9731ec4129125059218c42ef85e10bca172c24187750d261f8224dc49b199e314c63387af0f4e1e2c4dc4c678bbe17846334c538a9a314a63dc0370c620b2488e4a038c86280a63bc0f3062d31ce19c8d5098cf07242e6466d8cda207a12ac64d00a209dc12a4c6386721e2a62bc6312221212e2a4884a98a735a424b8d8e914f178c2f2864d0c96329c8ca8cba893736c424d8d8e8a1b36fc39c8d2e8967229c259441b8a1a106c3ed4c4d8bc6179467b91951af9312606e8500988f17842f2914691bf243c46f4c4580aa194c2104c438a4a45fc00e86190e8d30fe06e84fc987b08543e491b315632ac43a04b818f5e1e9c2ef85e10b9617340e5878a910b14948bf8611188d1f9e3f388849697178c2f085e5090a120c010861f0a552aee19c878e9373177c2f085ca91f70f543c540c18bc2179424284830026183c20940bd817a03043ed48e9921e1d0246bd1970e1122ce1af8361063a222e12d862689d7177c2f185e509d6277c26989d089d713ac2ef85e30bca135c5ff47e38fc601e2443c451089635a46be8437086a0044306840e90e70b6412a485791ee23a2425c5e30bc21e7e07d85248d8f0fec8a746718aba112c3a045738ee206641d740058c7223f44828849110e00142004295845e08b414a439d80c2472215ac5d70b4a1bfc2f68ab10e79093e1e8917681470a1c967406583d6471a02bc57300ae396c03280a30dca14b40099115104222b4289857109121274724413d87260ad2078c05504a9028e02380a280af011c02b80a381de37c202bc0651cb6015c37284050a5a0124023802b0022028c6ef8ded044a18ec03f80f110424452078c6170d260fcc456881f0fb614442ac841d0ce1028e72d80650092028c1128dfc814718cc34986e507e603c4051881e81e301244108dfd017f0b5447940a38056015c30b86e5080a14b4024801107e622b428885590876028c05f87da814701fc6fd80a30e6502fe20e849d1c7d015e2b980bf061e011c29686a50d261b941f982250c76015c88a80ef01e220844138c4d1892378441b881f11ee0b54490891122ce1c2438386c70eba1f0438888e310c60e7205fc0470ae6015c07980ef1bc5015e296863b00561b943529115104e23dc38387090f82089434983f31042207c45685130a2217643ad8e0f0e2e089403e89110fb60f84363813d017e093c20e80570f3d211618b90d318891f9632c84388e6743f488a4671887637aa032c0650ce11abe68a850e8ce3011c6f8466f8efe2a3a032c02b1cb601942b9c0491bf9101e352848880cb18ec29c8064834f010c02480470056004c20384090c7e003c0d385391cb6004c01581a70a723adc009802b034e14e47be80130056069c29c90b7050218a416a823b1042438c29c860f09fe121c25781a301a22aec07086d7137913fe24e909e834f3cbc6f88e6f093a183c3148ec5034e3c62163c5cb031e174a0d3c48705020b5411d882121c612bc0d18f13094e12dc790419f8502337a007c6110c1e18a4306802b002a004c00883f30a0e222c007819f034e397c73882250dca13fc4108827106e438c45688f71242399416585731cd61a5c40f864b1cd210ec2ac82c71cc619bc73091612202) (ReplayFast.packedGroup 6 0xfa443b8859121e49a412382970cd21d026efc06b161e01ac5634d4d89f236124ddcf4f137637e2416c835112220b21a9c35304c52a7e3598b1c8db312f4030843884a702340dd80b480d7130c6d3806b05e2094c6a68f550c1e18343d986db0db21b444db882f0192377c504821f23ca039454f84f714922c342d586b31b8d377e17a8369140a2b2410f92529b8f0ecc5048b0d162647942f483d1257e027c4678af3226a05fc0d84dc59bfa3d9c2228f6e9a9b36ac341863f09261b6c1298c9f0c1e18343688dfd1eee3d9c22284bd1edd327e58d83751605281e93491fb07d126ee2228f50905f20bc588489986d2281a417c2f515b9094e3d287b30d021d2a0eec7a50f661d3209bc8990be101ae2618da71b560bc4133828f0d060dfc1c4806b026b282417a8a0480d70ecc1b18335064e1b5c6d5863f1b8a1b6436d806b1d7e3b1c75e8ddf1d761b9c0ee82f504260fa443b8807193e04d409b41dd9d861aec5888b0315c6111438a81391d821d0425e8913160a202445284b503ba059a035c06b1bf904de09c8137062a20bc129406b8db21b6c1d98dab1b8a18fc36b836302ba01ac17a83e910ee243c56e87410e2a2b22035c15d0c1e2c445818ae300d61c544dd8ab1161a088c6898a9f149204345838d851a4e1acc6a685c316253616111860f0c1a36126e2c38b05e1370e10991649b571b5c7bd41db9216245442a887b069e076c1f44da79b4e36ac5874dc1842635fa6d5c243158d369e12182f09b4b46ac2f84a9f8396322450042f185e20bd41818a9e85e32a841788acc9b43085c6bf4d139a2636660fe80dc9b0b039406486d09b034634884887c9aff1f44906887c9aeb45c40394d738b861e226b8cb0305ea2b3a6b0c75f2251348e19984c29a37082c8ee49b7936e0bdc17a89ba936f2b3418389b69a23072c0594ac581fe14aa261c60f09862b1416782bd1a460af416782d10c1e190474e87e11f712b163d284c3158a1eb46888d61161e35c41f3878b1a363d5a6b8c7a5161e1eb47af8f4d0f163d845a28d71154e1a045a183750dfe284c5958127068935c67a687a5161e1ecc1b9874d168535863d287ad0f16357e3598d5495632ac42f84d378f162c4a688c7a50f5a1ecc320878b0e9634445878b45168634dc1f3877d205134de3208fff06e6090c5534d118d66090c6884d138c1e18343dd8d3519421b42562c7ad0f4a1e2c5628d13059e34dc3d687a50f162b1468982cf1efa1df46aacb1305ea2b7a6a7c7150e8135366a68f6909323d8a6a6c49509523dca69bcb450efa3df2689cac51eb93446555830316252b163d687a50f16090c32086430c1e2b1416882cf057a3a7481b8fb925d20ca4689849520912b165598ac5158f2a9c177c2ef15b52b1618186b315552ace5878a018d662c4a46fc8df0e81130e2618d37057a0b3c30787ad0f4a1e2c69182430cd21ecc3d2874b057a0b3c36b8ac7050a2afc562836906ea1ce45598a011f7605146888360958f0af416786d71f5e34447c28273158d34de36b87a5161e19a43d687b30f161d2c5a28b431a6e0f9c3fc877d078a3d5c52a824313da2a9c68882731f1134de36b8d37154e090c7b087391e9934de14282871c31343e6878bd6955b0bfc17682fb155934ce5eb82e916f5343e17f82ed16c9130e3078d0f09860b3c15e8d331a47348c3f08f389a67090c6874d319d32125474a481184360392261c6d70486130a278c4f11ec6127473b44f18956125473d44c389e219a430787ad0f4a1e2c3228b451eba1df42618d331eea127469b8e8289871eb47bc848f094e3dd474188110086449c2618d3089e31eb43d2878b0ff23d72261c4c309e1352e91980a29a83023c0584d39948a0bd45244d378f5a010c3f08d309a6b07ac0fb80dc9a630ebc4f681950169343e68786d71a6209cc1438d35059e0af479a8d111e7134d67ae87ad0f4a1e2c5a2877d1bfd34c63d687a50f1634c242bc03308a2014412a885700e534ce3d684b91022121a694c21b0399343e3d687a50c861e2c69486dd1a620a1c68784a11c3d34c65638aa69a531eb43d2878b0dae34a4687c2cf1a1d34a636b87ad0f4a1e2c69482bd158e09cc1438e011a223822563c6b7158d34a636b8aa7050e190c70f860f092a12ac7128dcd1c46349e25c91269a1f343c3fc4d258dce03b418b4d0f8c1e0ca46874d23859e0b4473a4d118c1e18346884d218436037268fc0ed19011fe65a28afd07722c3a3a9c05110fe222444090d50ff243643a94d1b8efa2d12689c7ad10220acc1d54d1184c2006c1594d0f8f5a0eac1d680970565343616782bd1f691cce01b87328cf70fc433d4d07842a446a23bc62d08ed0ad63e082b4989718cc62540a38c56028a681c7c32259326e1088c9a990b165c6424c4f806e313a680c039227902fe11280be99fb0b149544cfb8186484267cc18723e91b0626d86c08b37166c8ae45ed8bae17b267ac7c9123d32b60a68cac98af00c462b4311807a0c42679c3bf24f933c6110913092931f5448e491787da245a484c229121123ce11288f290fb1f4443e40c1821203024a2c94905d20bbc4a2494992920b9c4a94ced808646da671c57d0911337e396924099bb195432b87bc99b718fc87c4cc58b7e33121a6c715069933561498641053533462f788d30969331628a8cc09987)))) (q (q (q (ReplayFast.packedGroup 6 0xc2436c84b91aba085c3e585f111a2225c22a805300de0dd455890030e1e1c443a3430989c6085c3e5919f14260dd480e9005156237041ff870f124102766b8809d03b20e2c6ad860f0c1a1b4425c8e6518ba027426781d904ce01ac31483091a2620bc33988390c7e0c4423d823a9073392c24e8ddc8613356c307860d0da212e425e8e651376317404e8363099e033c0ec826700d618a474287e10c7e0a3c1848e031c5e38c441c8e0a861300f411d882510860c2424a8e0505b2383262ec06b0c5207641338031047602741b18d5b099e399406782350c1e183436889bb097a12e463082970c7e1a0474e87e118ba344a630c1d9013a0a3c1c58d5b1cca01ac0ec809d099e3a14689862904ce00c411d8c5d905e11ee33987c71cca0824307860d0da226ec412884310420d8c06781d904ce01ac11286290d5211ec17a830888f725545868e73156102766b88d5b08f6027403581d9046a0a7431f860f0c1a1b4425c889b9aae373c24e8e30813b01ac31481d904ce08d414e863f08f60c4411d88290fee39946898223043607bc0f682091a6a18346ad82930db2133c067860f0f661b4425784b911363174029806f013a0ac4159801b04ca0c641af409d846a0a74340882f0f8e0a4c1238669123e18fc30a86130f5a1e943d98d53013a431c75e8b0d15c629242f88cad06be49b4466830f0632012c4308af3065e33cc69b4c5da0ba127474f489b888a12ac755447b8c1e356c693809f0c1a01ac11a81d905261b6414e86810c7e19a473284cf019e099c31486bb0da21f8441784af1376354c23d489585ea2b6223dc7c70d52355c70d8c6118ba38c47058e3d01121cd411c84591042225441b889b08f5355e24a8e4888f7458446e875f08f5354e3148267006208ec41487f7104220bc3e386bb0d661aa46ae8d5300a601bc24987c70f5a1e940b18ebd02c22c3458985f10f16322495f88cf076616448e94d53913620dc800905d1f7a355c8338d531e3935762228e989ab739940ec806b0c1e18340708d851d7635fc6b886d10fc20324072919f0412086c726862904ce00c411d8821113620dc11a829d0d0220bc3e384af0c7e19a4149860d0d763afc20a8061073a12fc13291131d8235748028d5b20ea41a47e08fbf1e3b1cd4044916108aa11ec44a8f158ebe2372760c82f1d8e3b04767cacd06ea2812760c7c705ea2c345248a090bae17c476088cc9d8f12548074ec185ea0f840ad831915e605fc3f4849505b63f2a75fd089088a41c275ec375105d3aee6b884ef1d4f2b6417a8b0c9d3b00c411d882510863a741848f9505b23f0a74ec03104762094421844506123a7416c84951f8d3a7624a8f9886131eb43d28ad906121acc6d08adf12130ecc3c5483985b203c441c8908884b194c2124e99892a421a743c199032214a26bfce850d0219a41b1860f0c1a1eb46c286d10fc20324072820903d6086c41787c71afe0bd45868ab10e2a0dfc5714d7f9afe2b62742c267046a183c30682970fc22b1c36c8d270dae396484e8fd507e218a4018823b104208940448495093241fc021840d2122014c3ed90b30a9a151c79780ef215935fe5228acd042e35fc1d983b7075e2b2a741c03118ae112c02987ea9cff2b6c1798b0e9cfb05441b04e7b9b963a142258e869cef1f1c48f4e75921e1cea739c70f0e22207a732c2fd1cc903c632980f09ccb26dc58789bd05e62b6a72fc3891425130e10783c507b50bc675a84ab20fd0bbe06e84c301c1076617381d905e20bbc58741d985e22a9a0d9c1b303b206d26f1c7ad0f4a0e4c6418de307ad39163d687a50f1538fe0bf88149a4707840d74bf185fe2fc25b3c3a3068101ae691806b16ce183471f82e719aa39cc33486410d0643bc36c8e4516ae11147324e3f81c20bf25b3cd2300d6183c3068e5f19aa39cc31f86410d0638fc36c8b570fc22d9a71fc6830c8238fc17e4e7384860a72738c6db0dae406a72fc2e700d5314e5e98a7f18a62f426ffc05d04c52d9e6ff8b67088a397a734c3cf016939961688ea69cbf0af479e4e51812202c2722c2d11cf139061688e7c9c7f18fc30780e10fc237fc6ef8b57089e2d9e15e8f3a96af2d9c17f82ed16ad38063e48ab0955b37f47bb844f1ecd0b9e55682e69a47348c700806a9c772f4c2698bbe9c03183c7004bb3889639e25b3cb6705d22eca5f9c19907612afe0218252955f1adc5f942e785ce2afc1748aae9c670184130435380ba0d4a70cc0430169380686487e1137d0c066fe82711e6d0bf618082fc937f0af47a047939bfe0af47a1844b1e790c06176830105fe26fa33cc2870c9a09543c986789bff0af46fb4df985a20af47394a078f96084c5034ddf857a3cfa6d3c21311d135ce3d687a51ae5271e72c90c31c6d270e5e982e916f10bf617e89c705d2270a173c2f905ce2d8a563c6d7214926ee27b8d848987088c27d406b8986369c0358ddf137523a61f488e910ed26ee30687b3158e0a7414986810d0618fc5a18b1913762c3c1ba836914262bb48f18145065e2b6c0b782f3043e26f24ddcdf91e9e26ec22786d91ea52b1e5638b0e9bf70dfc57648e18e2a04e44704df18f9237b610a85f09bd700449664de5819213d40724ddf80d6369c26183b3161e37846ef4de38b221e226f0c36307160dfc1c48b4315da284c3e587150426) (ReplayFast.packedGroup 6 0x33641ba8acd07c2246c1d9859b12262c4a2cdc95712a61eec3d687b90f4a1aec3d987750b360f5c585831903320d741d8917d0d3e189a48dc7ad0f4a34dc2ed87ad0d7616cc2cd8b0b12362bcc18c922892374a4c3ae83bf12361e0a2cdc5db0b361d6c46188e2901334e408681d906fe1c4c37f880906ea2c4c3d687a520d20ecc489c3d121161e2485885b91615202637f810d041604ec38987c703b2059c40489130e8219a477a829d067241a2861cad31a720434417890915aa04ec3e385e71eae169c4fe837511a222f493985070a122c2c86187750dfe174c85a50c392ae254c0ec837f0f5a1e943d98b1321860a4c1ae832d0f15430e03587bb0f5a1ee43d2917d20d2189c1d9869d102a05ec2c74ad595aa0bd45844909921242e63598c8fa0d20f546aa490983b20dfc8898319061e2b4c41789091d4e422c69c820b021a42e46479068a17316cc83a508b95e60bd4565507599e60efc0bf9242991f34e4086820b0f8e0ecc1eb85b1191e0bd41ba83e91596419643c88132309323e3d687a515e605fc0d78789101a16e4552c861154a2c2a500c6550d0d242603587bb0f5a1ee43d286bb0f661f3410a882f15a6242469c84e90be2233444e8c8f1cfa444c117917d06320c6c8328375159a255c31386cd0d3a2c148f88415101614a473b8a00a0cb34e4274830f042a1f342f888cd10c223444879065076641a437f86d70e7d41a63d287ad20d20bd469b50698f4a1eb43c58adea0cb368474c8af316262a9495f91810b822c2a82fc2f5148924263d28ad3042a1f343d685a7021a27f446688cf10c244d46479113061e0c6482f82f515e633cc589817f121206ba82fcacb1f262b32647c37f03b12b4e56982f5160d1b3e3678c8ea093133c072504786420eb281aca55078a2d12816c7c10dfe1cf2814c375161d406e1c59280a01f1b5c797500183320f5a7ffc3ff20fd21d643a83e89e9f06341274d5d9e9e35727e5d0071f8f12ac7494fc18f4a1ecc7dec38b0e993ee691183e89f6b00fc0984f99828e4aaa7c4c38f1ec53e1609381749ef30dfc14d4f75a32a11aa7b9cb0306ce2b927b8c3fb07ee159a7b7d0f3255d3da611983fb0de6189a7b1c7a50f661a143a84f61837a02d27afc31d06bd3d6e1c6874c9eaf085408691ab13f93d4e09d8c7d24ca14e46d24f518ebe061c2bc4f4f8e2622e448587409d3b3a747574795861e1bd23a1d28b1cdd1cfe3a187950e7d145e28b85669e9b0ffc20b90629bbf0b2c6ef4f3f8f863cfa7a4c3b90eba1bfc3c14f418fc20acc04991e49e7f16a42f44c85842232120d8c1b10bd532162f588cf015244d46424f3b895a3a8a0a5c56d0296159a79ac09305653c765868b051616085472f88d319f53b067cf82d91f9d227e67c889f19f526fe16589be9d7b0b2c7bb4ebb842a04e472544b5818604fc25a4dc186ea370225ac4170e3612d23c9c2cb0f253abe6fe827d1cb13a7e1e28a529d3b09ec7bd4df9859637e274cc215056a1bfc3cc8d029d1f2b341ba8dc107660ee41e28acb148a06341d6830f0632354c5644e8586fe38fa73bc5c1239539ce66b873c9cbf1f242f84e4ba35617aa71fc319222538be09f855a836344e40d84e1b905a03c2450c1eb0b1512d645084b4972b0dd41b38b949c0b086c6504e03968a29546fdc5ad078a36026f0c37f068936161b48d4e936f0bf44db445987fe11620a5c14b0a5135fe20a8cde9aeb13bc6b84d5d8276344a6adc319049d24960f089249aa704e41a647df80e61bdc3ef4d4d84220eec8dc4d278b1a161c0c9917490fb1f448de887c98c31f246304d13882e1c4c2ae4c61842a217262ec7cd0be12ac63e685e8943704341dd8e3e938f16e42c649bb821249ba46ac3c515e1216e75789c6908719cc73b48399ae22c623f1ca09140a0bd450947478e8e0bb417f8a1a8e8f28b41748a1c80df014c6ba881a80d701ac165806e88f743ac0a9440389ee45ca11dc71506de1d02037c1d900d608d40378683053a08ec72f806f03b201ac11a8683053a0e2c0378e6503b2353411d8b3d042a01ac11a8683052e091c14e8b4308f60dfc57692691bc2100c42d83b31656235472285ed0b4a2d1223dcb0f047739940ec806f0d0618a40358267019e10fc11d847a861316a4597423b86120bd40358e6503b201bc6a6823b0db62b6411a8683053a1f3c1b191a906fe04e4564440388061912184c1d900de39940358683061218a413380cf087e11ee23d870f8dae396236cc0c909ea467a23dc0310fc50c2611d86db061239940378d4d16190c260ec806f00d608d4341829d06fe0d8c3e691a902722b8a11dc06b046a39940ec806f0d060a7414b843f019e099c314860d006208ec41487f700e601341bf8264813b431c74684951d1d01be0ec806f071601bc04e8b1900d607645a1847b06122cf223dce650c1e18344dd86d0861308d43e484e3161e085c2f888d110b20c243348297048e0dfc1c48aed24d2284a184c7c906c62ac438a8dfa80df02747328b0f03b201ac11a829d0d022d0c3e5863f0cd22c64133860f0c52183436880c913762cf410b84e300de17c4468889708b200f411d882711ee0c2425c8d5680df18a413380310476209c47b88290fee208411a829d0d022d0c58c860f0c1a1b444dd8b3d161e0324149863f0cd2259c067822509c6)) (q (ReplayFast.packedGroup 6 0x105c09a85f090f3086c6f2413591a647c205cc0b90d8204d21c2c145070a478c0b78331053921de0a283850fe506be74e82871d5d02e60d78135017201ac3d28b2b03b239fc4de84b1163228041c48cf1053a0a6c5998241073a104422184f71e9a2c8a43ac11902dd214e117822d05251e3e13d8e06835f04d405c896512d22d0c59e8b2b03b239fc4de81af14aa0f6e1c48123043106be10f8b0f042e1f243d989fd0b4e2344467890f226a0e240d78aed11f648c46c241af828a478c0b783190212461457e4135835e04d216fc20f078a0f6c429902c835f02e45a181af0f4a21dc55180b9205206bc43b821d01721eb43d28b2b161e0b7c5a2873d8b8e0f543c742df84261f2c3d685af05be2bb478a8afd077221d47a442df8dfe084c3e587150ff21cf4084890d05be23e47a48afc90ef06bc05c89b7205202e43d28adb161e39fc52a8213137a088c6b98b45078a0f6c43c88a50bfa18042db84cf09ee2cec67d8b228ce304ec38982130f960f141ed8dc310ee22f4487867090bb082c42e83e893db2c142388b0a936f02e45878a5520522cac3e58213021a244c5a285b11c8a0ecc1e883e920ca2bf2489c10d04260f142d983db10bb21dc43c88071026244a3fcc1390e2a39ca0d7c0b9142602e45a180b9167a06bc48487f88af715ec1e647f98ff206ba404c4d319f51fe605c8b0f06ea02e452a8e4507660ad62d58d80835f02e459e80b920520ad40d780b90ff2086c096880905bf063416f4809961e2d1457e83b90b5236023fcc0b91c062c3a15ac0b9056906560ca82b2856b08543d68b0f168a2cac1ba8dfb1d320ad452a87f90e2a3c54576475983fa03921c7c1fd01c506be05c89bd017239fa09aca1301731ecc0d781d9026a02e43ac838f25011d663d289b7017206bc09a821f0eb224746af475980d61e944db80b9035e04d42588a011ae220bc3398ad308163ffa05cc0b9035e04d4360c1d909bb0e247c240b99abe24240ec81af026a13743d28d5f1d4e2b4c7c48d71136e3e6456a8d750eea1f343d68d390b4e27f446688cf113a44d43c580b907a2371c8f2908b013e378a05cc0b901921b042cd44dd835e04d40ec838909ba34e4091817489bb20bc6af87751d4e1d6456481d9035e04d41c48ad30f9a26dc03582110b4e27f446888cf226a20241b488fb0536195434386d90b36137442e8e4491f7087c3dd87ad0f721e948be826500b2050c8f2820702de027c0bd81090359217675385a703b204d41c487750f9a087c1d983d11b8e422c0fe817f02de042440a4809921e2b2438a81af026a07644db87bb0f5a1ee43d287410cd20a6c8be8265100b050c3f9475983b206bc09a8389136e087c3d9814523c605bc19790688eaf04341ff8f0c8b372b4458242df8f5a0f3c4f68d23039906be0ec8fc1136e1e940d786190c3e1b44201882f0f8e06bc3d686bb1d4e175c10a859b033a13a472f88cd05be0d8c1ba90f3063a3c54889908b15aa1c4c949880885bf3a9c2cd82df1abe1bf63d687a50b921e2216fc82f1d4e0b7c56482150b3613a472f88d1121e26dc10d87c7035e186430f86d101921ecc5698f5315aa054407284bd0ad9166e41789b7035e186430f86d101921eb43d9859b06c643cc18e911306be2b540f686f50a0e412463e459b9a7220bc3e381d9035e1ecc16f8ac906fe0c74552835f15a604cc7ab41af8b3620bc7b78ac905be3a9c0d791c11abd0d3656b82f5161506be417859b1ede2b2416f8ea7027234e43598d551ae6082c3e387ad0f4a2b4c2d8810d02ce2014403913510ee1e2c64483b30b720fa40d7818116150b7e3d687a5069a355416f88fb1a710b7e1a68d551c8a0ecc1e8908b02fe085409c83df0f8e13a42d5885d1b8224a416f8acc869b08542eb871502720f7c3e387ad0d7613a472f8da510ba2344466822710b2243c94988dd069a3a3c39e87570eb203b417a824d0dfa255436f4ac995920bd4571459b8f4a166c66c8aa3191d2b4617a8ad0991f3364417859b191e1eb478a908b1d4e08543e384e90be2234442c88cd0bae1aec74792931a6e1c4c56a4f15831a0f3c18c83ac9a6f0bd44ab87b303b20dfc8588ea709d201ac3dd87ad0f721e946628e7d22fa189c3668f1c99b3166c66c86b31ae6355266ccd39041620bc3e381d90b361eb43d286bb1d4e175c1bf8aa506ea2b344ab83e119b2355472283d1211634dc56a87130f1216442de8f15236542e632f829a9a6f255c56687b321623a9c03587bb0f5a1ee43d28e7d22fa1e2431385bd0d9a13a478e4cd98f6607641bf90b10bae1f1c03587bb0f5a1ee43d286bb0b5a46cc466886119b2444c1ae835f15aa45f40fa87130c4e4a4c34f83b121152a961058d371aaa07641bf85d70f8e1aec72283b307a2422c1ee8aa515aa1c4c64485910b7a46cc6c08f15919a3c5458550b1845e08cc1ae4aa59c8a0ecc3e387ad0f4a444c18787890b2216f48d98d81154a233269bc1d906fe175c10587c7136e1eb435d87b30b5a46cc466886119b2444c1af8ad503ea07b40fe87132526422c06e83b11a471a7c3f04cd9861e0c64679908a9237082c8d988d1119e201c89a89139a46059a2cdd0b90b3524263d687a511f520263d687a516264afc3c5459b95a634e4086820b03b21eb4417890915aa0dfc38987c700d61e948618ea71012) (ReplayFast.packedGroup 6 0x5462f4dc78dca1c226b9c26d1ae5370e04680b480b719540da80e51942016a4d0c4e309ca26826d3c6cd222e33ea5f0c4d317c136662e185fe9aeb01443f54d7380a218dc3f54d719d8a05847aa47eb80621fac89e49fd8076150488146f38de627f20bcc63502f12bd657a8a7c97330b2c7204a67848619122cbca6714ea2c0c1dd8b98841f083c2cb4b9f9ede28220d8caf3042206c2469c8d3241d2bd65cf83bb1619299e53383c1076e2bd2533ca4b076a299a6b0c22d048200a244ccf6f1132285250dc3d1075d165e50d85968a4b03fc2924cd999b229541da8a6e95d31c4c5744023802e008c05a4d55a1822fb264fcc9f1415353679485351e1d34e617483671699348e199829a82cb084c0b24bc78f4a1ecc7de806a94db2f1c53683b514a533661e083b715f92f1e1e083b715f522ce1bf90b11165222e1bf90b102a239f47af888a832b37cc0ca917696ef416439c905693ef0fdc1fa8464841f286c109820f13ed2dce0c98cd889731a7425c84828f1316f43c444ff89fe3ada12bc05504ad23262d988c896bb43e446e4b5b96b62f1c1798b72945b05fc68347bb882611a23dcc7bb0f720f6c8d08264943b05040bb49fd820a14a24e2c5b90f1127069108d2293670c644fe83ac91d31c541b488e8884b015421244338866018a4d7c445212526b64d789ad138126be4d782f705e62f324d7cb5d060e2dda4d6c9c505ea2782246c9b3091a26bc17a89ac936728b44d982f3143934de34c91189a4f3aac2258eb4901f3934407901698933ddc7608fcf212a3c8462490a699eb1b7467a4c778dce31da22bc0c305c906c60bf81b081c7088c06484f701c504de09b84569a471f2c1f44c9b81f604c21eec3dd1935125e74d9045092e40ca68dc6d72099336666c858e99f703242634cf18f921f2c5e948e98f9623a266cc58d0a3a174a659c0c700c5323e75a849d2139322636b902297af192c0514b95805a00bc7374b7d80a61fb601887ec9447288c1b48a2c96a72e5495b4ad78f96369a563c0310fd608da1edc05d07b5297602980511f35111e52e8ac708a6111c7214ac79cb211248484a5d9c9a422422590a494571b6c5634a1b842e084410a89f2936f32b4936491ba0fa395c222908e91f73f4c16c8fa691bb415c81984511c5121d66598ebf1c99204e726907108a24292407c1611e4120363e6891a8eb307b46cc46d997b229fc1df8ba08d773c5c24a8f088d23423c859844b1cad19560f687588b2f28ac1058a7c896338ec27484d517790f6e3dd87ad0f721e941ed43858d3a121a122c0c909f506b6046808b040d016e02d8438817302347b0406b80d6076204bc097040d01ae05c82fd0f6601ac0d6821f0f4a09142588a01070a0e2432a829b053a0994120801b0286031c0b791e50d22467a1edd17d04c9091605c824505fe06b44e1887701720bfc1748b7b12ee25d40d68b4d06d20f6c26e8a5d16e60f042d38d80848b09142cb45ed828221d4014459781721ad45b14245835a21dc0d686bb01720bb45eb89c30f92175c4c3898507c22e2c122871517b20f6c53f8813042216b45d085970bd91aee34f8f408b2f26144c383db14fe0e243d686bb119a233c46e91350eb623ec5e88293033215cc19683b0848b02e417681ad1716261c4c2806b071219541ed82450db2032450091e505360a741328241242909160d680b905da2f5c4e187c9048a0e2410f9130848b0e2432a86d10d3e187c12282ed177e030c4c2898707b629fc1f0821f0f5a2f3409f859717a213746938bc70b22203c49485731019203e1d983d507a229fc5d085a7101d195632a90b89213048c1c4917a8d231eec3dc80d9040e0b360db80b4856b467c0fe87f2835b02e43a381ad121202e415a82e915ae1d7a0d6c0b9056a0ba456b8bd70f6629fc1668bd3035a2f1c67d8bd91c8a0ecc1e88ba10542322405485bd0d222f420dac1eb245906b60d68363136e06d45ec8b5314362e825a9c319049e27f60fa835e901b05fc5d041b58f9227f446791350b4e043410583c705a206d2166c0b905d20b346b9875f8d6e2f62166c0b905d21e943d686b717b21e2c05c82e914fe2f1c2d880a9021a082c1d983d1036a0b345d0880d054205fc4308cd9073e1cf43af8edf0b722f4248ec3fb07ea153a42ec4511bb11cf601f80b50dfb008409842b595ae33c405c87ad0f4a2dec15a8a5d10ba1bf439e89c28dfb247437e8b72923b2d8c1ba821b0b4636041da8b5307a61a7c647485d95ae02e435b8b7c856b2b5c5bd8cf1017233ec5be885d0f4a2d8c1e082b51386088c48e42b586ea0ad242ecad716f602e45b98b630f960dd442e4cfb8d6e02e21c7c1ed071d19c61ba867092270dd448948138b5a49d443382d110263532678c2fd01713366054810d1cc20ce46fc4cd78b4e392a64dc5d71ac2326a2cbc597030224a2647c2b3011e031406e41ad8f9206b256bc6b50171205606280b4859b1a7c15841ad842a169c40a810d13fa3d5c16688cf03c244d40d6485d878204342d8885c95ab04342d88d1a933b3dc44ce4ad199ae1d02552c67305e11fe637f87f8936f0dbc1ba8b8a929b0b3c15e8fae92970af479c490d864e0cb414e48159eae07840868814914b169c48d44d98cd20a5a17dc2fb130e0be44a642fb85f60bfc4a540b981723f040ec413589b2))) (q (q (ReplayFast.packedGroup 6 0xe3c4f545f78bae22ba260c4cf07d210c41fb820d01aa175c2b587ab0e4a128c872847d0c4e262c60284cf07d210c406a856b0e4a2bfc106847d0f56128c39087b707ee440413e85d7115226944bc84e7126a06d411985d503be175c10383b1043625f44a08983076e23a2251c1f70982163a106c5d7041a20921f4c5690ace07f43d984ca841b08342ed85d90bed083625185dd0bb2083460586b3180d083610684cf134215ac0f681150ace03542ec84270862272434383e921f2038a1f4c27d094235ba106c9a1099e1e8c30081ed0ad208842fc8591239a45cc39084a30bb2279c2ee85d903ca077c3cb8bbb150e274c5198c0918160dd41e2820d24420fa2251c4cf134209f46de85d91382473c3ea91730c0207b411089dd2202128c2b587210f3a279e21389c88f3b17742ec8bbb17ee2a1c5198b91181204341b3879c93bb17642ed89dd09da308a4d0c5db134217644f385f7899e27a45b58c23179617dc2fd8223060e27722fbc5db0bb2308c2ee8bfd0bee13b46f289dc96d7176c2ec8bcb22e627741838c2293831f5479449a193d2133c6de827d13ce26842ee84270bb22eec60382f516d5268625189a10bf6151c23249a193de17742ec81e503be07b40f78223044215b403c87a30f6617e479484cb0b22302c5dd8c0914662a1c4e983c506ea270410644a38bba176425181ed03de088410e856d00f21ecc2658bf7177630245198a87021a2682251c1150c021e8c3d287d50ada3c5c25149e993ce2f742ec89e90f4a1f5c3ea8c2117d21acc5f54c2181aa17742ec84cf180a1a1c32c84cb09ca301a602c27d1b6d27a64f384cf0bb245cc4e4c9e913922fa24f4c4e709ca27a2251c5dd0bb2128c5fb4bdd8bba176460284e517ba03244e4c4ed139130162ee85d9180e2fa406484e713d1279e2eb88258bb241242eb85d90bba301426788250bb6308461784ed13ce032426587b31b4e0e3c2b64cb5996a358c2a08cc8996b14d465a50b9898a131c3d6909583ee163a845c4ed13bd32d629c8cb4a113131426387ad246932462c385890f5a48ea645c19923dd12462eb85dd151214b451a849f021a356465a8491026200fc64544f393b613b460c44a38bba1764279449f893e14d4251848b0a8236446488cbf1bc6361a3b4c7690eda189a568c63b0a621dfc6e349a186ea1e763ce81df03ce1e5c568406d80da2682834c0c909951046023841093430ddc4d0506580a6143c68a841e9f8318e47e04be38bb6175c5f184e51849278e4f286ff13c541265f384e5185d40a64158c4e93431e740ef81e70f2e43d237ec0130df922be4d0898a9153195c392862689e7302437f8c0a84fb12846b3827d094a36ba13ed02904fa1b5406a8dbd0bba175c2478d9d1b1a46d466685390a1e22bc45688a911fa13cc1b684a7019e351c64b81cb008602440575029894203546b384a5094e36bc64b8547217930760668028915714fc66648258bba17642ed85d71842109c60240d59ffe035431f8db704fb114c63740d59ffe36f445586290c1e190c06a86d5008633a413e82cb104a17742eb84f3094a123c0678daf1b1a024488b92c9015e16fc6ce85bb038e307429c8ccc98f7007409840d581aa190c67440d581aa325a455cfff0c7e36da06ac5dd0bae1b7463d80d51155209641282389fff12846b34fd38a7636ba7e0c53508024564287c5d90bb61b942874fbd9ace113c6374faf8c86103a7ccc28300ed022e045809121c922ae279882591562092042c837010a0aac0c187da862b1ba418a4f89896e116c7a6481b9042206a7c2c89321c620ac40dc8e518ae1ad440d4f7d98ba48942ae4ab58fae2ad27b7c7cd0bdd3d863be86330d7121f610b887c9ebf0f9439187bc880f026c2034f4d80c23d327abc3d50f213d4e85f82649e9b199421c4f498e5215b27a0c3a724911bae37786eb0f7934be32d82629a5b34bc69682068e3f1c7c38e86269e53170c2fc4f1d884e43fc78bc1fd09953b1623f84cc80f31c842b6407780f2000403b4ec18c72231c37388d68cc319843de4ebf99ba1a1a755ceab0d1d26be84089af1cb53abe3eb85fc9d570a4c4adc65b0d0d25664ac895b00513a9e023840c9d3b1a8424141158fae1802087c1150006043a136c22504da01448a082369897014c36b862b050e192c225888c858f0b1c69485d2953b0ee454e47c38f9a1f0c5ec4ab98a822ae21b6c63306d91b4601a8c4a8d3f1a7c3684de3838e378a6ccc7d51b31286e3b38a1a99e31f1c67849c78eca271a748c7271ebd354e1b78d528a2f1c9428b4e8f8d9247c2627c637189d39de3b28e769c6719947194e8d87ee43a2259c5dd09651b7e11586de9cff39fc25084a71d1939fe74884ab200939f624790028bff088c2ff4e73a306170464d4e5f89ca138c2688c0c8e1718e401d854123361c2a66bc54714052aa618c8df28da3197c3684aa18c62112c02987ea93f72a844fd837515512bd6108810d19ad29b65368af49cab087c3ac81709c9733645874af9960e293c1db8af885833a6c7ae82c11f6d215e16c88569c8305048294bc7978e076255ccab90c7a00f490f4e3b9d9a3df26fac6391efd37be10f817090af09dc42b4de99c7637a46f785351be938ee71d85410a6e395271dce3d0a7238d26bac26d1ae9380e37387089bc700fc2a48c9a98bf) (ReplayFast.packedGroup 6 0x7c40f781ed041a17e42db9173032603542ea8321126624c421583e90f661b3c28f856a87d31da43de90e50e4a11f4313432180d2133c214820d0bf216dc5ad407980d2083426784290bf216dc8b985dd086201a426784290c0207b410685f90b6e16e48b9819301aa36f42ee847f0e4201e43a4822108ba102a110cdbd01aa083403484cf085217e4190860104420fa223fc47f09da128a190c57d0abe46d4190443197f613b44e74429899e083403481930f4610c421485dd093e2ee45fd82f516d1127e2ee8dbd00d21f5c3ea8429093e128e60a86ff1825127e21480690faa1f5c6de85dd093e2f0c17a8b70893f177437f8bc105ea2dba23fc9d90dfe275a218c5b7249a07b42fd4429899e064c21487a50f463c72214c4cf01aa08340c987a31ee210ac03487d7085110ae30c861d086217da214c6871809064e03485db032610a43eb87d5185a1acc614442980d2133c8b985db13590fa624f848f1ab1079620585611b6e1174263419380d2083406a8dbd0bba176c26783e903ca1bfc0c985f90c0216e40f78c03085243920c9cdbd03ca1bfc1f48069041a03542ee85db0faa300c0c984c9085315842af41e5899e01a410685dd0bb607945fa85b70bf6088c60084ed13a107961f48069041a035426781e50b6e270448e85f90bf648f40f581ef044611f488784cb0bb610a427384ed17ca266c8eb44298bb610164f286b313c107961068069099e176c0f287d518321acc60d41e58bb62f140f281df0f2e17e48b991cd0c0216442dc89db1516088460d80a5146e0f141ba8fb887d301a41068dbd0bb6133c3d285f922e616e42db84f303271cc437f89e309da30aa034c20d1b7a133c034840508fe157c0c98bc721c9064e26780d5041a0fa4034819307f603242c380d718dd064e6de820d080a11fc2af8069099e42e42678dbd041a101423f855f00d232d41f480d50bb6175c1fb8427085610a44cc87690b1e065c0c98029184a00fc032908a88ff101403483e9041a03542ed85d7099e13142b283f7084e10ac2148999182e1da42a78553094616442de85bf0212309c54886f508fe04bc92b46f58bb6175c4cc81df191643945d587b30d9e1e5483a4565899e0fa42028464898b10141f484cf08ca0fec03483e9041a03542ed85d7099e109c2148999182e146c367862708fa43945ba80c90b0e0bdc612440580d20fa410680d50bb6175c26783f5098a159437a84270856266460b851d0a36101401486cf08fe032c87246f587ea176c2eb86f51332305c28e851b080a151c3679089099611fc60e46f58a3e14544ca85f68acb13141f4843f04fa36f42ee85db1b6e11746378d9d20ca35ea262c5651b7a035410680690ac20fd41f4827d099e36dc22e84c519f6131c3d9858703fa43fc2ed85d709da30922c3c5db0bae24d44ef84270a3e17da2b2cdbd01aa08340348561099e0c848da8c908ac314b42098047115636bc2be8321999a14e46ce406980d2123c6c64069864217742eb8991131e176c5ff83e9041a09f406a806917f2101425f845d1b6d0e3e0c9802880d309f46db80d5064214b48d885dd0bae26444c785db17fe0fa41068dbd099e15940348cd30ac101a62ed85d70bba2ffc78191890cfe0e3c51a8ac313aa01a4637456581aa0fa4190845d0a5a46c42ee85d70bb62ffc2678569071e275463780d3192d1586290851f0afa189c2408029008e12464558dae8643176c2eb85dd17fe0fa410680d51b7a133c23684650cb210bc1908bf90922157e6b385350a7636742be8dae892317742eb8dbd01aa08341f484cf08da119432c85db17fe10bc1908bf90922304437f8c0f0d0a30342c38ac289830e340ba44919b7a12442ee85d701aa08341f484cf08da119432c85db17fe10bc1908bf9115636bc2b285610a4213040b8821f104912462ee85d713220fa4267846508da19644c780d50bb62ffc10685650a3e157c2b08dbd085e0c843b484910026065c2c686f5182239cc3ce88a907121a22454c5dd0bae1fcc412c9d509da30323cec7d31eb51bd62ee85d717f21bfc6078685181a2b0c2ee85d70b0f0c0c5de44918bba175c4c883e9099e11942368659131e03542ed8bff041a15942908dbd085e0c845fc8029024a04a424845658bba175c6de80d5041a0fa4267846d08ca19642ed8bff085e0c845fc898f13221da465a85870b1e07d40cb81930ad600a43908c0f0dfe304409284c08643175c2ee898f13221da42ed8bff0a2a153c2a98cc50b7a0c842c78b73032e04bc01443218bba175c2de8c110b220c8409785dd0bae26444c792568643175c2ee898f13221da42ed8bff198a2a24084851503be120431388a90dea0c3c1909075174d13061068dbd0b82124225fc5150a2e496c2b487ab0e5207d486886270902163a1f4c5dd0bae0fa45ef84bf1af6112463744bf897e09f426044bf8bae17741f48bdf01aa12fc21c43e9841a03542eb84cf07d20fec5f1851f0aca262c36785f70862189c23e90e50192272c2768bec8bef1b3c26284cb08fa07f47a486268acb2f8c1f4820d0a2a03542058fbc87d30fa45f144c18cb236da25fc011081e3ef21f4c20d099e0fa426087b30f5a12fc946856a898309f46db84cf07d213042b285d503fe10c41fb80d50bae17dc3ce868717da454c3598bee8f3b03542678fff21f2)) (q (ReplayFast.packedGroup 6 0x10fc00780ef0a5a129c24e825100a63fec7f281730912121c3258571095e108468a83e884a3015c0bec45b1fbd015e2538fed001e14b4262817d081e015c128849d04be09ac7f484c91fc509ae007852d093a06040288f831fca3e247ef425f9e8e13247a2425180a606860d08ffa82fb3fec00784ad02fa3fcc126c5471fed05f61fa800f081218540be8029009a190c29681a19e96060607783f3006a089405f873304be20820bec00f0c8614b424e84ad02fa3f9407484890ae23d2c7fd80bf104222b41f48ff282fb151c28e84891fcd003e0078015082618fc307840d0042385c501849d0142057e0be8ff88143129c7f6400f894e3fb40af8181001e385c501846108b63fe401a8f4b1fe602847ef400f9406042404f915b081610340078ff28303060424e84ad034107e62568ff682bf060424e84ad03423fcc29c8ffa8143089416a8c5707e603bc029815f104202843ed41a19fca05a47fb41819c2e280c30f86110826102c00984a7093a05cc7f6817d8c5610fc22d8fdf1e963f9414084871f0a12bc0d141739fda11847fc41698afa14a20afc2811d05056636b90b281f7029c0ff820303e207e40b48d17257a366c07d8dad02b235140af8ccb06620cac6738d2d1b7609ac568863b120e20ac169823882bf05646a280fb1b5a05a468b92bd1b361ec43d481f103f204240d4853303a236ec3c685510cdd05660fc81691a2e4af43d880fb0b1636b40f887a90bfa366c05381ff04060f943db832d065e0c9c6738dbb19961544696874d0c7600e429880ef04d611fc87d8c670eea16842d681a1186103ee0b48d17257a366c62080a703fe080c0f881f907ca36ec37280fb1a8a0cb4197832719ce332c696863b007214e4077826b227a11fc87d8c67104e05640af823d11ee144c383875b03021cdc39a836f06ea0b845a440fb9b7605a468b92bd1b3603ec6b281ff04061ea40f881f907ca1edc128877d049a332c0be8ce706524ad4696874d02e63424162858682fb1b9429c817c84a332546dd81691a2e4af46cd80fb1aca1b44665824d9a0a18448da417d8c7600e43849297117d05a607d8d65049a339c321817d236a029c0f881f903fe080c1268ce702fa0cdc69683490f6e1ea43a68dbb02d235143d883e307ca36b43c6877f172e2e3c5c1837506e60edc5138ab71212298a0becccb01da05a46a28251256a34246dd83950dce0c5c426883b02f9094666581691a8a080c0f881f9192a07340d289b518d909361f1824d1a124b6495a8d8b093a3252126c1691a8a0b4c05383e3072a0b64565416983fe080c0f881f9049a339c0b483351a5a094416a82c310e23252128c7b70f521d341f292a10b0d05a61288c95049a339c6658039014e0f8c88a863710420aa468492d905620abc6c5869300f60fc40b48dba855309346738251192a029c16c891084a3332c1268ce7007209446dd88f30c76208441388f70dce4ad468480fb1aca010c05389230d3236b40e591b7016a362c03d83f102d1094695a8d09049a0adc673424d83fe080c3d481f103f20f943db8339066634b40b9874d0b0e0b4464a92b5057a34220d0c3750ba903ee07d8dba82fb1a6405382c5072a23d207dc3e302fa09346a281a119ce00f407d8541199614d46cd92bd1a2e18d40538699058608fc410883710920944640800d05b20aa2128c0a703fe080c0f881f906920cd4696424d8342339c01e80fb0a6a366c95e8d170dce18d41f680a7044e1ec41f187a907661df43ee878b1042212424a8d8b25b6342434c83950bf6207c1268b54834303ec29a8d9b257a345c2a08ccb0a7636b405381ff0f62080c3d481f103f20ce43c58d450956325495a81c71a120cdc1ca8d2d0692068207dc3e301f605f668492d9092a362a0b4c849044e1b9c076881f0fb6094464040fb8c6a029c0ff87b702d203ec2b584ab094212542548c951b26362c6d6803f0122071c05780cf18da01441388c8d10ae10fc2228db5057235e20b4c4ab19961a6431a83fd07da029c64a817d02d2010468b86e701da125425487951b16366c16f87fb118e06748db42df844e2124456881f062a0c5c52f929b0ca619441cc91d905be479a3cac6e700821a6431a83ed014e089c25084950952364c6c58dad012215f424284b71af2194c40f87fb118e067405a40fb81f612ac24a84a9192a362c6d6857d0a924b2430f85288e93178c90947258dda0c9237ac55719c6154a367c21b03a119d65a98a408c030f7c09c8816812f1dac8234093855e024c04b434fa48e0d3a2fdc6e7072a0c4a2fcc0f3062917de33e86810c4d11ee23d82068bab0dbc5c286ff171d161e44c8b9e8acb18bc6fa4561a00e407c29b8ef48abf497c5a186b71875153e30b860f0d1110ae21590628a3f187430a868889e7185c307868689db1c8c1af44e786360d6a265c3671425132625b8486896b1b2425a44c580923eba251c0d11895127e2748b2088ff18ec55d8dc6886313a47b7442ba12614d4846442981de14e41f4c6e50a250e3e0c7821d0b760742190c7210acd0b7e46188ba84fb08448df42218cb210d2106c197071d079611185fa83271da4313847d0b1901b633a806c81ab0da416f407983321dc41d64069899e36f406a827d041a01a421485f90c0216dc0f7807903260794110419380f201a426784290c02) (ReplayFast.packedGroup 6 0x435c44887f7109e236c6228c6500e6320418986c508e6135c05d816302b6060c25943f7875a0ea435187e087eb071c04891e085470af415143eb8b1e16243b285d286f718e420043798e460d82183ceb120da127475443039e4a14d47844301842a369209ac6c902690bee1e791fe85f30dd4261427d86320cfa03fc6e900fd09a620b8e8e84c71d640bb40f38eb61f143c140f18e460d7203fc0f300ab0e5418b90d322c100f60c683a8804f089431b869724e208fa00fc01f20d61274751402598fe044a00fc49500a900661fb83f5003e009c1fc906b004a006424c849d12363a8c05a81cb206617ec167896905ea254200fc0f1003d009e078803d003f25cc013801f004a00644ac82ed131901562558eac807b0fec1fb8055088a423401e83f510b603c4309861b0d160a44806807f02ea3c4c0b085370aa624f203fc055088a0fdc07883f510b600f4309861b0d160a4480682fb0672410202ac03d00aa099c8c8405587ee00f41fa885b00aa0a348c74055807a01541fb8e431c0e095c41983f707ea216c30980f10c361a2c1488e1d19761cc442f884f07f6394c2fc83791c2e0f9c1968e28807b00f41fa83f704fa371201ec3f507ee216c07886130c3600f4147868a807b0fd41fb8dc50c7a00f402a885b01e2184c30d83fb00fe394c70e8279227a2084413884911ee217c2fc8e1704c61cc4343426387f6394c1bc83e71c520cbc32885cb1cb501fe1fa83f71b8a18f401e805510b603c41fd844504f6403489e8cbb104e1cc447b885f06f60de40b083e71e264104197842b21264a547ef405587ee0fd442d80f107f60be41318dc5007a18f402a844504f642347ef913d0dd232ec413873111ee10ac383909280ab0fd41fb82631b8a18f401e82f9068e007c30d8e1704ca0fec72980f30dd20fe472483f71c86089431083eb04d2381c89e805510421f6c424808900fe0c5c7078dd907264ba2131c2f9068e0fdc1fa885b04c60c04148919086030fdc18084451fbe40341a48f9a8603385c70e83491c0d098e00f861b051a098a17dc3e70bf50be61fc82f9088a355a17cc34707ee0fd400f861b05f23714132827c85f30fdc72183f507f60ca41988ac1085640340ba8f1302c224f213ec3f707ea216c07886130c3608d43458cbb07160a4a01ec033007a37f2078c0f10bf509a618082690f1d03c6078830305f225a2078c5fb04fa10fc1fb83f508d20bec17f82f5060e0fac1fd86a90d62160483190771c6e014c3f68f67051a3e54113865301e2435c46d86e5210116061fb83f907f612547249099210e014c6468535213d09f61fb83f508d20bec342866913ee133c21f83f907f626a436c86af1272185427c89930baa268c13e899f0b2611c42f48e4920d6426484388d100a6243c378873a84fb0fdc1fa846905f627dc33486850d5e24e427c89a30baa26a436c84cf07f20fec645898104fa250c73b8581135616fc79f899711a21bfc73a427d87ee0fd423482fb13ee1a14357893909f2268c2ea827c8de318e429a8c8c84fb09f44b446af8d5e25da36cc70d0e262672357c2eb12d10bee17d89468cdf1eac3d0874c84af194c12b465187ea0fec314cecd21023cc429b90ae8c2b0fdc1fc84f519f517ee4c3897105da255a2eac5d5134e1f344d445d58f8e1f244d145ad83ea07b40e845a1a15641f429a90b4828f051c2b44581831e48fa264c31909d912ee5b38344895f1bac294427d82fe16ac1dd80a904f904de3e68673026d128e83890a70a823c8208ac22302290e6631e839889370c641eb447f8636041a213c74f0fb11026391928287d31f4c3a843d98db20f6453783c517610f661db8a9c873300f41cc43158dae0c521ccc6f108010c5636d907285c31b6c68d42df8d460eb216acf6300d50b0e16182d3a16e150479742c3866e408a15cc57d0aa50aae31c8c7485530324062848684d744847c3425f872a240c15541a7881a069c205424d828a37fa125d1a3021d07e621384f520d1068635792a4830300b4251417d8d4216042444173896e3d3204ac095097612120afc6190c221a1a03ec5811d39003e2558fdd095a003c03e8eed1d4e15347fb407d894e3fb424e8fe5001e3bb42568ff708c246d42a686290c1e1844321824b1ff2118421f807d07de12743258ff31ff63d2c70b815f0dca0a0404d881b09363eb203ec00f094e1274256807d02e605f402b8fef01423ba20becee501423f820b9cfe71dce02862a68ea680af0f6425b840f0022004c3818438801f003c02b807d82fa028202bc49d094e015c009800f081e3f947ef83d91fd9003e02b800f006a129c24e81f90a8e3fec03e8f4b098a05cc0c084a31c290606325863307de01ec07786e51fca026c70b8fad00a608a469b407d9ff6003c0fc854707de015c009852d094e089405f8821104e22b447b81a1049a03bc372818100fa1074288424d9fd63d647fa41a187de192c7f9807d8c661b9464e8dc680af003c256824d01423fcc70b80570d2600d4253849d07e603bc12f8053034213140b98fe50c56192c3528ffb1f5a1b94114807d22310686007852d0341097e7ef8057093a0aa470b826b04bd0aa630786171fc6116c2078011087212dc7f2425f8c1e185c22d84c5081e3d1c0088251896e10e202bc057001e07e42a38ff280af385c2538fed00ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31346ba80d304aa326206fc501018231c40028ceb019e037c6b4885f08c2197c6dc40df819e0804638800519d618f46ba8c4d00a60a02060c20118e2001467582491b7222646be805301be03046b4863d09fa033c140c27b0fd5037e2ef85e51b2e27346cb800519d631c410082491b7208140f980df19b635a412ac5e10bca122c63942498bbe179443882810c621fac0678502840331c42f185e5087e08044438db8840310fc3a98899018222bc6be41fb88ca05be32c8688818308142ef81f30bca46bc61f400584aa1e04002816f04aa1e9c3da874d03f6030444541fb8f6a09543d3874d18e200140b782010f6a0d94141835f13fe0cb445f40c184021ed41988c42800b09543da820105120a341b080c10a5a17fc6d887af03f6105c6df888b19ee212c0968331067215346cf83ad1a3235246b487530dca0d241f38639000a2dfc1248a60882f05bc12a87b504020a2414683610f4e1d343a38586851309546dc850d0cee1ed412a87a70e9636e4133816f018214b42ff8db104020a240b0802f145e285420b841b1aa20cb41af8d1d144a03b41a48111189a1ff422586f71869106e1e083c313f21724521441784aa19dc1448161005e36e4133862d124e485c62642899b72137c13380c10a5a31e4316828918aa1b9c36b841a85130a246dc8c4d18f218b426f87b504aa1e9c3a58267018214b42f185e5061e0cb44648c5b0dca0f9c23b8bc1179e23fc20b90da851336e463c862d09be19dc3da82550f4e1d2c133816f018214b41008247044e0d842c3828911920fcc3728477083623f4355881e85131b9c1a48d1f21c211da0b7c255040207cc0bb40c184aa08040f9883511c203040b78ccf111636fc638802f11ea36e4316850d0512249c51d8d7d0a722d2c6cf48f584021ed447a832d06be34641b2828d19ee161c1a48a1905d2288247ac5e31b7e333c2f0833f1a921b1c6cf853907ce28a2060c8e1106a09542ff8db10402178c0f987b50bc2212c060833106720d7c0bb83651b3e34646a4828d19ee0d241f38b87170a14245c448e184aa1e9c3da874c906b09543c0c205040207cc0fd8d2c88c7025c313425584aa342c10287af03e607ec1998329075a3994157808f01b90956638878105220a2c67b82d91b72095441a87f710e219dc017820504ce177c0f985e51cca033c072846300e51e0619988e103e60cdc0fd81cd0f0123862f085e5228e40e46b484951b1d22ce31c844518e91e062ff8db10f5e1e9c2ef85e10f011d4e21f8899116635f2139c2730ea523262f185e118aa1b1c635475388a21d4c48b48c38cb210f245fc3e71a91222e102820103e607ec44548b398e211146b448af98e211246cb48a98cb61a2a44cc5e30bca0882125c03b0495224631d8e028a0727342818d96911734b46388161199d17fe2ff84991b1d21c602880531899217e6be845b1ad11b8600886e08bff17842f29147095a326226cc2130a6e23a412384d88b7316e42ff471b8e3638ba427c3b91b0120ce5bd84c18d0a1d3a093c127098120b637386330efa1a6438488fd106e212412f45cb852240e217bc325064e15ca175c4c30b960bdc17548258e421d3212bc1390276095a175c2eb12c905060a0817080bf017c658481b8f9a470a04dc09b0d4a0aca40bc0cd00511fb605580ad028109f61e7827c8fbb449c30791b1228e1db4048804319da02c48a285bf0d9e152c66040078002001c08847c59f3e381c2278f948c3b187432d865900c600a23e1c03f059911ce3b2878a88af1b2422b41db8f9611cc1b4871503b50b3604682cc8cc315248bc465d8b6e17f40f6924c84af20b412b45f78cba198200cc0190bed064e00c81928ed300643b444bf803212fa106c01904191ee600c91428f6f006490c471f80321c7a3d8c01923e51ea600c8a1c8f3b006445947958032222a3c7c0191ac11e3600c89b68bdb00642f64219803208623c4c01924fd1e0e00c926c8eff0064900475180323f6239dc01922a51cde00c912e8e6b0064867414180320502399c01921a100a600c80288c4f0064313471d846608bc1c180f08e0f1d943c444c9870613222b2c63d0ac9139e0a484e68e071f443e146ff87a22aa2378c94509851ba60478f4080af116c02b406980d2365236cc3df11c1164e2c98c848d8b397c6aa46b184162322357c37515ad19ee114867a8cbf0a04550461b8cbe1ee22eac71d203514de1b38a0688e71f2c6c242a18c3611cc29b82a109860bd44a945378baa0a861198231054237cc29b46518192439219ec38b067918866f8836f02c623422c0c59f113d0b063ea920685430a84160861b09860ba44bd42a1846208b430d858109860a841658f3885830b0411982310752063401142c18b020b0430d45818c42186c119823107860f1c2c0803d127d188630d84c305d22622136c03104d9186e4a984c305ea259230ac233045e0e1c078461380d234fa2fdc4991c7117a629685288bab0bb426145cb926e24bc17f892c8b03254c4c483bd12f514de4b28985076a25fa26bc5290c51130e4b7894f05fe25d2239c2cb045a08c44a542c1845a08c4160442b844625221fdc21d0b8a073a1fcc01900ca02b490c43138f92353a0b3c0191c81058e09c880710b2059c4dd8d5281771b9c22286530c7200cc1f68051044e0d2412b88351066) (ReplayFast.packedGroup 6 0x14924a5c5250a823e9215bce7b056e19dc5d98dc8928f0ce419a829c928b0c9c1d847498e921ca431348bf917e2f6a4a1c42d0ccd25066938dd8927f1dbc313493d9d4a376249cc0411a8124de20d893581fe45d2499c78703e524c61688e92925f399c24a8e6a925b0e940dd83d6924f249c496853d0a7e402a496d0090a82409a493cef91de214ec77b49118a8214fc83e48af9f620aec74944eb89d610e2393c72b0e4e189a3d4c769041a16323b6c60f25d1022604483408dd700840a946779e860aec740444199ea3182167c67720650b36307914880c7018c17342618eda098471084411c3d0986224844f2055018e73282610dd6018c1488241059e22bc48880db235e1bac150809b011e0abc3d48ffd0e8e0b3470f8887892a388a166c88706620b341fb48af859e24443758063036a1954167829112060cc48298ffd115e1d1a101c1f10406039202dc0e50406016a031c06304c1247653f83bb1741246e5a78367143d1ef625b914480c71ef416786eb0486018c5ae44e189c21d1a484c08f055e240c0c680b491af235c08948f59c1e3f542288fc2910b03ec06f47b799661eda030c28b04864b741ce8f4d00c2444c39687950d9a022c18d878e90bb091c053878f04ca0d640d647bd80c62d5a16ac39d10b506de75a885d1d45018e17382d50dd60a8412080631cca086c442884a8323046c3c440639cca0b3c47a8685036e0b543de8191054208643a3890908be018c48d8ffc92130b540db87bd0542086447a81910d0a1d1c10d82cf0dd60904072878909ce242448dc6b516a524263de8ffc837f2ddc7fe41b78dd6090416a87bd04ce064415081b7025a06fc198811b059e23d473289030f12253448489271406039448e845f1a8641647ed80bb208123d63de819105352386148846c8f7b1ef416789108f7b1bac19482d50f7a0982425cd351a511ef60478903031a0aba16ace6511c219fc375824111ea246c07084610f7a212c04d82d48f7b1bac3de809b003d246e3758241123642ec4884927857a382248ec2bd1f65246e47086eb048223d433f90bb0f7b1ef4231c3af0ede118a470c19111c20a6a483c85f0f560fa2470c2fd0dd60ca412088f5120e2384488c2bd1f6d242615e8f80920f0984481c08f07ee0aba47acdc31a69239e1f783f1207523861d487bd8f7a0bfc66c48c9a1ce007a45fcb8f06de28c20c8c1911cc922be4438e2883231bac05b819104c30b3c130484b9f6e0aec74d42d585a234c20c8c2e705aa1bac02080db059e0a2c4258a0309ba1d3c15e86b5115e09640c88fb6915f091c0538379129a023c3f082af0c2e1d42425c2d50dd60a2c06d804109ea091c05382a1106a09644258899a32a11a2419c87905d20dd4419487997a629fc2c98bd090971cb40a881ad0f0520d696e846889c30de417f883485ab1bac27082d501c1138681c8e3308cd0b563758041048e029c150828b0caa06d423685ff1406064416a874f09ba34344a6874710961b6c12d8e9109c233b443c87dc89c30104328888b035a088c2708375096122361f585cc9117090c28186270f561ecc353488782c23bfa130c2d11d3502de320828d0cb602dc0088260910b046c3c480dc8f7b1ef417688848f7b1ef453f488596a20eec52d48359a1e0bb441a4871848e029c06f8735082d217e3e9878a90971d1c1bc82ff05da39c45b2883586de2d223dec3c707762f648b68ba08f6b010485d44638542090c23147458f6a1d1453a47b587860f0454247af838606f406f478d8f1a0f0c1e08a8e8f4f00bc625478181b61e023c6cbc9078e29e2087c7f50ffe043a037c44b00dd0a2614483428f0300fc27e82cd00b11db681e8e25088a40ba3a9c04301611d461328417031a48aa3a6c72508d51d161e38bb68e771834132472586fe4b72376c0510c9a2232375c2cb0dd506463f0808f0c2e064415746eb859e3d72191c24904c90646150802904ca064419183f680c70f9410d80ad0156036439a80630f6e037a07cc0f9005115be399856e8ceb08342c5437996a6288c33a436186f20d8432b86868d5718ec680469b8ed21632344ca1b0b2d19de7148445208117fe1b2922a8bef15cc37945e588fa1db484a84cc87030e0490445e38faa47da02cc05d00b2037a24fc4d5093d178631c91a68bbf1504463915f06f5149629285df1e5614ec78545df8a5e14c478845259a9a3cca286c6850fc90e1e71992dd070e444a0f2c1e5153e2c620f2c6b5155d02ce65e81e50165140e1bf878c8a03121c24286a10b1513f606d8254847335c46fe405f8c6e08e2002c00500bd13ae00285f6895f0014257447b800a11ea049c0050125137e0028724891700142924477800a3afa0d6c0050359106e00286ea882f00147a943ad800a3d7a1b2c00519550afe0028cdc85130014376426d800a3a3212ac0050ea103fe00280fe849300148be4207800a1d12102c0050e75080600290ea83e700143de40df800a081a069c0050dd62b12060c00500be10e2044c31904c900c60e380b2800b08140f980df01ca030406f80d31ad2365c638800519d600c411285ff1b6213ac4428dbf1b3e18ec1f986e5094e32640218c471702363c2a68ccf01de34446a08d491a161a6c04488e7057e2084136881f0fb6107462640d39b2e0804638800519d60ff431e8465082a)) (q (ReplayFast.packedGroup 6 0x1da201c7891a410f9609c92c524d10e96840906f1e110e1e6f4844f1bd211248338f050a72418217fc70d187901860308e6485db0b2c14942e7928a0f5a0b8c65502e1018603082e685d303ec0f942b78f12467a059c7c70e81018e1d8876b127d018605983890166018c03082e906720a4c32d82b685d305d405942cb8cb6105a092c1250bd90af620d8552856f21dc10f87f311620a4c0ff8416822b1f0c15d40b38166432415b80b380c20454059868516ae0af43eb806119b6018c3dc918b08061f940e5922a857b0184059868516ae0454030868519b619f403186eb0f7203ec4df80db09f612f437492a7040e0e941d18293070e09b2059c11501661d1a137c7e11bbd02ce133806105960d8c14782bd016613e4279826e8167099c165836300c20a3c15e822300c6080c0da8655016645cc650878706fe3af417482ff05da13545ac42e980c60ecc699875f05d20f9215ec06b019e018433480630766164c07d89bf057a1f8495384cf09e60e946d0843f08be0aec687813319e237c491c830111a229740178073121e1fc437b8d4f0e7e1d0486a88230e221aac9258f368597018403182930cb60b2c21391af09f213dc5ab8f4d0f71109e1118247014e06d432a80b322e6105c0e587a30f0e126c1af42cb848e029c03589bf057a03643c082cb04710af64df809b0b263af432884b109a613a4351411580c2018c199828d065a109c34280f100c601043dd8253065a0ccc337929907620af43eb811523160aec0e58834857b018c02087bb065a094c199866f07621d1c19c82bd25322d5c2c984e3101e0aec41a83d50d6a1d1c69c875e906b317c91583d702a620ce3909282884f018c030864100821eec1968333084e01ac498835b06ba1cd43d5872701221a9a3ddc08f1cd24a9a15bc06306660adc3a347b9859637123d4c76b0ede00623c9c6591e911d2e32a856a8e0f047c01446eb85962ab2060c0fb018113763d584dc856f0ce415b44c3865a0d6a213c4c305da109a351c2e916d9164e4e182ff05da2d82270c0ab0f710b2635182c889bb1a9c393442789860ba44c243e98ee22fca1f2c4d916990e9e0d680b485fb006c37542d1a2260e72164c3a7056109be3f089be84db001421d419b84da11a2054c2bb035a066a030c0a904de131403042b785a224f2030c2e705920182137c06101522d5c1738063121a0dfc14d911304b2096c21d885a80c302a413784c505fa018469a82e7052e02a45ab92dd056e0ab404d829d071601ac26682ee84df0b9c0548b5704de109c03141cf8436073a137c3e9052d0186054826f098a018c137804104a613741f2826f01522d5c17e82e700c6018415d815110b60e74691406189ba09bc0548b5705ce110c1bf80610535137613780a9098a018c13782e701522d5c213c3e91a4509be1738297053a02a45ab837f25ba216c137879287d34b7442d426f8fc2010c307840e8377092420b40a985fa06ec07084f505ce34d43ac80a900c624344a383e91a42086c0e780c7018a37e4116824106661e3c14d810719ae20d4748825b04de222a1f4c06305ce251c48682fd0376038427a84f9099e34d43ac80a907d20dfc889829d053647e41af9195048609043a387a30f560ec41eb87bb0e0e0b9c03183b3084e21e441982e91b422de21f4c06305ce251c17e81bb01521d2c8fc874f09c222ba0ddc2e70e960a6c12380a7037624ac020822d013e0bf403183b3178e0f544a382432456317c05a809107d2255c12d84dd099e13e427a80db237621743a386770f52109c49682e916f237045bd44dd85ce24ac0dd874b05360fa4031890d222601041ea80b5178e022c7ba442780c60ecc17f82ed084e12c45b0859316bd0fa603181bb07aa48ac173892b0e960a6c05482650cc60fa441a8a0309ba24c241ac2e70e9620d414d474b80c60ccc495442785fe0bb452d41bb9256010411682fd05ce018c48683330536091c053874b043602ac0dd8de5084e444c39a9195057611aa213c06305ce0bf449583330e960a6c0dd8247014e086c02c80ab0f1e37941e781cb25ba186c20b86170cc6121c23584f901b203fc2c48773084e07ca3a5c2e700c624ac199894702ea1d2a06ac71501a91d2e03183d705ce2434054892b0082370c1d887a10ede0ccc3d5874b0536090c116876b0c4e096c498c4e1057b0af47d8492d80c60ecc6298d0e925702a44df4785852e0a741bf88348cef1e1449942ad9b0607bc33b40a985fa0b9c49680e109ea13e42678759055a018c1d983d107aa24344a390c90486090419982af0562414c14d801b0c2e1d1c6c182651256444c3d1919508d2104c38380a8925b0ab4031808f07a20aba15dc0db01b2037a156c2e705763de44a782e705160aec12c825b05fa018c49680e109f2133c3ac83e5013608c41d9890d128e090c748892b20a6189c3d5874712b20f5c156878f16e602a64988833127a0bfc17680a914b5256669083cf2195253e03182e705764324496c08f055e0b240208e6885930dfc14e42bb85ce018c16482e70576018c4a390c905160bf43ac90530e9e138449846779e6a185c20b42bb85ce018c15d82c99a460a5a15dc7e10c2e018c49692b505fa099402e85fe856f0adc16482bb0cee253c2258df692af1c8c1c183e892a31f4c1d6494f9cf20aec79e494d8a7a) (ReplayFast.packedGroup 6 0x86c0e846bf845e21c2139c64d04e506561e881948d7b1af435f881e8f3b226414d47278cfe189a0c7c18f0c2245e2316c91b16c916d62c390168b3f167c529456596522b9c6308b2c81a7034c2a943c795de285475d8b3e84eb0f1c80e40bb84ea02ea0fdc1fb08d91576393879c885b16d42ae4403885a159a0c7c79f031e100a298c5310aca3db43168f6a86230c447bb48919c2e0afe7ee84451fbd07c63ea85e30eca07c415f455d8b3e30ca087c415021d0c4e06c9258827f03ec49a410f8e2a04fc2ae8c63062501d60878074911b105c14b44b18962254a42bc5c50aad047669a811d1a51205e5c18b8f076e298a362c6c509d22f823d2c88d0a5d1d2637a8fb48e4b1c94719469b9da23bec7808de710ae3b22201d1790f3e186434d412b9b4227cc53d8c7d1501047608e812b08051bce3c491e487333c241cc8ec28c77032c40b4311873241c211fc3110c7608fc94b88908c6303f426f41c18f4a199a0dcc1c10372037a2d0c3430bee18a2298c5650c7618c4842452f8b4214bc29d85308a5f14bc84046ef8f461d221d5c5730de60eac1d486ef1d0d1ece0088c7a8e931eac3d9874893430cac2fb85248f431e842fe45318a6241da2fbc5f725751a863509126933f0a640ec47f1959a3a3c58243c7a00a14d480a43c38fe20f0c5ea83c714f90f0e1e183c11535130e39b878a886f0f5c19783e8886b0fa404d8c8a829b05342614397886a10dc30b83968ebf443474947458e8a1d7a4cecae50b2e2c6c4748b02933701842c3499984ce07624cbca11161a0d9c575414f9ee6282a066c14f0199188610a862088671c5461e40cd819a10ca4cac29b03b119e6317867890132c1456688091615263e19f80fd0f1d24fe4c784a9127d264e0208e509323170c3c8498fa0121264801498d835a02ba4c5c4c5200d220e31a88830801104631f841092d725ac73e900493132bb43598af0930f07bc89f42858cb209b213dc2851cb109e613d8279050609ea409ce4d1eee35cc7cf44538cde0eb2226c81308a639642268e3688a7114c227907e930b0ffc4ac49838e4e0d72003c00700e1260642f87ab250525fe1008fb48e0f04bc383497589ea194213cc2791bf924be32c868a925b122c314491d81da03bc7f948cb919625d45e483bf1739232e4ba83c5076e2ea23ddcb410f762c3203fcfdd20ee41ac03f8fc28f1b1e345978b07078a293a37ac0fb040113763d984dc89a700ec8d2410189a62c8a07ec0fd020114ce66c891d1c95149649685250a7e14ca34ec18f0b7e073a2a7c92f093a12ac783416999c6187c0b4447d8dea154c30f847d0a55081e34e86a1040e153a15cc2b90aad0e161c288ca8adb15a42b685470f46462a3afc75f160525f603c84069197232c0f947838e461e0a4bdc6170c1e1a2a24dc34509360d02169c2d320fd25e62968a0292ef101c03c92d88a5f14bc857497594d62a3c1dc8a7892e70d541a047b18e4e1ec23fcc5570aa616dc29544fd81b213f23e0c7c10ff1177e01d85de92e3150476047958e5a1e52186c06106190c2e030830a8d9b084487845e58d9a17921c0c145070116e63ea85b8891315f42a3860f0912008430885288493091c12447f986de1fe2042c229010904de27781368f0742c43c143b1a0020ec2499c9330b5e2a6a4b7d25112662a323f9c7f316211ee63dc8b0886e30dc44fd496b89423b1a4b4cedd0a823f5a4acd07d210214fc7864945a0663f0c840882d1fb924f64a2893c92a7154c2ab85bf0a55253e827902f0a823bf24a6d0051de6150480e4735a1f2216a2e9c35f21621cd22c6c58f0b1a151c2e9481d903a1ae2299c533129a41ea22bc841113a115c907829f08de1a9a4a2c4a5128919862c786610d351ec685887b09297163c2a3869a928f336c262829c9107220c35c4945a00a12a480c49439eaa0e64803493f892a404a49ed00909424062080c10101bd24ee15087888547014432682a2926716c42da8c1e8cbf415c7ae8e290cbe4102498c4bd03e524b67d2894b20f21492257c0ff095d24ae49d896b06ea254a489d1df0fc924365088b3f06ea2c32457ce4f02c23c8a3a4c74903e521e65718c61162121de6308ae28e9b0a3c3a644d195de2c6c56e8b2509a22cd242eca111412285c6fd89f08fe31fc4586483f895a3a6a04cc099090920d605580ad00511cfe1848b288e2320d438883090e7d20d63888d810e7d1d1e2cb874684f7387413d8f5490470efc5794195863206523f9ca57078a2d1a2aac3b70aa916a62d48a168fe33a7c5a047bb87722bea3dcca51078a2cda3b5c11b025200a23afcb1d078a292a1fcc5410a7240c21bbc3f914110dce02180b886e30dcc588837114290dce1b983771411092605382488e8f2c0c6d08b16804f0fc4013473f9682284459f8b291226294a388cb0d162228245898e99160d0fe60868a488613168c184420d841a16220e8c2a107f20742376c31907ed1bae18c83a889a3134425a45178a2e189c39489428963080407f855287630f5c18c83b084ef09dc376444987ae0c9c1f443bd889212c453283bd15051ba602980511f191aae30f84bc88e711cc2e946a3865a0fa22f6c2b1055e183c8834593a4120e9a2b1c5630aa512f632b872e89630ed41e18a7288930f041e383bb1749109e32190f882a71c840a94077907e))) (q (q (ReplayFast.packedGroup 6 0x1f6410c80ab044e138439980cd196610bc27d4227926e18a210cc061078605dc2d2870315ea043449241718f2237cc05c821909f2171c0b8421981720aec09981dd024a036c06c84cf043202ac2e08733125908660bb8af514d9071606d80cf024a071404782af120607d40c683a6838b1a6c4dd85411f2238b47dd82a320b507062ab87af0e6612c20bbc0610b66292208ec061017728ac58c407980c208643218049017608b4199811d01c21d6469a828b06c60dfc1c5832903ba09540e287f300f2131403084cf09f2116c1e185510a0e31f43dc84bf02da3acc8598e570302423a03cc0610c860124267822d04ce033c2c88547081e041c21f84f909ea116c2e78cb3038201e43c790e707b2205c807870f00f605dc113891d172a05d20e2c061099e01fc3c885c30b7a093c2c8840f041e29b45388e4b09ea1f240e285ee84ab190c024822d023a038469a825504c620fc82a4263819e103c27c84f508b6070487389c084ab018426787910b86498409141c18b9e151c3cf858d03821eac2c7421f90462c4a10cc28b017608b4199811d1a6a0ca400f809b0752018406782f1138207fe36b8e4a83bb018403f87e2838b06e40dfc463119906e603082f5148a0edc56541779c863e6c84882a31f9105d61f780530fbd04ae0958a52817734d405d83331a5102ee145836306fe0e2c19983290175059e42d8597092d02ee0708a030eb234d40b38177044613e406e80bb02e905de50182c710e249520baca031a6a033c03083a901aa23744d588cb14e20f6433982c282cf1d6469a80e1049e059c11184f9012605c20b3cd35049e059c3c8417180c2033c4e0868914e22be4725867305a5059e0b38977003d059e2e680cf00c2007c4e0857d0c522be20a0c06106ee0bd4502810d148904960308666824701fc5098b3d16863704587411588e6173203fc07f024604540ff8dee822f14ec7914115822e01fc08a8125054207140ba4125822a01fc08b80ad043e1fb42c9411580fe045c05580ad043e0e2408a82a10246050208ac07f022e045405580ad043e07140a0838d0a3d0486080891a822f045403f86c101c234843ac80c5018e39542088121022e04643bf862305523a8208ac07f022a048c0924143836a223208ac26300fe02ac056821f022a048c1c486ab0542050208ac26300fe02ac056811502461bc40b34119839224ec0dc411580fe214c14e8219008a045c08a8119028620d208ac07f022e048408a81198de6269203fc11900fe0ad208cc171054201fc0708177007e046415b4171843e01fc19a817082ef01fc092c21f02e102ee79a82df012501fe07d8449043e22c489881bf00fe117c142407f843e11240bb81d9028a22c417680bb04c611240ec885302ea087c40286c1130e04940488255037e104489888b1051a090c198833903ba0c4c03f44639182213a03fc3a902be24d439f89ad00c22be41ff807e862726042ea8ab50cfa19842e841dd8626077450040bb8892076410f8177028a22c4176844903b206fc33f84f904c6214c0ba821f100a1b044c381250122095420881091162133c14683310672118c39f8a6d00c22be472585a31562234445b80bb0a0e1e9205dc5450a8612548088f9d210e39246c480bb1fc91cfe82c90411c52350c7ed8ffd206602ec7c7441188c2104216ac5970e8a1d9c3ea878a837f11240ec821f02ee051489888b102ea1b0414d829d06620ce496e874f03b20a74501846905aa26b40df8bb517e22c6a16ac46905a90c26184873e8d570cd43788140897b18dc4d143858d560e1220dc7870cee106c25e473ba2b6102c39d829685db0bb414e45b3a0be29522d2c5b30b4e169452c466795a62caa06acb1515ca2c0c58d8a4b01aa2c722d9cb410b66294a2c7c58f0f5a199a4e5cb05149a0edc57b41db95d62c3459f81db162e272659e8673167d270e31a862b0c6642124e0cfb71c523e3c151905685ab0b5414d49bba06e387c7c582a31f6526de226929d10e926d607d83a6935b165c8bb8744935741fc47a8e3705463e524d4c29709e61f824d3c35b06be198c8d64583a1523f447f8882d209902662c180988de708b437949a5852e08bc37947e78c721f9a122c24501c1098e10f844904c525be4b7867317822e345e784b516c9268e31586331efd167e2cf8b38931b3ae424e90a092df2efc5b18b8b096a2f32122c24501b9127e7ea90b7105a3fe2224c38903b10b9e17384491d39040624f81011679254e36b8fa0909f2bcc5828cf91615205e1e18a7118c2205c571884f15c125164a284950c6a134c78c494b895239722fdc5fb1c61226625484951e3516be14788988b5316a45084309861216bc5a045658aca283a2c4c5010b1124ce22485ce92372c1c6d08b288cf30fb41f7905c8c5f092413241c18f460702139c62f04e516768598fa720fa395c47d867882db10b454c8a9b0b3a2a5a0b5c16d007e05ac091898c850f38a41439056911705fc1d0487192de4944499466783e6199c3b4464da0ae19347c746e191861192151c271054517fe2ff86e084e700cc13946c59cbe1b12216c5ab08591e0e1c18782905b0b1441644038e52100a156c1f7055903e611980f88f0308b4445416386de058a330c7690cc102a606d80a88ea3360c3c043e387c61d423cfc76912950a8e36b82a283a3) (ReplayFast.packedGroup 6 0x178c0718483003d048e07084cf0eb22f1c1e883d5076619a403f863f08c21a1c0af85ed22b6050c32b8df9002a19dc3c985510a0e14ac0f8820f0256267416185ab1b0223ec56640e7807a0a3c0698bc707a20f541c5837f0522099c1b1809f03fe039c913812318be0ecc0bb81dd00c210fc04f82c90202022c0fc865124c611f456a812482470ecc03081dd02ee082c08e8123056e06c2091c2231b321d5c09240e786c600f4148828f0716034c0ff8bc707a20f5462f809f06fe0ecc13384cf01b6092421f84f908be098c03f806103ba05dc091812515aa043407382571e25098e2ab85530b7a19dc20d85630151092626783d107aa0ecc0af806103ba05dc105824903620472124c9490bc6135c09241b1858616ac43e81b083ff336c31f81fe838b18a4092406b80d607120ffc43f019e118422e8043082619544098061178e41a4080822313de0e9a0e6c385224d07162ab8553057a173c2bf8515126105c611180c909ee03920a1c63f081d04760e28b1a81a700f41c5837f0cd20ecc03081711566084c13188e91311019603081dd09a22acc35784d915d100f6069803d06fe07fc19381cd049201943c88143089a11b408e41438b92086c85e860d0285092606980e1039a034c5e381ff064e0dfc3c8922b18be464c3c587a3049211ac2368ced06e6010c32880b5011e0ebc95d83250c321d2c21e4249839a07fc193837f007a034c913838b00fe018414b82471456092459e8b4314262bb415b86208593128c18842b580c201fc52a8a57148e27c42208a5280a33b2c6f480511c761fac6f44065843601920e6c03d01a60a5c392874d0569019603281cc858f135459342c393922bac59f88e916190ade27184e516790ad622381e483ff00f406983430caa06d407085ff00c2038414b837f04ca1c94306824707660e2c03f874d21f2110c0ff42af8a8e104a156c89b0fd613c2142c7d523261e2a139cad916422ce42cf889f15f5098e56e81db96220bd45a1417180fe4972069c03d052e1c941c5837f01a6036c06c803d052e091c0308171068603f413982850686018406d8297099e099c13190f9087e076a142c46910b60922139c0db01b20d0c07e8061052e13e413190f910b620e2131c60d0c220f8c1924171899e00f414b824704c60dfc1c5836307660504133817084c70ecc030838b06fe034c06d803d052e091c03f84f903fe1cd43068645157e105a0ffcb1b15ca2c0c29b8a0a81a700f414b80cf1a6a034c030837f03fe088c27c84f701ba016420b8f4d018a185c243865f003e13fc39d877d1292095656f8b1305ea2d12121d035161d07fe01e80d303fe090a124c07f15ca2c6c58b8a0b08822c62121c07f06c6133c14b82471a6a34a4030837f071605041138e450e4a077412284fb03de133404d8a1b14e214cc53681b910ed089e42e87f30786318452388d515c507fe01e80d307160dfc14b8267087e0184267872503b7033c0ee80cd039f2bb45a186211679050603f80610282048a0b8c43f019e0184066812281a70e2c1bf83b31a6a00f414b872501a6088c20b81cf07a2077411180dd0c2e0aa414b82ad1bf213dc27c8759048e133c7a484d103ca05c464741cf9a6a0a5c111841703b6073c2dd83d50be61dcc0dd41db844634d414b84170cc6186c1eb87d50cee462a0e2cae509b22c0a0b8c96f0ce614dc57640d3807a0a5c193838b06fe099c06983cf07a201841d98247099e0d8c03f817103b621746d0887882e30ecc26781230fb234d427a81c50592026c34f8323049207cc00d82b30c3e1cbc8f685cf02e107161d981231a6a0fa449982e702e305b436b898c81a70ecc12384cf06c601fc6b68df90246034c0a0c1db1b422c445718a0910862c0a069c7251ada37e41d984cf01a6048a073c20f028216c41e383e5101a2baa069c43f019e03363878dab0dae2b1c05dc053212101e64e5807914d20ed453b407987760f045cd40738b56167a01ec07900820a2c116833307160ca401e81b50caa01cc06680bb0d9e0d942a38107106902ee5e3852d036a0fdc481865519da194403083a7044604042c181ff0175033629681b51206195403080cd033a086c3678365194216fc41a914701d211344a240cd8a5a06d41fb8903178e018432a83a7016a088c048808b0202391c2c180bb1c960c54139895281770184170812280e7280c01e806111c2113405d403d8652090c1c5837f066601e4020828b045a099c1b180cd01a62424207845b09ea13e406d80d9099e1f74207843f019e01840ee80e7007a056493189c100e61b3c2d687b680e7067429685c90a8e1eec0678703060246a448e8a5d005e044c4dc807282b302ac27087331965039e0ee8bc700c2027c03f8177016a0e9c107808d05fa0ea428b84bf0d4e1d8c21680e70e0617bc46688cf11b2227489a887b1012320c2af82f91601034e484815910ae155c0558bc701b603642e485bf0f5e1f6439980d282b301840bb80b5011a0ea40ac8a711c9606e43e38acd15c62bcc3618715077e2c4c3c885c30b7a29b41ee8b0a82b3033c4e040cd80f20ca4199804112120d8c116807900820ccc1c5832914060a2c0e280db01b22f1c09281dd02e2033427c8227071e18a425785f312b212a44c281590b39089e0bb875705a903360ee8125178e036c06c84cf013e)) (q (ReplayFast.packedGroup 6 0x79607d800883a7080c00441d18dde159a0e7c5410bc1073614688a88363054496e419188c213120c7c57d080d06268408451216d05e667e8395107a21b41e6416785421f4c33e86810985058e0148259064905660fb81890c39054e44c8f0f09323c1a0a0cee7092a3b8a095c0f50575019607d806482530a740ec4123875a054a090c1c712fd047e37380ed11ad00664a887610ec600644ab411d9a26136c4518268823313040ec41158dc211b2087c10f05ea0972087c07f09962bb2082c7210add03f609281dd021a05da071c26f17310356062925481a72c145818acd15c612d458440cd8cd61c12062c4a91e75024e32c845f04a101e62db85150cba17f43d588a080eb00bc03a406b8eb2024a032c1d900130e2c00440518f92058a01ec0470285002601e8051001234d43ac833500160a841bf80e1066e03f411184f901be13cc06280c705521c1c39d801e80130144070803d066a014469a87590012002e10d81d3023604a408c4009807a0cdc14b824700a20cd40308d35099e0cac1bf810904ce0d8c03f8065087e13e427a806b0dfa1ecc2b282b50b620f1c0698791049e1734066853100120fac9738486801333c403f820f019e326c2be802b092e0ab42788307113608dc03c8a6d0a6600240058053009e1be441086bd19a1033621f80cf08b60334299865e81a7089c388406b89ea1d6419b8297066a01ac3c888190a9a15242b585ae80d70cdc19a806106fe0a5c1238363021e13e4267807f019e116c113865e80cb00f419b8297048e014419a80611a6a133c195837f02120d8c03f806b1d4e034c3c8824f0b2203540a0874700ca0f1a06ac0e305823d34969816681a7018414b824701aa034c0718f4d10b5034e03f8227028101ae69a82a100fe047c097878901ba088c0a089ad044e1e44127854d14e20196552853280b30184080405180b200f419b837f00a20a8401f80650446086c05a808f012226fc0358101178e1942032c03f0caa03940c883a680b3019406d80d9007a0dfc02882a1007e016414791af01a61a0c33f845f09ea041405581c7025a05643c887d9039a04940c7852e820b014403280fd00b1034e147833703e226a42c889bf0f2203f4096830880b3019401e80d901b6080419b837f00a20a8401f807f052e1f0c15d8059005220d423d86fd0122034c082810f8e4a11a2082c54b08060992069c4fb25ba0f6c2664065807a0cdc195837f00a2019427c815f235e1f0c15d82a1007e034c05581c7025a1ccc8bc852f0249034e03291af09f205c406c80db040200fc03f8131245613f43f28949137e0472032c7c309f205c406c80db04020a8401f807f019e0a5c02c8f4d0ea200a441a89bf0dfa14b44a481e50cbe090c3f98673093d014619a803d871600f402880e101a6212c03280fd899e0a441bf806a80cb00f4069805101c21d6469a822309f2037c27980c70552038427c80e30fca0a441b1837f01c6038427c87591096007c8ad899102ee0774030866922b615b4268806505aa090c3dc87c71aba2c143388b2680d7018407381770b5606c40354051824600f407e867f0d06034c15082910cd20d8c1bf80510f22391426185910f7e041403080e700d6040427481f920d22ccc5a1810f15d90416267806b80c2039c0ee8215025617ba028c03d05220a3c06980fd02460dfc1b182670d0619fc09081d102f219540da85ff0fb20d0c21f82a10cd2033c0308bc70512039c0ee862703e601ac0ce821b106a37940748105020201441cc81cf09a6319c7b2406b86fe01ac08a41f383ba2f1c3678c5f02ee137c2d5876f03e60bfc2af41d1887e11740678061178e41a408088128243027c33484cf235e036406d87d906860a840308bc7051218c407381dd0c4e1dbc0f981cf0e1a04842c88c3d105d0486073870303ba155c17d812104320492091c03d01a603f411184f923be1a0c150828f0522099c09180ad03a220d42e2841302f20d0c08281fe8247034c01e80fd0d0619fc124822309f219541478291074e010c091424985421f54261412382ee05e427c81b502e210fc133837f068607fc95d8f6924161a9403080cf0246204c12184d5058e0f1458241ff887e033c02885530249048e409848f208903f601e84f301fa048c2c880d3051e0a440f881b50caa1f84148834306fe057c0ff80c90f5e317c19282f71436173a0ffc4f3052226fc14786c5224e31220f8c37f099e26a44df81dd01ce08542f5812b825623420d8ccf102c71f345a1412b839e20bc0b18ac881fb00f466d8291024605e40b8822301a60a841478267019e0dfc1a180fd036a195448985ff025620d42e28105024a01441c383ff074904ae14884f30fc226fc62f8285025503f601e84f30fc200f466d812301a60dfc14883430446036407e82850be626fc0958aa30b420492095ccdb02e248ac3f2811d83ba04746af8242823b0b3c08e4123807a13cc0698cdb05220dfc3f083430aae26840924121824a07740bb810d114a039e0308b0d112a2cf2069c03d051e0a44334836306fe0e2c06983d5178e0f4407380e1099e048c09584f909ea01840ee8177076606c4090810d0e8506c61d985570b2216f433b82730e1a360461e8b1082570ecc334836300fe13cc1588df90256083c4ce81dd02ee0b0c2d58d8115c610cc588412b8446) (ReplayFast.packedGroup 6 0x1814051413986520ccc7ed400f8c860124207843f06523fec7ef800f0c963a2c0588fad00c21b5c051869911e23d8205ec329017a3fdc19484a51fd902f605e83291fda0ca47fd863300120ccc7ed8fdd1ff21df4024864314060abc36a852d1fe6371c36889011d1644940588fad00c22af205ec32909423fb2040c041228e02440b880ae809f177c155820b109234940bf8d1f0dce03b4115854100760fb405e839f0d32207c02781530c921b62027c04f01021f6a05ec71507be04e4076822b00760fb4432886710c6216448781e911c6149c11d80bd0c921b4c34a82e30d9507c62bd8d2483a70a2c8664193851640e20b5c0d7137905a624f905682bb429c7e78fed105a412a0abc3f91745054e3008915047505064ac89110a7a42d208bcfdd210241ac02a8fc282070b147e140e99c5a387c2ef8e12819b1f9c1bd40a787160762041c29103b1002600484ab0199002608183370012399c79880e90652398c04180a71cc1040e19b81031e1a0cdc79880e901063b74053c0a706660ca44bb41038652003a053c3370012029c2a740cd866e002473740a780120cdc79880e90efa01840b486e7014e1a5c798848f140614b4098849d1cda1b5c0c88eb4814f0cdc78c408392f220b2004c3371e6203a43be80610652020c08180090c86335c85e80b10a5a029c08b8ee71dd61a5c3728130801305540418041066e3cc4074877d00c218cc194800d028208ac37380cd011e24e495a80b1016a0024307819d25d20e4c7a783cd155625b45a288690d5219b2066c6e70efa18cc0ab8f071da63efc1ca81530cf623bc47e80cd1ec1055e24a8ed70d32054c47786d71ec1054e41b884902a50556148914a82a71b9c12f410381060cdc79880e90652054c3218a030a5a02c408141178efa1b9c41681310d2e3b5a081ceed105a3b72058c939256a00248a440a78dae1b6c053882d1dd246bc77740a79db246bc7704083866e3cc4074877d06660ca40aa8a0301ee05a404180a70f22057429283ab02061b6c0584103822e3c22058cbb1072a055a053c083014e0244020810303a602c2081c2cd2591037e02091b6814f0ca419980f7010605a40aa8a03066e3cc4074877d00c2029c34c882d072a037c78f84a11e15037e7988633060631dc36d92b91099029e5018ed309423b62041c3371e6205a4373822b06520ccc07b8155140611bc074877d0c660d8c0b58591010620b43848ed3195223f41f68849115a03fc76d8c770bf2297c94d8571249e451c88b88c5096e1a4c42c8ed5103e194c93b4083866e0ccc19480f7032625a419b8f31032614d4048833301d2055419480f702d205ac37380410efa18cc1168699072a07c4964857d0c3e451c04a85230a52020c25b87331986040c06f80a70ca632da0f8c3371e4d064e19b833301d2055419480f702d205ac5018d6503fd05ae5018f310efa1e440ae8525075605ac7878ed3072a168c2d88599175e29cc1c78bac82d714ec796415d905a055e76f84a91da5055629680e900c20cdc7988333065203dc0ab8169105a05546548ee10db60a44103815d1db105a619b83291dd9057688b91af0571055e194833301ee0cdc79880e900c21b5c77681558a5a0244020877d0c6608b4373882d0e1204c447e869321c622b488b91270ae2297c76d857d0b0a146c28e8edf005212a4252804d1da63b6432190f908b6064c21f92e51da904c6319881d0e11042e3a98009207103de352897d25d103a619b83331dfd021e3849199122d020e11583ed0c161b7c47b80e90bd207c2037ce1f058a382a01cc02f00dd005624485470826004c00a8168801b427424e8eb5213a125483f909d091e00348524027811e448a00ec0f71f690036131804304ba03ec85b800d1e5e153405081c7087e116c07b8e59212204c4029815500fe4a1c0b59022801b09741318061216e010c11a8225213a0fc401c88f3104220a441390e310021fdc47b8027215a151c15791fd0c4a183421f845b1cb24244029800d01061f6c23a8c45083e3ea42ac917506d606bc00e8ff906960d1c13240839cb2424401c8235021606bc632400d84ba18dc848805304fe408c85690e3007236cc6db8225213a0fc400687db01d203b48ba85291ff2156466f832508460bdc1d186051242415a006c053001a020c23a8087114e107c210815d02ae1c5c8a887ee804f097484e82570a7211e437280ef007208941f888f3004e208432388ad0fb614440268559083a424422d843a84c7427424c90b284bb427424c90b3213a125412e907e80ab03b4373805484bb427424790a51cb209742a68a031ef5097684e8f2f04ba190c7bd425d893a3ad47bd90f908b6424402182af21f210fc209852d215a014c01783f101de42dc12e90e3115a10a423c84710fb6181c210425d81de00bc3fd88fd02220db40b090570666408a095c1611f3103de07b812b0721095e31986e50a7220c421442038e3a080a128c0fb09f908663ea82188197032c762424f87e219e2124c98f068908de1208780844f018441c42198eca2712101c7230a050806341872683ff14b431480ffa59215f430f80950a52330c07f41cd8c820732039c07302ed002e4258d350eb2002a0fcd197252906660218e50832f10fc230852d00c209e44a141638332065c0b141f380120a720f8c6390e11)))) (q (q (q (ReplayFast.packedGroup 6 0xff4026804f828203ec0278495213d013e1fe804f03fe12ac75b404f8942429a026c635005e03b42698401033a069443f8881216e3adc42490d90f6a3f5c1ca8153062d001e19990590666013400384ab206501362e586430092103c00380010666013422d905703024102026c3332096129c003c3330012003c0378007032200040268055021a01c40aa8c871d2a3a5c222804e80e31904148865908be1a2a026c06f000e06441488055033a18cc0078009000200bc0768333066e0334074804d0cb2117c040404d9092347c1a381910c8200bc076822b015e01c402640e981da1cc491781f9022101c601780710fea48bc66340cd8ff648bc08840af9d2a22cc74b404d80820132038c0cf21061a3c374843f00e101360578deb00f60244697824f0dd21f6a003c0070666412a003c00101ae0ccc004800f000201540378613000e043402685cb01d50136227804e800f0ccc004800f01da000403782910c8218cc0178337000e013432c922f0222200448292950e6207ec040404d800e09841559032800f190401780ed0092103c501845d087e14b408880070ffa214437b8d1f00e20d1c0268d2f0dd101be066806f140614b402a819d06660ca474d87b502d20ccc000904b1f6e035c0c982a31f1d03360378055033a0ccc74d87b51f6e190c024840f08b610fc319800f0dce002400083330652033449188ff21b2415c82082872509033634c829f0c860124207845b140614b421f813d02d218cc373822b0216352a037c333066e48bc007800900020ccc07588dd1a8e013e31986e7005e03340e789fd0ef21ddc43f804f1101015619980550d3203a403784c5206501be02a869901d218cc0078009000200bc19980f700de047a07bc0550d3204e407b846b0c661dec236800f0dce0024000802f01da08ac1998a030a5a455408983470ff6074c326881f07e6415466b905081ef172c07b413d87de0fcc4739043002a40fa09cc0550d3203a41998139052206448a58e94827301540048001005e003c076833301ee0124321840f1406116c29681130ff604e41f7904082731a6431986e70456207c085d0410c96415a07bc0550d3203a4075c333206503a6319800f0dce0024000822b06660fb42a088c70bbe1fec400843f08a2207c4828647252a1cc482b80818522486a02ac00f0dce0024000802f06660d8c04085410bbe455422283df092a01543098cff1a7a4b2c69d408180120004017800f01da020408987fb109234941c983331f6e021c74d4081866601be2968a032065015631986e7005e08ac1f6854112e2231c2ef91550ef21ddc3fd87ff1002114435688490c1624146928719252a237c3a0864f12162154430834e80030ccc1948001098a015470f806f0956373407b888680df0ccc02a8e090d3200042628e1f1c5a002400784a91c5618cc19484a1095612547128dcd1c4601040378e27236e38b470f854107da1b9c62c822b033a070c0de80e9118e1fec456881f2536191c2ac841904da3882037c04100aa0ccc00084c51c3e12a47158c59066e08b40e091b680ab0cdc1998009001e00040758e5b098a18cc3be80550a8225c44168035033a372c0208495236e383202ac77d0dce03b4705806f105a0e5402a852d0a7e37a442281f11c6238e42be8dcf033a02042e640eb80021314004800f06660cdc075810b0efa04f44b8813903aa05da09ec19d0f6a06aa085c94b1c7903ae72d8001098a003c00486e70c661df407588fd0e12150471b40eb800213140078009109222b46928393010e03ac6e786d1027a38d2075c4ab092a374c203818f0ae210a46eb4001866638a421f800f00120ccc19b80eb1cb61b9c319877d0076042c0008dcf034a0b5c01a81790a7e382c71c813d831e226a000c77d0c661b9c21f8a0319ae14b40d5882d0e1200d408f88fd1b96376c00084a50932438c6ea8dd308c2116c8738ddd25da3742085c009087e396c00786e70efa00ec0758333021606740d487b5027a280c66b852d105a384201dc03b0a82033209ec7b51c1601bc02a80df1c61042e72d877d01d610fc00780090666177c0858d65027204f4705806f02df0e540f8413d808208b40aa80b1011e1ed430780b903863cd40cd4139801e002419983291c7214fc4168e0b01ee17ea085ce5b001e03ac3218a0319ae02c4296882d1c22314424c8e0d0122042a075c00f0012396c72985390da20db44168dd911fa383c42480b1011e3494307813c806b00d40d2811e810f1db4058400f8652385c1948087001e0a44320843f098a24bc15f4087801e172c0434007805e20043fb8006810f021c1948fdc817b014c329827110e5021e19483331fb600241948ffb0a8200bc319840110fe021c871800f05221df40668605017a4a8c255914b1d1102f600483291ff61df43858731001e1904148816e810f0ca4004800f0522021c09c81a522963a2a043c009005e003c33483291ff60ccc1b18fdb0c66150426980eb049610044448803220a21bc3be870b019a1c4c93986090dc622ec45c8863121602cc3a088830f960b141d083ca801f0ca470b80870c86012420780bd08b60ca409c800f1ff1021e1948ff90652021c70b41c1838602442be92c901fe025430f81c0810f0ca47ee845106523fec0048541005e18cc200888121b204e43be808702a7) (ReplayFast.packedGroup 6 0x2b403480c700f2050c3f28061006901e640880c700d201e421c866503b2028e14b8001053501e603c91fd0b923d5a03cc443044d01b68e08623045a0a8489381cb1cee038c4af896124f22572034c21b00d100de10d803700d303240724037a3820162019c2d125b900c622d90f8802b005464b803100d2010c8d780330a5a00da019c069006246bc0218033006f1034501845b0bba36dc6378ce9006e35ea019c03100da151c0198daf0932363463780690062015c6bd864b0bba068c22590e311ca028a036c03100d246bc6378db7006201a46de85d90bb63674372850f034222d46bd882b08b6067c2138ce8806701a401891af1b6d00c60188d67095236ba018cd6700da01a46de8c6f006600c46668079014a3f040e78d9d10fe15f48719147027212dc6bd40a5887e11142288d7b014a36da018cc6f006601a4018843f088a11446bd8db70cb212546c683f5096e036c05f40319b7a3f046ce8de300fe00c205fc0990181029625b8093013213ec2fa800480f312546c6406d802a325a01bcc39033d005603484ab006e00542568dae806f359c24e8155028236f401b8d870a1e22d441584ad1b2202842628cbf017e338201bcd67093a05540a08dbd00ae054c01b80a500da01e42568daf0bb6175c2de815c80f313146ce85690ace06240fa87ab0b160284666406d80ae01e403640a58bb6456c0d38da902de31a203cd25b0f4601e2036c2190bba176c0368c030d6e2c7a036c5db09ee01b420285db014a2a543598a9280db16ec10e87a1198100de2ec85db006e308c35a8b30806f015c2ee85d900da00dc0bc8147146505e62ec805700da12b4262809f09ee05e40508569028e07d451c89b107f602944fa41798bb2368c9478cef0a1e28fc4d888b5060a40a201bcd9d098a1b9428788b5105615a42b381ed0f461ca42fe80a10312328c65c8037047a313c0bc8caf04ce0d4c65241898a1e22d441580bf19d1054e2628893111e20ac86f850f095a054c6d180bf01423322036c80b098a17642eb8be717260c846188147147a01b46bd81891126223c41590df189e143c672418986de077c0f387970bb605e448f9269254a49120aecc270d6630920aac1411b7a14b40ae81551fa612447538d6a82ab05040aa84ab002b359c00a849d1b1905560aa852d034e36720bcc5dd0bb610920b7d2a51aed05766de81410a7614b44558ea71acd05060aa845b08c235ec0a08db682ab12ac6b3415399c233bc00a8ce482830604637413d8fae209209cc5dd0bb6014c222841e82631f0c1a2412188c23f2a014c0290a4219d2083c21b0ed6079408340ff83ca1a3a07dc0fb01fd047e07d8e04823703ec0f9400b81f6002a08bc0fb0241044e07d81d080d703ec035410d81f60bb2085c0fb0f5d041e07d8248820703ec33b40a981f602a207bc0fb059503ae07d82ba81d303ec27540df81f606ea06bc0fb0bfd001607d800481a303ec24540cd81f611da058c0fb035902be07d8364810f03ec48c408381f60812040c0fb126d01ee851848f213501be1de806e80e301fc732406f82ee155410f401d81f6007202acd53061e00ea027c4b7072d00ee1a18001067d00962228b7c801f0ccc0208061019203640128643001e013c20989ef0201003e06c800f045a01043c481f703fa0cb4083802519ae018401d864300fe013c1ea841313de203c2d4404f8082205201dd0191c9e3c8c0b081dc804b07f4196802522960a341ad822d00821e2400781f7020e0ecc03080c70192036403f803b0a1a230c2c38519024a249c0e580fd1de901364a681248077119401ac875107100964ca803500c2036496e8024806b0cb411680410f12018406380c901b207f40f784e7134e096c889843d004b119c2218838801f08b4020878902362052004c28d2295001e31d84c68003020c02680090002009400786e7000e1df401d804f005e01bc01a8333065241f402a819d037a01c41fb808680e33f0c081816e80ab1ed406f8103022d00ee0268007004a1df401a800f0dce002402a8541007625c4416819d0f6a23d2037c77d0c6614fc0d4811e80ab01340038025006a003c00480551a4a2134892886b10761df4319806103e206743da83c91f8a1a6435c82f5054d01560268035000e003c1c98395010e3f12026c007004a1df431980350082003c3738009000200bc19983290c86103c50180b10a5a047c38488fd109234941dd81690efa18cc501852d0e1223fc86c843f0dae028c3018130806b01344e1800f004a1b9c0038009066e1df401a81b700763a8a01ac77d034a0b5c01a8179093a25c40a0862920d6063c7e1404f88a200ea026c009001e00943198a030a5a000401780070efa047c373870911fa212469283bb1202449447f90d9006a190c024840f087e3ad436b80a30c063d82012c009000200bc02690810092190c207843f009e0a2c1488fab216e009431586d71d6e034413b404f809a40e48404025809a420432180b11fae280c2968049081e10fc0008009001e03b41158333065242dc012909308b6057406b82a303263eaa012c64b00a60fbc01781811896028c75b80cf11ca23ac3ed880100f60092026c3fd0002013421f8189135e0a44320892e809b0cdc004800f0002001c02682910c6a03b402784d3034a452c75b404f866e00241fe804e809b)) (q (ReplayFast.packedGroup 6 0x1fc3348061008a011c01580170026004402884f3014e0acc3b5817703b6169c11384cf03ba37b4468889707c20764133806106ea255458783ff08b21aa47e180c702b6019c16d8821010a24a203bc1dd0006133c03f81d9178e0184342868309ea01440538ded0aba035400f88cd00fa115c0988b2480e70764022829d0526011c01f80130022399432d8bc701c205c427c826501aa007c2f9817d090e0eb430780cc80c701fc0308587000501360b3804c80af079400140318f961f1c587402d9afe04da013c4e500e5009603f899a800f02d417e89b48007387400390072266001c80380030136442a001c0250006408c01381cd005a0104003900700c209ac5678445201a00c480880911ca2024c05a80db0f7a0012018c007016d009e01680250082001c8039133092a009c7289010804b124c0019023005a09e403080070062401c2509017092a4044012900d0cb205cc149868a804b3d5400390070c7a09e40308445004a033c02b40078006408c003802c80af00b424a84a9202240841fa8ef515724092018d007087e250c2969133092a12a40138031202100b6030802d1eaa3a4c001902303b2099c3af829300ae18dc24e812100b240448038173017d015e80b80e1028100b6749800320463f2c0c891368007000c3348129005a11444c5402d9912018458c40038cd2000c0318077202219a40018129005a015c80384ab13263a4a03bc077005a116c05bc495200d00b6334900d08d206040168e9280ef19a400180638282405a018d02101f60fd42b0402d892643e40018e64804f000c23090071f8e000c23090070c6a387422f900d00a6030427a843f019e12a424a90212022026489390e7228e03ac3498fb10afa02bc114901f1f0e09ac13880bd0ca6386c64690d70a16236a001ce1d087e033c81181d904ce009c27a802d01b6036414e829b0082000c23490070cca12a424a90212022024404c86be80071b5c31584cf092634ac01890bd201a14b43258c4b17ae01dc001802f11ca23b477a90e3115a211c8da854b03464a94185830d2042409480f86c90276030c10984990dca144c2ba84b2804f076414e901700c24374749846d178e009c005922719da25d40804027a04a408c80b86dd00c22d1486e8e93092611ac0ec829b0cca06d42368049052a1dec3be90211ffa0cb401381cb00c60f5a016ce93005a12ac803402da046387401680cf08b6312c80640af83da43b405b80af03ea25cc07b40af83b202bc32a8e64815f03fc072828d01ea02bc02e90ed03fa07b41178e65032e20d43a440ff83fa07b406e8e6481cb00f487680e51c3a401c8068445044d03960d8839c815f43b432d824d051a07d40f68145021901ee10a87c90be2234445e9289100e1c4c8e8844b1c0101ce08780d280b3039403980af0fae01ec8d78bc701fe01641118d3508a603da02cc4610c7e103c03d807301fe0044337805881ff01ec23084c50525039603d84610c7e01cc057840f002e25ec38f9280815f076403984610a0a19f427d80c900f618fc2078011098a075c8d782931a420994204849a814f3b3c56e407380f61184039407b88c2029c07f8e6480e7131431f8eaa80b3141494087d70e4618ba011c0651cc9003e003863f01c2118434786870cb6064407c40078c7e42f431f800f19da336c01191af1cca06d402c90390cfe1e7c70c80430002130432a89b50446023c03f800700e6173c5e387370d4e157403081010b6901ce00791af1cca016402180010caa26d4111800700e601840ee8101101d01ce31f800f19da336c01191af1cca06d402c90390cfe1e7c0218655136a088c70c808f0672025c3c8806f02da415202cce650086003c8d78655136a088c70c808f2456008c67680070c7e02bc8da854b041a01646ef807300f502be0ec8e65001e336c8d78e19011e48ac0118ced036a117431f867f03ca03e43cf826506820d1466f849b09ba1b1c5e381030aa1003e8d78e650caa06d410d812d015e03940aa800f02a608bc07b91d5106a0dfc18d834082ab399400391af19b627bc10d8061020219540da80af025a01fc150803b106a0c6c07b8153000240e426085b482a703e40ec4097812e482c100414789ba0d72003c14705d646bc66d845d008606643468006828f46bc66d845d178e41a20a0c0610db605aa044c08907ad037e3d580b91cca036c075835901bd01ae953806a827f13bc62e4139964a2834098c3751609046e316837d2581045661b83cf0dd903e60f2829281c702ac35f825302610346296813f0c51031e7518c4f1ecd03061f683ef20c502fe012900c814b0d441ab8292802b00549494079802a48da036c0150fd101a642d8469044d00de230829c805303e42e9400b9cca0f543c880290016072c0e385c9015602b415080d9021600dc2e0821b0e6603440e24037a35e280c01ac0650251002e01b80350392002a026c38b120d00d601a8d20806f0f5442540298052038201ac3d5218900a60ec80291eae172485e8a030c7e046a014c0351022031c01b806900da013405580ad090a1a842e080290229013673b8811018e00dc034806d01561dac1ea807903b220440f291c101ce077410a806107a607dc03480370d9e16442e48125009a253c1f381bf0bd501e640880ad006e01a40368789254e0c7c7a740359022) (ReplayFast.packedGroup 6 0x541118eaf0fae01fc00485e3002f1acc00b401d89f2089a00dc4ad0d21002603e8099090a12e404a888500360084039400783b2011c27c81e50012335401384f3000e1e5400e842b006500760f28009052601041118853008e13e466a80270d0e001c01b89b503ea317c27987950cb2195c27b91270fc2057c4a3807f003a00f401d832d064a17dc2b986290ba21e34649403d938e052a01dc4f902be00ec037814a806f02ac033873301d5001e02384f903ca002466a802709e60a4c0208853044601fc01b83311306001c8e08032806f011c27c81e500123354013815f052601044a3885301b2088c01b8c5f0ff20344092403789e6470405587b1006700f4001402783ca00241498041008e2f1c27c894710a6036411184f700fe1f5c09e82210066094c19680eb01e20bf40039163039602040134033808e13e427b80d903ca0024149813d04421f5c0208bc7128e214c111807f006e001c05591630102041c65981f50066045c013c501004e24fa019c4f903ca251c0e24027804e089a004c0470cb601a40088265007e00246f080470cb601a40088265015a00fc00481e5011208644b983d1006501a6023865b09ee13e411180690d0202e491589b504ca04cc0a880af00c201fc00a8c9f014e0bd45888b09023a2c1205cc0470cb600240f280d90446038a034c0470cb600245e381e510a6036411184f909ee133c75587d700d202ac35f80b91d5d01a632d800900fe317c91589b5016a01cc04787370f521da44df801502ee02a417a86b315bd011e0f284f9128e0a6c27b8f4d00d100f603f837902361acc17a88be804741c40ec803d0046131414b40238046011c05f84c503b20a7431f895a817f050c3a740bd80c2166a05bc01500fe06e417a80e7014e21f2054cacd16162c142c08af2814b1b5c17840a181fa403a049c3491fd9021e0e581c7067501ae1ad81ed0eb201ac0488146810725ac0488e7e80f31d9c1e8885e80e30e2c001406f8d460f5a02fc061154d009e0308015087e080c082802703b900ae36b802a80ab0184588805185ea029a025c5b702e21212022c6eb00dd00ce62f80a88057018400a400f903201fc0078061193d003e1e8802b0a5a1dd47cb8025001e01140ec400f8e561e8c34784f30d0e003c158864119aa02944df825900660d040288dc5135e224400980df047d0116395804510b60284262834106ae0a62022c39d087605344cf402b8e5a009200ac0c1005600540498b3c806f1c8c80d402b802a2cf401b80450faa00ac3b3878a8057005459e803723822c3c299802a808b2c3c1d9802b80562bb40ec838b071200045a184d9142500de00a8b3d006e08740ec802b0712284c1c58b4300022c3c0228aed09b20ecc05b818d22d6329c1fb4045961e00ac2248a1304262d1400a8b3d006e1714595836315da07641c5800116861c543e0902d09b2042448583b310aa015201bcaed0056112450981d9161e090c1c5800109b22d0a015c02b03ba3992015cb0f15da0d9c0014015802a2c3c05e8045168600ac5768367024e284a015c045168600ac0bb81d91cca00dc05680ab040500de0158177004601145a187231cca002c5a28015025a09f457e875d15b62c3c01b821701061a7459d81870b2a2334430807905b6476a022c02b02ee2c3c05e837506d2284c1c08aec8057008c0ec8b0f017e2d0c2608965178e076401589bd161e02fc5a180bd00fe284c0878019168a1c8c65687d115b608440ce8b190d9a233443088c10096444c1af8045166607f40a4813516461334237809b238a2cec06583e90f1e0f5c19e404b861e0c646798afc806f0f9c05e402b819e399200ac071161e02f41f382170fa2076459585a30182008c2f38999178e25944b18a1306ce2bb48c68723195a234446688cf100e22f44208861113a230489a8adb1cca0bcc00c8b45018e1bec38080cd15fa3e4c3ae817704360394187831b24f60e6c41a81e1030a060c16e8083002a00dc0bd85070a7205943ac80dd023e1e248808b2300562ccc09a81751d1d00de0ec872315b60a944b28cad063620d410d8f511676017c0a880870f061dac3c7824501c200dc025405f83b21c8c56d82d912ca32b418d821b1332259c4b18b3306d61c5c40f882100be03a4043876b0f1e08e2074c3551f4503963918cad06be07f40a488351a41033656d87230726132471f831902662ccc1ae8247019a03942ad879b0e2e03a459d877107d23c5414f817705ca078c35840e98af215dc0f1867b05c903962838509086a2cea066c7990eb6156c59d85070869031e4b28bc703b2030458780bd06ce2bb400c8b451656168c732918d11a222dc1f38d03018e1d543ae850715fa151478a80fc818f463446788f91a0603cc3ae8b3b15fa0c6421a40c196862c3c05fc0bd1cca0dd40ee40bd8046000a05bc53315fa002c1dc8b44800b216c002801e81271c8c1c19280810b07742464083899e0382033c1f500cd01de119816280e7048c174406783160562028c43f136d001625b84fb013201f42fa85f3000a03a2022c2d101e1004e0978012802f018412a40139cca01940ec8bc7008a011c01f801700220a7414982470cb601cc73280e10eb2099409280e7000601dc11380510d021c8c2768083008e005c009801109921dac197806f07fe40ca028c03f01c2))) (q (q (ReplayFast.packedGroup 5 0x2c1428385e4802300245e38001001601fc002820f099e004400687d307161d3c9418079104a214c00186810e1a1c7c030801502ee265c0ee8c5d0f9a234445e810f159a2bcc5718b0901a61b0c8f4871b07ba105428385e506990046030800b00fe00141078057121a00540008c9f027e233444e8009014e0f842c386ff004205dc267808505ea2c44579817f00220b6c0368d0702b600b45844011800e133c7078fc3088a3f243f884b7092a3f32006c61500310006000845f0d0a003466f8010801b00340f2800907a2000434284f50016000c030801c801b00245e3800d0002117c341867f0d0a13d400582a10e6e005c1bf86ff19be006c62f922b003e26fc00e8002803f0dfc341828d0f1e024403586a7063a080200ec005099e01fc00a8177121a04e405380210b560f840618085016e2c245168af28037000400b837f0cfe1a0c00482a10e6e2f1c006868509ea002c0038005099e01fc3ac80610aba00540bb86a700060314237890d0272029c469881a802f00043428011804a015a006c05706c613d40058007119248ac95387b504a212ea000c0a3001a00043a78007001a08d4005807f09ea00443da90e7002e09741838061002a1ce402a40178016000400b40118022001c006800114ce13d400d91130f39006e00486ff045e096c39b824109ea2f1c0058005099e0c741ab832d0c4e140c3c886a70b2212040308177016e02a200bc4f5000e1ed4873809c802300340008062801b001c3c2400980c20022005c0610016002600b8014800f001c02c845b0012003400181e5087e033c25e81af00be1c3c6d586d701760a02006c3630251002600380010006280c22d84f5087e01640678011001215342a5802b001a42cc2568eb5228e02443e185888013007400486d70c561ce472d8f310072424a004c01d140614b472c8f2f212200bc095816100a61fd403a87ff022203b40778ff9215a335c004832d0352415a008c0590002004400d401d850609ea00dc06100061d3c03f802b1cb23cbc0b08a1480230764501854b0a9a016400380010a5a012427a829b005642cc00684ad21ce3ad406c80db228e024489386f50b12187c03b833902d1002672b8f2d21661e9c847400780ca131402c8128800b13e40038065003a002400f8005004e13140ec8941133e337c14a801104ca183430b840b0226151c00d4011802201742b6840c800b002400e800709f2001406a401f8012007400384f90062216c027801e806313e426280090069009e27c84c50012019427b8f4d133d00863e780311621002627c800909e6016400384f705de0aa400f400980b2001c00f84f700c2) (ReplayFast.packedGroup 4 0x12a400488ae801f1dac383873c8013088c0008655016205c40da807f02fa026c8a3804b0b7216ec2be83b1024a1cf40228008801b000400a8005127a25ac0418171009602f48a3812509aa15f413a400b80020384000807f044e01840ec8bc7002a02140f2800b20d202f426d8875101e0ff4011400b83b2002c0f286690002195403f808500c2005411384150cb2016c104822301ce1f3427785f111a2225c22a83fd001a335407c836100061f14407810f0662024c571400d844e018400a80010016196402d822301ce13bc0ec81e500fe02145e38f4d25ba09641ce808b0e5a203c00980288017018400a8001145500260ab8efe800f0004726400581c200060ec8061001a004414f8001001601fc002820f0012133c00a81770042006462e801711a223345048b111606243c430867304762b8c1bf801b000e0f443b389b31ab6065400781eb03ee34d427987490141001e00880150002003400382b1254e13cc052401b86fe19cc03d80b316121e64742911315e60c3c4454019800a039a00bc057002a003403f8050801b004414f82310002002c03f8005041e00245e384cf001a0e2c3a792830d0220cc03c804d0e1a1c7c1d9807100c200544cb814f03ba498c0878c5d119a218446888bd15e62b8c58491db1efa47ac38d8b0b082a)) (q (ReplayFast.packedGroup 3 0x2432003c07f1256001c0068009038e042c0de80ad01921e248a3857d08fd002603f8007001a24ac00a8ced24560024007890d09d20046000880f03b9001e2c8807f014e0f841b8892b002a008404f8001011a023c05580b102ee0824111890d086213a446688cf113a44d40058bc703ba0bd40458b05000e1fc4061815b02c2105449481b308d605fc1d9809715e50036006803f2275003603f83711d2224ac006821b021606f405681150f12140c953831b0e5608dc043400d802a000405a80430012039c0ee84e9101d002603f800d1256088c0008015000a19540b891df016204e426a9071000e07740b0800f0d76) (ReplayFast.packedGroup 2 0x73280650016046400280010caa000c0308015013e000403f8587000e029c004808d011e024405580b102ee0824111890d09d216ac2188011212e233c5e382f5021244d404589ed0366467421b8044801300040da807f1256005406b800f00221354274813902e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28999 : (runProg 6 (evenMask 217) (s28999,get4 s28999 0) p28999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h54 h68 h86 h87 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u118 := (R u54 Z2753 54)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,Z7643,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R Z4934 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1736,(R Z5825 u120 120),Z1736,Z1736⟩,⟨(R Z2505 u108 108),(R Z6768 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R (R (R Z7762 u44 44) u108 108) u122 122),(R u1 Z206 1)⟩,⟨Z986,(R Z5146 u96 96),Z986,Z986⟩,⟨Z1917,Z6042,Z1917,Z1917⟩,⟨Z2688,Z6914,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z449 65),Z3845,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u24 Z1198 24),(R Z5362 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6310,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2982,Z7125,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z622 15),(R Z4504 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1423 90),Z5591,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2329,Z6588,Z2329,Z2329⟩,⟨(R u54 Z3197 54),Z7296,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7678 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),(R Z4980 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1788,Z5853,Z1788,Z1788⟩,⟨(R u113 Z2535 113),(R Z6830 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3683,Z7812,(R u38 Z251 38)⟩,⟨Z1025,(R (R Z5197 u86 86) u96 96),Z1025,Z1025⟩,⟨(R u54 (R u38 Z1936 38) 54),Z6102,(R u54 (R u38 Z1936 38) 54),(R u54 (R u38 Z1936 38) 54)⟩,⟨(R u113 Z2743 113),Z6993,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z496,Z3880,Z496,Z496⟩,⟨(R u90 Z1268 90),(R Z5393 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2122,Z6454,Z2122,Z2122⟩,⟨(R u127 Z3050 127),(R (R Z7153 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z677,(R Z4710 u120 120),Z677,Z677⟩,⟨Z1473,(R (R Z5660 u96 96) u120 120),Z1473,Z1473⟩,⟨Z2358,Z6658,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7380,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R (R Z7700 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u90 Z904 90),(R Z5054 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1819,(R (R Z5935 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u113 Z2571 113),(R Z6849 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3733,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1082,(R Z5266 u96 96),Z1082,Z1082⟩,⟨Z2016,Z6140,Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z7044,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4174,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5414 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2156,Z6510,Z2156,Z2156⟩,⟨(R Z3096 u44 44),(R (R Z7197 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z710,(R Z4807 u87 87),Z710,Z710⟩,⟨Z1514,(R Z5730 u96 96),Z1514,Z1514⟩,⟨Z2384,(R Z6698 u122 122),Z2384,Z2384⟩,⟨(R u63 Z3265 63),Z7446,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7735,(R u65 Z130 65)⟩,⟨(R Z966 u87 87),(R Z5116 u96 96),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1856,(R Z5991 u68 68),Z1856,Z1856⟩,⟨(R u113 Z2634 113),Z6886,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3773,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u24 Z1136 24),(R Z5340 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2040,Z6203,Z2040,Z2040⟩,⟨(R u49 Z2914 49),Z7079,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z579,(R Z4298 u86 86),Z579,Z579⟩,⟨Z1392,(R (R Z5460 u87 87) u96 96),Z1392,Z1392⟩,⟨Z2230,Z6546,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z7247 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4891 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5765 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6733 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7601,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,Z7648,(R u1 Z10 1)⟩,⟨Z758,(R (R Z4941 u86 86) u96 96),Z758,Z758⟩,⟨Z1758,Z5830,Z1758,Z1758⟩,⟨(R u49 Z2518 49),(R Z6782 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3641,(R (R Z7777 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z990,Z5168,Z990,Z990⟩,⟨(R Z1922 u102 102),Z6062,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2695 u120 120),Z6962,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u24 Z1203 24),(R (R Z5367 u86 86) u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2084,(R (R Z6330 u44 44) u108 108),Z2084,Z2084⟩,⟨(R Z2990 u26 26),Z7130,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4550 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1434 90),(R Z5603 u96 96),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2343,(R (R Z6609 u44 44) u108 108),Z2343,Z2343⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7342 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7686 u122 122),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5005 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,(R Z5860 u120 120),Z1797,Z1797⟩,⟨Z2541,(R (R (R Z6834 u44 44) u68 68) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u38 Z267 38),Z3690,(R Z7831 u122 122),(R u38 Z267 38)⟩,⟨Z1046,(R Z5206 u86 86),Z1046,Z1046⟩,⟨(R u54 (R u38 Z1941 38) 54),Z6110,(R u54 (R u38 Z1941 38) 54),(R u54 (R u38 Z1941 38) 54)⟩,⟨(R u54 (R u38 Z2756 38) 54),(R Z7000 u122 122),(R u54 (R u38 Z2756 38) 54),(R u54 (R u38 Z2756 38) 54)⟩⟩,⟨⟨(R u90 Z502 90),Z3884,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1316 90),(R Z5399 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2134,Z6470,Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z7159,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R Z4724 u120 120),Z690,Z690⟩,⟨Z1494,Z5692,Z1494,Z1494⟩,⟨(R u38 Z2362 38),Z6663,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3252 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,Z7709,(R u65 Z71 65)⟩,⟨Z922,(R (R Z5077 u86 86) u96 96),Z922,Z922⟩,⟨Z1825,(R Z5957 u68 68),Z1825,Z1825⟩,⟨(R u49 Z2595 49),(R (R (R Z6858 u44 44) u68 68) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3741,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1088 24),(R (R Z5314 u86 86) u87 87),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2027,Z6147,Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z7057,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4210 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1343,(R (R Z5432 u87 87) u96 96),Z1343,Z1343⟩,⟨Z2169,(R (R Z6516 u44 44) u108 108),Z2169,Z2169⟩,⟨(R (R Z3118 u108 108) u122 122),Z7220,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z716,Z4863,Z716,Z716⟩,⟨(R Z1522 u26 26),(R Z5737 u96 96),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2393,(R Z6714 u68 68),Z2393,Z2393⟩,⟨(R u63 Z3270 63),(R (R Z7456 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z158,Z3598,Z7741,Z158⟩,⟨(R u24 Z971 24),Z5130,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6007 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2647,Z6892,Z2647,Z2647⟩⟩,⟨⟨Z406,Z3797,Z406,Z406⟩,⟨(R u24 Z1184 24),(R Z5346 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u38 Z2044 38),(R (R Z6215 u44 44) u108 108),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2932 49),Z7100,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4304 u86 86) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1401,(R Z5481 u87 87),Z1401,Z1401⟩,⟨(R Z2237 u108 108),(R (R Z6552 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),Z7253,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4895 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R Z5780 u120 120),Z1629,Z1629⟩,⟨(R Z2475 u44 44),(R Z6738 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3325,(R Z7611 u122 122),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R (R Z7662 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4948 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1762,Z5834,Z1762,Z1762⟩,⟨(R u113 Z2527 113),(R Z6789 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R (R Z7788 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1011,Z5179,Z1011,Z1011⟩,⟨(R u38 Z1928 38),Z6071,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2699 u120 120),Z6975,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3861,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1247,(R (R Z5371 u86 86) u96 96),Z1247,Z1247⟩,⟨Z2107,Z6414,Z2107,Z2107⟩,⟨(R u63 Z3023 63),(R Z7136 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4636,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1445 u96 96),Z5627,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2348,Z6615,Z2348,Z2348⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7352 u122 122),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7691,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5011 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5864,Z1808,Z1808⟩,⟨(R u49 Z2545 49),(R Z6840 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3703,(R Z7839 u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z5236 u96 96),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z1978,Z6126,Z1978,Z1978⟩,⟨(R u54 (R u38 Z2765 38) 54),(R Z7015 u122 122),(R u54 (R u38 Z2765 38) 54),(R u54 (R u38 Z2765 38) 54)⟩⟩,⟨⟨Z507,Z4022,Z507,Z507⟩,⟨(R u90 Z1322 90),(R Z5403 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2142,Z6480,Z2142,Z2142⟩,⟨Z3071,(R (R (R Z7166 u44 44) u108 108) u122 122),Z3071,Z3071⟩⟩,⟨⟨Z695,Z4746,Z695,Z695⟩,⟨Z1499,(R Z5706 u120 120),Z1499,Z1499⟩,⟨(R u38 Z2366 38),(R (R Z6676 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3256 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R (R Z7718 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z937,(R Z5082 u86 86),Z937,Z937⟩,⟨Z1834,(R Z5970 u68 68),Z1834,Z1834⟩,⟨(R u49 Z2609 49),(R Z6866 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3760,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u54 (R u24 Z1092 24) 54),(R (R Z5319 u86 86) u87 87),(R u54 (R u24 Z1092 24) 54),(R u54 (R u24 Z1092 24) 54)⟩,⟨(R u38 Z2031 38),Z6156,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7071,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4256 u86 86) u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1371,(R (R Z5443 u87 87) u96 96),Z1371,Z1371⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6532 u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3122 u108 108),Z7229,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z720,Z4877,Z720,Z720⟩,⟨(R u90 Z1533 90),(R (R Z5744 u96 96) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2399 u102 102),(R Z6722 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3274 63),Z7471,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z163,Z3613,(R (R Z7749 u44 44) u108 108),Z163⟩,⟨(R u24 Z976 24),Z5136,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1873 38),(R (R (R Z6012 u44 44) u68 68) u108 108),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2656,(R Z6900 u122 122),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z424 1),Z3811,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 Z1189 24),(R Z5351 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2050,Z6222,Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z7108,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4328 u87 87) u96 96),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1411,(R Z5487 u87 87),Z1411,Z1411⟩,⟨Z2295,(R Z6566 u122 122),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R (R Z7267 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4905 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5786 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2479 u44 44),(R (R (R Z6743 u44 44) u68 68) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3351,Z7615,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7669,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R Z4953 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1773,(R Z5840 u120 120),Z1773,Z1773⟩,⟨(R u113 Z2531 113),(R Z6818 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3656,(R (R Z7803 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R Z1020 u68 68),Z5186,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R u54 (R u38 Z1932 38) 54),(R (R Z6084 u44 44) u108 108),(R u54 (R u38 Z1932 38) 54),(R u54 (R u38 Z1932 38) 54)⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6984,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u90 Z488 90),Z3868,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1262 90),(R (R Z5379 u86 86) u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2113,(R (R Z6432 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u63 Z3036 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4678,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1465,(R Z5653 u96 96),Z1465,Z1465⟩,⟨(R u38 Z2353 38),Z6640,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),Z7362,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R Z7696 u122 122),(R u1 Z43 1)⟩,⟨(R Z886 u26 26),Z5037,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1814,(R Z5870 u120 120),Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R Z6844 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R u24 Z1078 24),(R Z5247 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2006,Z6135,Z2006,Z2006⟩,⟨(R u54 Z2775 54),Z7031,(R u54 Z2775 54),(R u54 Z2775 54)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4040 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1331 90),(R Z5408 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2146,Z6498,Z2146,Z2146⟩,⟨Z3086,Z7191,Z3086,Z3086⟩⟩,⟨⟨Z704,(R Z4787 u86 86),Z704,Z704⟩,⟨Z1504,(R Z5725 u96 96),Z1504,Z1504⟩,⟨Z2377,(R (R Z6680 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u127 Z3260 127),Z7441,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R (R Z7726 u44 44) u108 108) u122 122),(R u65 Z126 65)⟩,⟨Z951,(R Z5087 u86 86),Z951,Z951⟩,⟨(R Z1844 u44 44),(R Z5986 u68 68),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2623 113),(R (R (R Z6875 u44 44) u68 68) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z383,Z3764,Z383,Z383⟩,⟨(R u24 Z1130 24),(R (R Z5323 u86 86) u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2035,Z6182,Z2035,Z2035⟩,⟨(R u54 (R u24 Z2874 24) 54),Z7075,(R u54 (R u24 Z2874 24) 54),(R u54 (R u24 Z2874 24) 54)⟩⟩,⟨⟨Z568,(R Z4274 u86 86),Z568,Z568⟩,⟨Z1387,(R (R Z5456 u87 87) u96 96),Z1387,Z1387⟩,⟨Z2189,Z6539,Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z7238,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4882,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1553,(R (R Z5751 u96 96) u120 120),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6726 u44 44) u68 68) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7573 u44 44) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z167,Z3618,Z7755,Z167⟩,⟨(R u24 Z981 24),(R Z5141 u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1880 38),(R (R Z6028 u68 68) u122 122),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2670,Z6908,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1193 24),(R Z5356 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2074,Z6298,Z2074,Z2074⟩,⟨Z2968,(R Z7117 u122 122),Z2968,Z2968⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4454,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z1416 u26 26),(R (R Z5503 u87 87) u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2318,(R (R Z6582 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u54 Z3188 54),(R Z7277 u122 122),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u79 Z749 79),Z4919,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5819,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u108 108),(R Z6752 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3359,(R (R Z7624 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,Z7644,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4935,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1752,Z5827,Z1752,Z1752⟩,⟨(R u49 Z2514 49),(R Z6769 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3635,(R Z7765 u122 122),(R u1 Z207 1)⟩,⟨(R u24 Z987 24),(R Z5147 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1918 u102 102),Z6050,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2689,(R Z6916 u122 122),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1200 24),(R (R Z5363 u86 86) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2081 u120 120),Z6314,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2986,(R Z7127 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z630 15),(R Z4538 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1424 90),Z5597,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2330,Z6590,Z2330,Z2330⟩,⟨Z3200,(R (R Z7327 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R (R Z7679 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z4988 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1789,(R Z5854 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2536 113),(R Z6831 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3684,(R (R Z7823 u44 44) u108 108),(R u38 Z256 38)⟩,⟨Z1037,(R Z5198 u86 86),Z1037,Z1037⟩,⟨(R u38 Z1937 38),Z6103,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2744 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3881,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1273,(R (R Z5394 u86 86) u120 120),Z1273,Z1273⟩,⟨Z2130,Z6458,Z2130,Z2130⟩,⟨(R u127 Z3051 127),Z7154,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z682,(R Z4712 u120 120),Z682,Z682⟩,⟨Z1478,(R Z5661 u96 96),Z1478,Z1478⟩,⟨(R u38 Z2359 38),Z6659,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3249 127),(R (R Z7383 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,Z7701,(R u65 Z68 65)⟩,⟨(R u90 Z905 90),Z5056,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1821,Z5943,Z1821,Z1821⟩,⟨(R u113 Z2577 113),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3735,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u54 Z1083 54),Z5288,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2019,Z6142,Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z7046,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4180 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5415 u86 86) u120 120),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2158 u44 44),(R (R Z6513 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3097 u44 44),Z7199,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z712,(R (R Z4810 u87 87) u120 120),Z712,Z712⟩,⟨Z1515,(R Z5731 u96 96),Z1515,Z1515⟩,⟨Z2386,(R Z6700 u122 122),Z2386,Z2386⟩,⟨(R u63 Z3267 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3591,(R (R Z7736 u44 44) u108 108),(R Z139 u68 68)⟩,⟨Z967,Z5126,Z967,Z967⟩,⟨(R Z1865 u108 108),(R Z5994 u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2635 113),Z6888,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3774,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1148,(R (R Z5341 u86 86) u96 96),Z1148,Z1148⟩,⟨(R u38 Z2041 38),Z6210,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2917 49),Z7097,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z582,(R (R Z4301 u86 86) u120 120),Z582,Z582⟩,⟨Z1394,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1394,Z1394⟩,⟨Z2231,Z6547,Z2231,Z2231⟩,⟨(R u127 Z3152 127),Z7249,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4892,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5775,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6735 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,(R Z7604 u122 122),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R Z7651 u122 122),(R u1 Z11 1)⟩,⟨(R u15 Z759 15),(R Z4942 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1759 u102 102),Z5831,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2524 49),(R Z6783 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7779,(R u65 Z221 65)⟩,⟨Z998,Z5172,Z998,Z998⟩,⟨(R u38 Z1925 38),Z6063,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2696 u120 120),(R (R Z6966 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z463,Z3858,Z463,Z463⟩,⟨(R u24 Z1205 24),(R (R Z5368 u86 86) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2086,(R (R Z6332 u44 44) u108 108),Z2086,Z2086⟩,⟨(R Z2991 u26 26),Z7131,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),Z4574,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1435 90),(R (R Z5605 u96 96) u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2344,(R (R Z6610 u44 44) u108 108),Z2344,Z2344⟩,⟨(R (R Z3225 u118 118) u122 122),Z7343,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7688,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5008 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1798,(R Z5861 u120 120),Z1798,Z1798⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z6835 u68 68),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩⟩,⟨⟨Z275,Z3691,(R (R Z7833 u44 44) u108 108),Z275⟩,⟨Z1048,(R Z5207 u86 86),Z1048,Z1048⟩,⟨(R u54 (R u38 Z1943 38) 54),Z6118,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨(R u54 Z2757 54),(R (R Z7004 u44 44) u108 108),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,⟨(R u90 Z1317 90),(R (R Z5400 u86 86) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2135,(R (R Z6473 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7162 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,(R Z4728 u120 120),Z691,Z691⟩,⟨Z1495,Z5694,Z1495,Z1495⟩,⟨(R u38 Z2363 38),(R Z6670 u122 122),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3253 127),(R (R (R Z7391 u44 44) u108 108) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3555,(R (R Z7713 u44 44) u108 108),(R Z87 u68 68)⟩,⟨Z934,(R Z5078 u86 86),Z934,Z934⟩,⟨Z1828,(R Z5958 u68 68),Z1828,Z1828⟩,⟨(R u49 Z2597 49),(R Z6860 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u54 (R u24 Z1089 24) 54),(R (R Z5315 u86 86) u87 87),(R u54 (R u24 Z1089 24) 54),(R u54 (R u24 Z1089 24) 54)⟩,⟨Z2028,(R (R Z6150 u44 44) u108 108),Z2028,Z2028⟩,⟨Z2829,Z7058,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z551 79),(R Z4212 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1356,(R Z5436 u87 87),Z1356,Z1356⟩,⟨Z2171,Z6520,Z2171,Z2171⟩,⟨(R Z3119 u122 122),(R (R Z7222 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z717,Z4864,Z717,Z717⟩,⟨(R Z1523 u26 26),(R Z5738 u96 96),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R Z2395 u102 102),(R Z6716 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3271 63),Z7461,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z159,Z3601,(R (R Z7743 u44 44) u108 108),Z159⟩,⟨Z972,Z5131,Z972,Z972⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6008 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2652,Z6893,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z411 1),Z3799,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1185 24),(R Z5348 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u38 Z2045 38),(R (R Z6216 u44 44) u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2952 113),Z7101,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z594,(R Z4306 u86 86),Z594,Z594⟩,⟨Z1402,(R Z5483 u87 87),Z1402,Z1402⟩,⟨(R Z2238 u108 108),Z6555,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),Z7254,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4898 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z5782,Z1659,Z1659⟩,⟨(R Z2476 u44 44),(R Z6739 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7663,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R Z4949 u86 86) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1763 u102 102),(R Z5835 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2528 113),(R Z6807 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R (R (R Z7790 u44 44) u108 108) u122 122),(R u65 Z232 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5180 u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z1929 38),Z6078,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2700,(R (R Z6977 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R Z484 u26 26),Z3863,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1257 u26 26),(R (R Z5372 u86 86) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2108,Z6418,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4640 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,Z5643,Z1447,Z1447⟩,⟨(R u38 Z2350 38),(R (R Z6634 u44 44) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R (R Z3229 u118 118) u122 122),Z7356,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R (R Z7692 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5031,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5865,Z1809,Z1809⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z6841 u68 68),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3704,(R (R Z7843 u44 44) u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5244 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2001,Z6130,Z2001,Z2001⟩,⟨(R u54 (R u38 Z2767 38) 54),(R (R Z7027 u44 44) u108 108),(R u54 (R u38 Z2767 38) 54),(R u54 (R u38 Z2767 38) 54)⟩⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,⟨(R u90 Z1325 90),(R (R Z5405 u86 86) u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2143,Z6482,Z2143,Z2143⟩,⟨Z3073,(R Z7169 u122 122),Z3073,Z3073⟩⟩,⟨⟨Z696,(R Z4748 u120 120),Z696,Z696⟩,⟨Z1500,(R (R Z5714 u96 96) u120 120),Z1500,Z1500⟩,⟨Z2367,(R (R Z6677 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z7434,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,(R Z7722 u122 122),(R u1 Z92 1)⟩,⟨Z938,(R Z5084 u86 86),Z938,Z938⟩,⟨Z1837,(R Z5978 u68 68),Z1837,Z1837⟩,⟨(R u49 Z2610 49),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z366,Z3761,Z366,Z366⟩,⟨(R u54 Z1094 54),(R (R Z5320 u86 86) u87 87),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨(R u38 Z2032 38),Z6158,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u54 Z2860 54),Z7072,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨Z562,(R (R Z4270 u86 86) u96 96),Z562,Z562⟩,⟨Z1375,(R (R Z5451 u87 87) u120 120),Z1375,Z1375⟩,⟨(R (R Z2186 u108 108) u122 122),Z6533,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7231,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z721,Z4878,Z721,Z721⟩,⟨Z1536,(R (R Z5747 u96 96) u120 120),Z1536,Z1536⟩,⟨(R Z2400 u102 102),(R Z6723 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3291 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z164,Z3614,Z7751,Z164⟩,⟨(R u24 Z977 24),Z5137,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1874 38),(R Z6014 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2664,Z6902,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z426 1),Z3813,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1190 24),(R (R Z5352 u86 86) u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2055,(R Z6230 u122 122),Z2055,Z2055⟩,⟨(R u113 Z2958 113),Z7111,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4332 u87 87),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1412,(R (R Z5491 u87 87) u120 120),Z1412,Z1412⟩,⟨Z2300,Z6570,Z2300,Z2300⟩,⟨Z3175,Z7268,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),(R Z4910 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5787 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2494,(R Z6744 u68 68),Z2494,Z2494⟩,⟨Z3352,(R (R Z7618 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7670,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z4955 u87 87) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,Z5842,Z1783,Z1783⟩,⟨(R u113 Z2532 113),(R Z6819 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R (R Z7808 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5189,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z1933 38),Z6086,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2719 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3873,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1264 90),(R Z5380 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2115,Z6438,Z2115,Z2115⟩,⟨(R u63 Z3037 63),Z7148,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,(R Z4682 u120 120),Z669,Z669⟩,⟨Z1469,(R Z5655 u96 96),Z1469,Z1469⟩,⟨Z2355,(R (R Z6654 u44 44) u108 108),Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z7697,(R u1 Z44 1)⟩,⟨Z887,Z5040,Z887,Z887⟩,⟨Z1815,(R Z5872 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2550 49),(R Z6845 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3718,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1079 24),Z5251,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2007,Z6136,Z2007,Z2007⟩,⟨Z2806,Z7037,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z519 15),(R Z4058 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1335 90),(R (R Z5409 u86 86) u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2153,Z6499,Z2153,Z2153⟩,⟨(R Z3092 u44 44),Z7192,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z705,(R (R Z4788 u86 86) u96 96),Z705,Z705⟩,⟨Z1508,(R Z5727 u96 96),Z1508,Z1508⟩,⟨Z2378,(R (R (R Z6686 u44 44) u108 108) u122 122),Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z7443 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7731 u122 122),(R u65 Z127 65)⟩,⟨Z952,(R (R Z5091 u87 87) u96 96),Z952,Z952⟩,⟨Z1845,(R Z5988 u68 68),Z1845,Z1845⟩,⟨(R u113 Z2624 113),(R (R (R (R Z6877 u44 44) u68 68) u108 108) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z394,Z3765,Z394,Z394⟩,⟨(R u24 Z1132 24),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2036,Z6194,Z2036,Z2036⟩,⟨(R u54 (R u24 Z2875 24) 54),Z7076,(R u54 (R u24 Z2875 24) 54),(R u54 (R u24 Z2875 24) 54)⟩⟩,⟨⟨Z573,(R Z4276 u86 86),Z573,Z573⟩,⟨Z1388,(R (R Z5457 u87 87) u96 96),Z1388,Z1388⟩,⟨(R Z2212 u44 44),Z6541,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z7239,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4883,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6727 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R Z7583 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z194,Z3619,(R Z7758 u122 122),Z194⟩,⟨(R u24 Z982 24),(R Z5142 u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨Z2671,Z6909,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1195 24),(R Z5359 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6302,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2971,Z7118,Z2971,Z2971⟩⟩,⟨⟨Z618,(R Z4470 u96 96),Z618,Z618⟩,⟨(R Z1418 u26 26),(R (R Z5506 u87 87) u120 120),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2319,(R (R Z6583 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u54 Z3194 54),(R (R Z7284 u44 44) u108 108),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4921 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5820 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u108 108),(R Z6756 u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3412,(R (R (R Z7626 u44 44) u108 108) u122 122),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,Z7645,(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R (R Z4937 u86 86) u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1753,Z5828,Z1753,Z1753⟩,⟨(R u49 Z2515 49),(R Z6771 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3637,(R Z7767 u122 122),(R u1 Z211 1)⟩,⟨(R u24 Z988 24),Z5156,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1919 u102 102),Z6054,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2693,Z6937,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1201 24),(R (R Z5365 u86 86) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6318,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z2987 u26 26),Z7128,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4542 u96 96) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1428,(R Z5601 u96 96),Z1428,Z1428⟩,⟨Z2339,(R Z6598 u122 122),Z2339,Z2339⟩,⟨Z3213,Z7332,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R (R (R Z7681 u44 44) u108 108) u122 122),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4989,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R Z5857 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2537 113),(R Z6832 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3686,(R (R Z7824 u44 44) u108 108),(R u38 Z262 38)⟩,⟨Z1038,(R Z5201 u86 86),Z1038,Z1038⟩,⟨(R u54 (R u38 Z1938 38) 54),Z6107,(R u54 (R u38 Z1938 38) 54),(R u54 (R u38 Z1938 38) 54)⟩,⟨(R u113 Z2745 113),Z6997,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3882,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1287,(R Z5395 u86 86),Z1287,Z1287⟩,⟨Z2131,Z6462,Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R Z7157 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,Z4714,Z688,Z688⟩,⟨Z1481,(R Z5662 u96 96),Z1481,Z1481⟩,⟨Z2360,Z6660,Z2360,Z2360⟩,⟨(R u127 Z3250 127),(R Z7387 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R (R Z7707 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z913 u86 86),(R (R Z5073 u86 86) u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1822,(R Z5951 u122 122),Z1822,Z1822⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z6853 u68 68),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z328 79),Z3737,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u54 Z1085 54),(R Z5310 u120 120),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨Z2024,Z6144,Z2024,Z2024⟩,⟨(R u63 Z2820 63),(R (R Z7048 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4190 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5416 u86 86) u120 120),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2159 u44 44),(R (R Z6514 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3106,Z7218,Z3106,Z3106⟩⟩,⟨⟨Z714,(R Z4853 u96 96),Z714,Z714⟩,⟨Z1516,(R Z5732 u96 96),Z1516,Z1516⟩,⟨Z2387,(R Z6706 u122 122),Z2387,Z2387⟩,⟨(R u63 Z3268 63),Z7450,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z146,Z3593,Z7738,Z146⟩,⟨(R Z969 u87 87),(R Z5127 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5998 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2636 113),Z6890,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3793,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1155,(R Z5342 u86 86),Z1155,Z1155⟩,⟨(R u38 Z2042 38),Z6211,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2920 49),Z7098,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4302 u86 86) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1399,(R (R Z5462 u87 87) u96 96),Z1399,Z1399⟩,⟨Z2235,(R (R Z6550 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z7250,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4893,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5776 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6736 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R (R Z7607 u44 44) u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R (R Z7655 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4944 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1760 u102 102),(R Z5832 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2525 113),(R Z6785 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,(R (R Z7782 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1000,Z5174,Z1000,Z1000⟩,⟨(R u38 Z1926 38),Z6066,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2697,Z6972,Z2697,Z2697⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨(R u24 Z1208 24),(R (R Z5369 u86 86) u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2096,(R Z6346 u122 122),Z2096,Z2096⟩,⟨Z3018,(R (R Z7132 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R Z4580 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1436 90),(R Z5606 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2345,(R (R Z6611 u44 44) u108 108),Z2345,Z2345⟩,⟨(R Z3226 u122 122),Z7344,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7689,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5009 u96 96) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1799,Z5862,Z1799,Z1799⟩,⟨(R u49 Z2543 49),(R (R Z6838 u68 68) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z284,Z3697,(R (R Z7834 u44 44) u108 108),Z284⟩,⟨Z1069,(R (R Z5211 u87 87) u96 96),Z1069,Z1069⟩,⟨(R u54 (R u38 Z1944 38) 54),Z6122,(R u54 (R u38 Z1944 38) 54),(R u54 (R u38 Z1944 38) 54)⟩,⟨(R u54 (R u38 Z2761 38) 54),(R (R Z7011 u44 44) u108 108),(R u54 (R u38 Z2761 38) 54),(R u54 (R u38 Z2761 38) 54)⟩⟩,⟨⟨(R u90 Z504 90),(R Z3986 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1319 90),(R Z5401 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2136,(R (R Z6474 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z693,(R Z4736 u87 87),Z693,Z693⟩,⟨Z1496,Z5701,Z1496,Z1496⟩,⟨Z2364,(R (R Z6674 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3557,Z7715,Z88⟩,⟨Z935,(R Z5080 u86 86),Z935,Z935⟩,⟨Z1830,(R Z5959 u68 68),Z1830,Z1830⟩,⟨(R u49 Z2598 49),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1090 24),(R (R (R Z5316 u86 86) u87 87) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2029,(R (R Z6151 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z7062,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4244 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1364,(R (R Z5440 u87 87) u120 120),Z1364,Z1364⟩,⟨Z2180,Z6522,Z2180,Z2180⟩,⟨(R (R Z3120 u108 108) u122 122),Z7227,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z718,(R Z4865 u120 120),Z718,Z718⟩,⟨(R Z1525 u26 26),(R (R Z5740 u96 96) u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2396 u102 102),(R Z6720 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3272 63),(R (R Z7463 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z161,Z3602,(R Z7747 u122 122),Z161⟩,⟨Z973,Z5134,Z973,Z973⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z6010 u44 44) u68 68) u108 108),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2654,Z6894,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1186 24),(R (R Z5349 u86 86) u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u38 Z2046 38),Z6218,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2953 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z603,(R Z4311 u86 86),Z603,Z603⟩,⟨Z1403,(R (R Z5485 u87 87) u120 120),Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6558,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7256 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4899,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5783 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2477 u44 44),(R Z6740 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,(R (R Z7613 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7667,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4950 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z5836 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2529 113),(R Z6812 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R (R Z7798 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R Z1018 u88 88),Z5182,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u54 (R u38 Z1930 38) 54),(R (R Z6082 u44 44) u108 108),(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6982,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨(R Z485 u26 26),Z3864,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1259 u26 26),(R Z5375 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2110,Z6426,Z2110,Z2110⟩,⟨(R u63 Z3025 63),(R Z7144 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4658,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,(R Z5650 u120 120),Z1452,Z1452⟩,⟨Z2351,(R (R Z6635 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,Z7693,(R u1 Z40 1)⟩,⟨Z864,Z5032,Z864,Z864⟩,⟨Z1812,(R Z5867 u120 120),Z1812,Z1812⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z6842 u68 68),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3706,(R (R (R Z7845 u44 44) u108 108) u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1075 u87 87),Z5245,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2002,Z6131,Z2002,Z2002⟩,⟨(R u54 (R u38 Z2769 38) 54),(R (R Z7028 u44 44) u108 108),(R u54 (R u38 Z2769 38) 54),(R u54 (R u38 Z2769 38) 54)⟩⟩,⟨⟨(R u15 Z513 15),Z4034,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1326 90),(R Z5406 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2144,(R Z6490 u122 122),Z2144,Z2144⟩,⟨Z3075,Z7177,Z3075,Z3075⟩⟩,⟨⟨Z697,(R Z4752 u86 86),Z697,Z697⟩,⟨Z1502,(R Z5715 u96 96),Z1502,Z1502⟩,⟨(R u38 Z2368 38),(R (R Z6678 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3258 127),Z7437,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R (R Z7723 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z940,(R (R Z5085 u86 86) u120 120),Z940,Z940⟩,⟨(R Z1839 u44 44),(R Z5980 u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2621 113),(R (R Z6873 u68 68) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3762,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u54 Z1095 54),(R (R Z5321 u86 86) u87 87),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u38 Z2033 38),(R Z6166 u122 122),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u54 Z2871 54),Z7073,(R u54 Z2871 54),(R u54 Z2871 54)⟩⟩,⟨⟨Z565,(R (R Z4271 u86 86) u96 96),Z565,Z565⟩,⟨Z1381,(R Z5453 u87 87),Z1381,Z1381⟩,⟨(R Z2187 u122 122),Z6534,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3124,(R (R Z7233 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z722,Z4879,Z722,Z722⟩,⟨(R u90 Z1545 90),(R Z5749 u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2401,(R Z6724 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z165,Z3615,(R Z7753 u122 122),Z165⟩,⟨Z978,(R Z5138 u96 96),Z978,Z978⟩,⟨(R u38 Z1875 38),(R Z6018 u68 68),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2667,Z6906,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z434 65),Z3814,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1191 24),(R Z5353 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2063,(R (R Z6274 u44 44) u108 108),Z2063,Z2063⟩,⟨(R Z2961 u122 122),(R (R Z7113 u44 44) u108 108),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4358 u87 87) u120 120),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1413,(R Z5495 u87 87),Z1413,Z1413⟩,⟨Z2302,Z6578,Z2302,Z2302⟩,⟨Z3177,(R Z7271 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4916,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5817,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2495,(R (R Z6747 u68 68) u122 122),Z2495,Z2495⟩,⟨Z3355,Z7620,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7672 u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R Z4963 u87 87) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1785,(R Z5847 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2533 113),(R (R (R Z6824 u44 44) u68 68) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z244,Z3680,(R (R Z7809 u44 44) u108 108),Z244⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5191 u120 120),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u54 (R u38 Z1934 38) 54),Z6090,(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨(R u113 Z2738 113),Z6989,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z492,Z3874,Z492,Z492⟩,⟨(R u90 Z1265 90),(R Z5381 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2116,(R Z6448 u122 122),Z2116,Z2116⟩,⟨(R u127 Z3045 127),(R Z7151 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,(R Z4684 u120 120),Z671,Z671⟩,⟨Z1470,(R Z5656 u96 96),Z1470,Z1470⟩,⟨(R u38 Z2356 38),(R (R Z6655 u44 44) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3242 63),(R (R Z7372 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,Z7698,(R u1 Z45 1)⟩,⟨(R Z888 u26 26),Z5047,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1817,Z5879,Z1817,Z1817⟩,⟨(R u49 Z2551 49),(R (R Z6847 u68 68) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3719,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u54 (R u24 Z1080 24) 54),(R Z5261 u96 96),(R u54 (R u24 Z1080 24) 54),(R u54 (R u24 Z1080 24) 54)⟩,⟨Z2009,Z6138,Z2009,Z2009⟩,⟨(R u63 Z2808 63),Z7040,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4096,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5412 u86 86) u120 120),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2154,Z6503,Z2154,Z2154⟩,⟨(R Z3094 u44 44),Z7193,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z706,(R (R Z4796 u86 86) u120 120),Z706,Z706⟩,⟨Z1509,(R Z5728 u96 96),Z1509,Z1509⟩,⟨Z2380,(R (R (R Z6687 u44 44) u108 108) u122 122),Z2380,Z2380⟩,⟨(R u127 Z3263 127),Z7444,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z7733,(R u65 Z128 65)⟩,⟨(R Z964 u87 87),(R (R Z5099 u87 87) u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1847,(R Z5989 u68 68),Z1847,Z1847⟩,⟨(R u113 Z2632 113),(R (R Z6880 u68 68) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3767,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1133 24),(R (R Z5325 u86 86) u87 87),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2038,Z6198,Z2038,Z2038⟩,⟨(R u24 Z2878 24),(R (R Z7077 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z576,(R Z4282 u86 86),Z576,Z576⟩,⟨Z1389,(R (R Z5458 u87 87) u96 96),Z1389,Z1389⟩,⟨(R Z2214 u44 44),Z6543,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z7243 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4889,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5763,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6728 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R (R Z7592 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,(R (R Z7759 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z983 24),(R Z5144 u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1911,Z6032,Z1911,Z1911⟩,⟨Z2682,Z6910,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1196 24),(R (R Z5360 u86 86) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2078 u102 102),Z6306,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2976,Z7121,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z620 15),Z4498,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1420 u26 26),(R (R Z5507 u87 87) u120 120),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2326,(R (R Z6584 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u54 Z3195 54),(R (R (R Z7286 u44 44) u108 108) u122 122),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u79 Z751 79),Z4924,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R Z2503 u108 108),(R (R (R Z6759 u44 44) u68 68) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3413,(R (R Z7638 u44 44) u108 108),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R (R Z7647 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4939 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1754,(R Z5829 u120 120),Z1754,Z1754⟩,⟨(R u49 Z2517 49),(R (R (R Z6774 u44 44) u68 68) u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3639,(R (R Z7771 u44 44) u108 108),(R u1 Z212 1)⟩,⟨(R u24 Z989 24),Z5167,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1920 u102 102),Z6059,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2694 u120 120),Z6943,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z455,Z3849,Z455,Z455⟩,⟨(R u24 Z1202 24),(R (R Z5366 u86 86) u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2083,Z6326,Z2083,Z2083⟩,⟨(R Z2989 u26 26),Z7129,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4544 u96 96) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1429,(R Z5602 u96 96),Z1429,Z1429⟩,⟨Z2342,Z6607,Z2342,Z2342⟩,⟨Z3219,(R (R Z7338 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R Z7684 u122 122),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4990,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨(R u113 Z2540 113),(R Z6833 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3688,(R (R (R Z7826 u44 44) u108 108) u122 122),(R u38 Z263 38)⟩,⟨Z1045,(R (R Z5205 u86 86) u120 120),Z1045,Z1045⟩,⟨(R u54 (R u38 Z1940 38) 54),Z6108,(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,⟨(R Z2750 u118 118),Z6998,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u90 Z501 90),Z3883,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1315 90),(R Z5396 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2133,Z6466,Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4716,Z689,Z689⟩,⟨Z1482,Z5683,Z1482,Z1482⟩,⟨Z2361,Z6662,Z2361,Z2361⟩,⟨(R u127 Z3251 127),(R (R Z7388 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3551,Z7708,(R u65 Z70 65)⟩,⟨Z917,(R Z5075 u86 86),Z917,Z917⟩,⟨Z1824,(R Z5954 u68 68),Z1824,Z1824⟩,⟨Z2594,(R Z6856 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u54 Z1086 54),(R Z5311 u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2025,Z6146,Z2025,Z2025⟩,⟨(R u63 Z2824 63),(R Z7052 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4192 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1341,(R Z5417 u86 86),Z1341,Z1341⟩,⟨Z2167,(R (R Z6515 u44 44) u108 108),Z2167,Z2167⟩,⟨Z3115,Z7219,Z3115,Z3115⟩⟩,⟨⟨Z715,(R (R Z4856 u96 96) u120 120),Z715,Z715⟩,⟨Z1520,(R (R Z5735 u96 96) u120 120),Z1520,Z1520⟩,⟨Z2390,(R Z6713 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3269 63),Z7453,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z150,Z3595,(R Z7740 u122 122),Z150⟩,⟨Z970,Z5128,Z970,Z970⟩,⟨(R Z1867 u68 68),(R Z6006 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2645,Z6891,Z2645,Z2645⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3794,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u24 Z1183 24),(R Z5345 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u38 Z2043 38),(R (R Z6214 u44 44) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2921 49),Z7099,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4303 u86 86) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1400,(R (R Z5470 u87 87) u120 120),Z1400,Z1400⟩,⟨(R Z2236 u108 108),(R (R Z6551 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7252 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4894,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u24 Z1617 24),Z5779,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2454,(R Z6737 u68 68),Z2454,Z2454⟩,⟨Z3324,Z7608,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7660,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z4945 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1761 u102 102),Z5833,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2526 113),(R (R (R Z6788 u44 44) u68 68) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,(R (R Z7787 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1005,Z5177,Z1005,Z1005⟩,⟨(R u54 (R u38 Z1927 38) 54),Z6070,(R u54 (R u38 Z1927 38) 54),(R u54 (R u38 Z1927 38) 54)⟩,⟨(R Z2698 u120 120),Z6974,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z482 u26 26),Z3860,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1235,(R (R (R Z5370 u86 86) u96 96) u120 120),Z1235,Z1235⟩,⟨Z2104,Z6410,Z2104,Z2104⟩,⟨(R u63 Z3019 63),Z7133,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4634,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1440,(R Z5607 u96 96),Z1440,Z1440⟩,⟨Z2347,(R (R Z6612 u44 44) u108 108),Z2347,Z2347⟩,⟨(R Z3227 u118 118),(R (R Z7348 u44 44) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7690,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5010 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1800,(R Z5863 u120 120),Z1800,Z1800⟩,⟨(R u49 Z2544 49),(R Z6839 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3699,(R (R (R Z7836 u44 44) u108 108) u122 122),(R Z295 u102 102)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5219 u87 87) u120 120),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1977,Z6123,Z1977,Z1977⟩,⟨(R u54 Z2762 54),Z7012,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4006 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1320 90),(R Z5402 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2141,(R (R Z6476 u44 44) u108 108),Z2141,Z2141⟩,⟨Z3068,(R (R Z7164 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z694,(R Z4740 u96 96),Z694,Z694⟩,⟨Z1497,Z5704,Z1497,Z1497⟩,⟨(R u38 Z2365 38),(R (R Z6675 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3255 127),Z7423,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R Z7717 u122 122),(R u1 Z89 1)⟩,⟨Z936,(R Z5081 u86 86),Z936,Z936⟩,⟨Z1831,(R Z5962 u68 68),Z1831,Z1831⟩,⟨(R u49 Z2607 49),(R Z6865 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨(R u54 (R u24 Z1091 24) 54),(R (R Z5317 u86 86) u87 87),(R u54 (R u24 Z1091 24) 54),(R u54 (R u24 Z1091 24) 54)⟩,⟨Z2030,(R (R Z6152 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u127 Z2849 127),(R Z7067 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4254 u86 86) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1366,(R Z5441 u87 87),Z1366,Z1366⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6530 u122 122),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7228,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z719,Z4876,Z719,Z719⟩,⟨(R u90 Z1532 90),(R Z5741 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2398 u102 102),(R Z6721 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3273 63),(R (R Z7469 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z162,Z3604,Z7748,Z162⟩,⟨Z974,(R Z5135 u120 120),Z974,Z974⟩,⟨Z1871,(R (R (R Z6011 u44 44) u68 68) u108 108),Z1871,Z1871⟩,⟨Z2655,(R (R Z6896 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z415 1),Z3810,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1187 24),(R Z5350 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2047,Z6219,Z2047,Z2047⟩,⟨(R u113 Z2955 113),Z7104,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4326 u87 87) u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1404,(R Z5486 u87 87),Z1404,Z1404⟩,⟨Z2241,Z6559,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R Z7260 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4901 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5785,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R Z6742 u68 68),Z2478,Z2478⟩,⟨Z3345,Z7614,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R Z7668 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R Z4951 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1770,Z5839,Z1770,Z1770⟩,⟨(R u113 Z2530 113),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,Z7799,(R u65 Z237 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5183,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u38 Z1931 38),(R (R Z6083 u44 44) u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6983,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨(R Z1260 u26 26),(R Z5378 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2112,(R (R Z6430 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u63 Z3035 63),Z7145,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4664 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1464,Z5652,Z1464,Z1464⟩,⟨Z2352,(R (R Z6636 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z7361 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7694,(R u1 Z41 1)⟩,⟨(R Z885 u26 26),Z5036,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1813,(R Z5869 u120 120),Z1813,Z1813⟩,⟨(R u54 (R u49 Z2548 49) 54),(R (R (R Z6843 u44 44) u68 68) u108 108),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3710,(R (R (R Z7847 u44 44) u108 108) u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1077 24),Z5246,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2004,Z6134,Z2004,Z2004⟩,⟨(R u54 (R u38 Z2773 38) 54),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u54 (R u38 Z2773 38) 54),(R u54 (R u38 Z2773 38) 54)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4038 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1328 90),(R Z5407 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2145,Z6494,Z2145,Z2145⟩,⟨Z3084,(R (R Z7183 u44 44) u108 108),Z3084,Z3084⟩⟩,⟨⟨Z702,(R (R Z4784 u86 86) u87 87),Z702,Z702⟩,⟨Z1503,(R Z5716 u96 96),Z1503,Z1503⟩,⟨Z2375,(R (R Z6679 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3259 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z113,Z3574,(R (R Z7724 u44 44) u108 108),Z113⟩,⟨Z941,(R Z5086 u86 86),Z941,Z941⟩,⟨(R Z1843 u44 44),(R Z5982 u68 68),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2622 113),(R (R (R Z6874 u44 44) u68 68) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3763,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u54 Z1096 54),(R (R Z5322 u86 86) u87 87),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R u38 Z2034 38),Z6174,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u54 (R u24 Z2872 24) 54),Z7074,(R u54 (R u24 Z2872 24) 54),(R u54 (R u24 Z2872 24) 54)⟩⟩,⟨⟨Z567,(R (R Z4272 u86 86) u96 96),Z567,Z567⟩,⟨Z1382,(R (R Z5454 u87 87) u96 96),Z1382,Z1382⟩,⟨(R (R Z2188 u108 108) u122 122),Z6535,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3125 63),(R Z7237 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z723,Z4881,Z723,Z723⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5750 u96 96) u120 120),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6725 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),(R (R (R Z7482 u44 44) u108 108) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z166,Z3616,(R (R Z7754 u44 44) u108 108),Z166⟩,⟨Z980,(R Z5140 u96 96),Z980,Z980⟩,⟨(R u38 Z1879 38),(R (R Z6026 u68 68) u122 122),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2669,Z6907,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z437 65),Z3820,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1192 24),(R Z5355 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2065,(R (R Z6276 u44 44) u108 108),Z2065,Z2065⟩,⟨Z2966,Z7114,Z2966,Z2966⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4360 u87 87) u120 120),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1414,(R (R Z5496 u87 87) u120 120),Z1414,Z1414⟩,⟨Z2316,Z6579,Z2316,Z2316⟩,⟨(R u54 Z3182 54),(R (R Z7273 u44 44) u108 108),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u79 Z748 79),Z4917,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5818,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2496,(R Z6749 u68 68),Z2496,Z2496⟩,⟨Z3357,(R (R Z7623 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R (R Z7673 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),(R Z4964 u87 87),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1787,Z5849,Z1787,Z1787⟩,⟨(R u113 Z2534 113),(R Z6829 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z247,Z3682,(R (R (R Z7811 u44 44) u108 108) u122 122),Z247⟩,⟨Z1023,(R (R Z5193 u86 86) u87 87),Z1023,Z1023⟩,⟨(R u38 Z1935 38),(R Z6098 u122 122),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2739 113),Z6992,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3875,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1267 90),(R Z5391 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2121,Z6450,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z7152,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z676,(R Z4700 u120 120),Z676,Z676⟩,⟨Z1471,(R Z5659 u96 96),Z1471,Z1471⟩,⟨(R u38 Z2357 38),(R (R Z6656 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3247 63),(R (R Z7378 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,Z7699,(R u65 Z66 65)⟩,⟨(R Z889 u26 26),(R Z5048 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1818,Z5931,Z1818,Z1818⟩,⟨(R u113 Z2570 113),(R Z6848 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3721,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1081,(R (R Z5265 u96 96) u120 120),Z1081,Z1081⟩,⟨Z2015,Z6139,Z2015,Z2015⟩,⟨(R u63 Z2811 63),Z7043,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4146 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5413 u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2155,Z6507,Z2155,Z2155⟩,⟨(R Z3095 u44 44),Z7195,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z708,(R (R Z4802 u87 87) u96 96),Z708,Z708⟩,⟨Z1510,(R (R Z5729 u96 96) u120 120),Z1510,Z1510⟩,⟨Z2381,(R (R (R Z6688 u44 44) u108 108) u122 122),Z2381,Z2381⟩,⟨Z3264,Z7445,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z7734,(R u65 Z129 65)⟩,⟨(R Z965 u87 87),Z5115,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1850,(R Z5990 u68 68),Z1850,Z1850⟩,⟨(R u113 Z2633 113),Z6884,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3771,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u24 Z1135 24),(R (R Z5326 u86 86) u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2039,Z6202,Z2039,Z2039⟩,⟨Z2912,Z7078,Z2912,Z2912⟩⟩,⟨⟨Z577,(R Z4294 u86 86),Z577,Z577⟩,⟨Z1390,(R (R Z5459 u87 87) u96 96),Z1390,Z1390⟩,⟨Z2229,Z6544,Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z7245,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4890,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5764,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6731 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R (R Z7600 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3632,(R (R Z7760 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z984,(R (R Z5145 u96 96) u120 120),Z984,Z984⟩,⟨Z1912,Z6034,Z1912,Z1912⟩,⟨Z2683,(R (R Z6912 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1197 24),(R Z5361 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6307,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z2977,(R (R Z7123 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z621 15),(R Z4502 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1422 90),(R Z5587 u96 96),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2327,Z6586,Z2327,Z2327⟩,⟨Z3196,(R Z7291 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),(R Z4926 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1723 38),Z5824,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2504,(R (R Z6763 u68 68) u122 122),Z2504,Z2504⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28999 ok28999)
