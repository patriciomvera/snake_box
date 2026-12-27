import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 7822176171160722800656) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 8855301948771138011194) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 8707709954294892953608) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 129754989961386) (lf 100062001020952) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605092925651) (lf 14967046156) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 972880883537641492) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 14161436819) (lf 14161436819)) (node (lf 66524279021593) (lf 102265856147496) (lf 66524279021593) (lf 66524279021593)) (node (lf 16846119123) (lf 1769663) (lf 16846119123) (lf 16846119123)) (node (lf 139105067245757) (lf 111062083518506) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361557) (lf 14362894422) (lf 10537361557) (lf 10537361557)) (node (lf 516155) (lf 7600923345159537033262) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1062972121699680338) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 16375513192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 9664462864) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513093) (lf 963883576398102606) (lf 15906513093) (lf 15906513093)) (node (lf 13577312605488510992464) (lf 1062924286098735112) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 92369446043676) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304852) (lf 122606686879780) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577880279) (lf 11140382756) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 864783498371137576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 7822284270745919422504) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 129754318340146) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 16912769148) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 116560715481146) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121098345) (lf 7231790284410349322248) (lf 8121098345) (lf 8121098345)) (node (lf 3408153) (lf 7748515319844572790844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 864776894657298456) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 1135039055815114848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896979) (lf 14093533196) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 89619861536784) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508531) (lf 10469769244) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771093) (lf 14496292900) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303956283609) (lf 16375513124) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 31337759301653) (lf 878304193461829676) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150620029098) (lf 117659287601196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 107759119622212) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 129754989428796) (lf 2023615) (lf 2023615))) (node (node (lf 2214830105) (lf 963875884313002048) (lf 2214830105) (lf 2214830105)) (node (lf 15369543813) (lf 13825212494) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 6789149491433807593480) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 972886384317087812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1116987273641295896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448465) (lf 1062924286098661384) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415253) (lf 7231871355800711905300) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114358941237384) (lf 107213926793240) (lf 114358941237384) (lf 114358941237384)) (node (lf 135801968320663) (lf 981870487116922908) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 12819251250) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 129749620686884) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 12214255651) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 9298086849239174463532) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 1004418179181199434) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 114362765934666) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 131952334995552) (lf 319523) (lf 319523)) (node (lf 7047012421) (lf 16107044960) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091621) (lf 115457848393736) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 118760544206918) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 94567664025616) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 8855365002464456196160) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 972885280778911752) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 3539313) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594852390) (lf 963875879145439256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605092909203) (lf 81370236092436) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 972885281584218132) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 981874339434151964) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 1826920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 129753781469226) (lf 17249050869) (lf 17249050869))) (node (node (lf 12684861589) (lf 1335392) (lf 12684861589) (lf 12684861589)) (node (lf 1564859) (lf 102266795671606) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 129749620686943) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 7305793459875714990136) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 864770299735310352) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 963886874932985940) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 114354578292748) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 94568469331996) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704738771155) (lf 1826852) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 936842186350477348) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910023) (lf 1080956280485314600) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 927833888658145320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 103361073111100) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 111063023042616) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 864791194952532022) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 131953878499386) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 666607518621007880) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391773) (lf 9002893916859104002108) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 102816082665643) (lf 819747494782369816) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223439) (lf 1004384089891045384) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 16375513100) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 878294295977984016) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 7084387479601361141788) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 134155384815652) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284696) (lf 1062950674377408548) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330320810210796666888) (lf 963877534184423468) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1548349) (lf 136350985551916) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 114362363281476) (lf 2105473) (lf 2105473))) (node (node (lf 2214797329) (lf 113260637192270) (lf 2214797329) (lf 2214797329)) (node (lf 6912925767) (lf 117661971955796) (lf 6912925767) (lf 6912925767)) (node (lf 68727060930661) (lf 7231889363602151653384) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162407) (lf 972891881875308612) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 12482723864) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 778252) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 101165002326036) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 1597464) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 94569274638376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 13154115652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 14496874534) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 1116987273641721900) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 1062960569982378058) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 115462680232016) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400995) (lf 138551552344160) (lf 1400995) (lf 1400995)) (node (lf 7047012361) (lf 138554572243056) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091565) (lf 134149546344456) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522863) (lf 972892982192259152) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 95667175669776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 8855401031261475225664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 7674737322161552801800) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3309941) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 113256140750872) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 1004410478975811604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 972891878654083092) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 878296496611885096) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136352328261814) (lf 136350717116456) (lf 136352328261814) (lf 136352328261814)) (node (lf 2072795) (lf 16376127604) (lf 2072795) (lf 2072795)) (node (lf 17249050813) (lf 7305793452179133595690) (lf 17249050813) (lf 17249050813))) (node (node (lf 270351) (lf 16107462768) (lf 270351) (lf 270351)) (node (lf 11806208975238779568160) (lf 117659958689846) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 9126903816) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 7674737348549831868472) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 9298113855443775946768) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 1135023662652194900) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507124990160) (lf 11408850956) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 95667980976156) (lf 133603213598867) (lf 133603213598867)) (node (lf 14295916693) (lf 107758515421220) (lf 14295916693) (lf 14295916693)) (node (lf 66528440295481) (lf 13153894436) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 878297596391964716) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 9298113868637915480104) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457250336) (lf 909834883244310596) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2105591) (lf 12348883000) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 864793393975787578) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 9127100424) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 7674755365147364638780) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 92365419511832) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412305) (lf 12818907144) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 107759119400972) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 13087408144) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 7600923335263932383260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248573974) (lf 1004410480183771174) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315055288) (lf 118760409694244) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269787) (lf 107213927219244) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 9150404810258172526636) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892515) (lf 122610043633734) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 129755526299716) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830161) (lf 1135020366734786638) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 138552693194836) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 765686710423339016) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309863) (lf 118760409989188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92918464454791) (lf 3342691) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 14362001432) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033483997203) (lf 108858027065356) (lf 50033483997203) (lf 50033483997203)) (node (lf 136905641320661) (lf 114359142055956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659219) (lf 131954482479128) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 7822194198753371848744) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354006221012) (lf 13557555274) (lf 136354006221012) (lf 136354006221012)) (node (lf 2072701) (lf 972885282792177702) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 102266258800686) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564549) (lf 118761215221840) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 134154378182736) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 756683904919994384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094281) (lf 864791190456238134) (lf 7047094281) (lf 7047094281)) (node (lf 16980484269) (lf 7674674271766769500168) (lf 16980484269) (lf 16980484269)) (node (lf 3326259) (lf 1062968273408983122) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 113259361976336) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663173) (lf 9150666030031676768320) (lf 1663173) (lf 1663173)) (node (lf 62129856946281) (lf 936823496263729160) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 131948912312344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1004417076045676564) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 118757188763668) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 13087604776) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 7822239234749645635624) (lf 1531963) (lf 1531963)) (node (lf 1745053) (lf 1004411580500721714) (lf 1745053) (lf 1745053)) (node (lf 16980484285) (lf 103366038880306) (lf 16980484285) (lf 16980484285))) (node (node (lf 778267) (lf 16644333688) (lf 778267) (lf 778267)) (node (lf 106115557171361) (lf 136351656640566) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 891787497707765768) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 936849884542795832) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 2483200005) (lf 2483200005)) (node (lf 101166412513416) (lf 9298239956233342550032) (lf 101166412513416) (lf 101166412513416)) (node (lf 113813078204559) (lf 1080983764853325914) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 13153894412) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376418857106) (lf 113260167282716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443449557) (lf 111057050353700) (lf 16443449557) (lf 16443449557)) (node (lf 13872528070710259417144) (lf 14093533220) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 102266124582956) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 945863680263340100) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 108864268189756) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 107214866743354) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 131954281152576) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 118756382900232) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 9002956967253887303740) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 819749693805658136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965201) (lf 909801897895477256) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 1062963868517138444) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512712200) (lf 89619862126608) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135802102669491) (lf 927827291588378652) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 12819185706) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615675) (lf 108858631045156) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 11677319203) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311917) (lf 864785692898099244) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990851) (lf 1099000917913403462) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 14497136710) (lf 8657969249) (lf 8657969249))) (node (node (lf 12953329809) (lf 117660831187030) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 14630518874) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 107761266884616) (lf 16175177963) (lf 16175177963)) (node (lf 3244331) (lf 1098986069003403332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756683911430455428) (lf 3309933) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884139) (lf 16643981336) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438002440724053245970) (lf 122609505796108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205973) (lf 129752305074196) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 10469269532) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 9150359772062875484200) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694859) (lf 13959422032) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619436) (lf 101166478721066) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10477894764999764770828) (lf 13826023502) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9298023808194401632412) (lf 11677728814) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676933) (lf 1099000918584492112) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1769576) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 702640713149677584) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979607051) (lf 1080963973644025910) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584211047) (lf 7231970428395444469768) (lf 7584211047) (lf 7584211047)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 756683908678221840) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537163) (lf 9298023806540972556346) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 7305793433487435923464) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 15839232173) (lf 1080963973643681816) (lf 15839232173) (lf 15839232173)) (node (lf 118211795902611) (lf 6980100108) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117027414004498644) (lf 9002857866071852417044) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7748434236364146507923) (lf 837759151358033948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308769138242404392) (lf 105564391079976) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14698569883) (lf 1769567) (lf 14698569883) (lf 14698569883)) (node (lf 16980599021) (lf 114360618450986) (lf 16980599021) (lf 16980599021))) (node (node (lf 12684861595) (lf 14631067738) (lf 12684861595) (lf 12684861595)) (node (lf 516151) (lf 8855301942174068244526) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 14496366687) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 134156257230956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 131951059927056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941713) (lf 981897974907617358) (lf 1941713) (lf 1941713)) (node (lf 13577380161132323242064) (lf 9932275724) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997286160605194) (lf 3375485) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 32439284424723) (lf 7084306414808068325404) (lf 32439284424723) (lf 32439284424723)) (node (lf 1531287650685190164) (lf 516132) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16577880247) (lf 828753594659684388) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558702747780) (lf 927848736896958504) (lf 116558702747780) (lf 116558702747780)) (node (lf 67623924949019) (lf 864783493874843688) (lf 67623924949019) (lf 67623924949019)) (node (lf 778331) (lf 1004411580903374904) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 103366441533496) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 16912449603) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 117660227125306) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642281) (lf 7305577260705321746440) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 972885284268572732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 85768349646872) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125265038) (lf 9298276037806919712880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896947) (lf 1769484) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 107212047581200) (lf 13892706439) (lf 13892706439)) (node (lf 31339772698647) (lf 131951865233436) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 14967046180) (lf 16443416773) (lf 16443416773)) (node (lf 141303956283577) (lf 882806686598234148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759301641) (lf 864785697394393132) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 119858310889516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 134153036005436) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 981890282822516800) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 131955220676686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 747672311913824264) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 891820485338775620) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 1135001672419213336) (lf 1417261) (lf 1417261)) (node (lf 132505178595473) (lf 81370235961356) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867109) (lf 7748380189865518874644) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114359947894926) (lf 286744) (lf 114359947894926) (lf 114359947894926)) (node (lf 7010591510958326464662) (lf 1080949679992864796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 12819300408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 101166210285606) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 12215148598) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 8855401020266358947884) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 118760812568650) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 14497169482) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 131954482479200) (lf 352291) (lf 352291)) (node (lf 4765294601) (lf 16643981408) (lf 4765294601) (lf 4765294601)) (node (lf 16175177957) (lf 14496628744) (lf 16175177957) (lf 16175177957)) (node (lf 3408175) (lf 1062968272603676742) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 127004935774343) (lf 7084324422609508073488) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772246155) (lf 9298086860234290741312) (lf 15772246155) (lf 15772246155)) (node (lf 16040943823) (lf 882780300735184904) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885902347) (lf 3178869) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 105559559241752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056162730178) (lf 122605478903828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147507) (lf 882786897804951572) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190509587) (lf 89620667432988) (lf 46731190509587) (lf 46731190509587)) (node (lf 136901614297257) (lf 119858042454056) (lf 136901614297257) (lf 136901614297257)) (node (lf 1794261) (lf 15839256684) (lf 1794261) (lf 1794261)) (node (lf 141304224719037) (lf 134151828045866) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 846764701413228692) (lf 786499) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564855) (lf 105565330604086) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1099008066416705644) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 7674728341350577111096) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 927820694518611984) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 981901273442500692) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347153) (lf 6979616780) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1140973579) (lf 3473789) (lf 1140973579) (lf 1140973579)) (node (lf 102816619585683) (lf 7600833263271384809500) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311307530389) (lf 101159298072612) (lf 119311307530389) (lf 119311307530389)) (node (lf 9150697582724241866934) (lf 11945787428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 1080971124227833896) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 8855364989270316662824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 1062952873400983612) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 114361557975096) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 100066497658934) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 136351925076026) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 9002677715489687502856) (lf 1925227) (lf 1925227)) (node (lf 3440925) (lf 972886383780216892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 96218878664843) (lf 864783491727163416) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965263) (lf 74773166325768) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 936852081955274764) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 837755299040804892) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 12819152934) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 936852081955274788) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428900450345598996) (lf 981879287706239020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026797) (lf 138550008840236) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 936857580520210502) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 115461874925636) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346521) (lf 113262784675918) (lf 4362346521) (lf 4362346521)) (node (lf 5839052807) (lf 14227865684) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930605) (lf 7305676339897124077576) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211559) (lf 936856481612562500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1677860873) (lf 3162467) (lf 1677860873) (lf 1677860873)) (node (lf 33538124898317) (lf 12885426200) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 103360468844556) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 103364025614356) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 105564055535640) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 6715389554328785485864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 14966882372) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846250171) (lf 11140923430) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 13087752250) (lf 14698111115) (lf 14698111115)) (node (lf 106115557073053) (lf 1135001672419639340) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852630117) (lf 1099000918181838922) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281792) (lf 14497218640) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 7047094341) (lf 138555109113976) (lf 7047094341) (lf 7047094341)) (node (lf 16175177901) (lf 7231952413996934955016) (lf 16175177901) (lf 16175177901)) (node (lf 3162419) (lf 118761215295568) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 100065222246416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027415749) (lf 1080969471202164800) (lf 14027415749) (lf 14027415749)) (node (lf 16040714415) (lf 972886380290555912) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971407) (lf 981901273039798296) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 1004411578487455764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 936830093333495828) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981044251920580612) (lf 11274616867) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136351858475176) (lf 138549740404776) (lf 136351858475176) (lf 136351858475176)) (node (lf 1794205) (lf 16375513183) (lf 1794205) (lf 1794205)) (node (lf 16980549869) (lf 882798992432857130) (lf 16980549869) (lf 16980549869))) (node (node (lf 778273) (lf 16107044931) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 119858981978166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 828737101985054728) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 972886383511781432) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 981863890047156240) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967751) (lf 9298239993616737894484) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837136) (lf 11945787404) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 100066027552796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 122608700391460) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077753) (lf 13288128548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 11543085091) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 1080956277062631464) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922144) (lf 1004413780731969604) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 129754720993336) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 927843788759089210) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 828737101985251336) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 972891881338437692) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 1116985074618007576) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 14966390792) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 118760543928332) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389073414974177288) (lf 837759150552727568) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730988573316399126) (lf 864776896805077020) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 1004418176765280294) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 107759119400996) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1946378259) (lf 1080958479508570156) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 837764095133827116) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 108858631249990) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 134153572876356) (lf 8658034801) (lf 8658034801))) (node (node (lf 6510092321) (lf 116559172075604) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 14362083414) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590572) (lf 8707628889501600137224) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326247) (lf 1062968272469459012) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92918464454789) (lf 3211625) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723173) (lf 14630469656) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026216531) (lf 122608834625548) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664576213) (lf 115458653700116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 138549404860440) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 7895981175048344272936) (lf 66524816023607) (lf 66524816023607)) (node (lf 16644776150) (lf 13556768842) (lf 16644776150) (lf 16644776150)) (node (lf 68727732084845) (lf 9002893904764476096550) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 13087801408) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044787617948) (lf 105564793733166) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852564517) (lf 122610043715664) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 14093713490) (lf 3219847) (lf 3219847))) (node (node (lf 10773348921001831055364) (lf 9663873040) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857751449608) (lf 8855301946572114755638) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 9298240007368016167084) (lf 972878683709046792) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359031) (lf 1098997070428012626) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 116557896908816) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906463941) (lf 9298239982621621616704) (lf 15906463941) (lf 15906463941)) (node (lf 70926084186217) (lf 9002956938666584981512) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 136347495694360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 81370840555540) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 1062968269248233492) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 878301994170105896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67624059232307) (lf 819747497601056808) (lf 67624059232307) (lf 67624059232307)) (node (lf 2072733) (lf 936846585403932722) (lf 2072733) (lf 2072733)) (node (lf 9445872513900345131196) (lf 107764085456946) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188431) (lf 16643981379) (lf 188431) (lf 188431)) (node (lf 141300197728441) (lf 138550679928886) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161895) (lf 74773770108936) (lf 7584161895) (lf 7584161895)) (node (lf 3293461) (lf 118759604682808) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 756690501989793816) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532684431) (lf 1117012562409160794) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 13288128524) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 116558702215196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368533) (lf 114355585286180) (lf 14564368533) (lf 14564368533)) (node (lf 136905775554777) (lf 1769508) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 105564659515436) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1004418178778546244) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 114361826410556) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 1080971125435793466) (lf 1826959) (lf 1826959)) (node (lf 6778691653) (lf 136352327729216) (lf 6778691653) (lf 6778691653)) (node (lf 15906726091) (lf 74773770305544) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 118759873118268) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 864785690750451736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 1004417075240370184) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 14496366604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059465) (lf 1080953530431176720) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 954848889352650780) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 14966669354) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255135803) (lf 118761215098916) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 11678277678) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 8855301941074556616748) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 936859779543466058) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 13288407110) (lf 8657969217) (lf 8657969217))) (node (node (lf 105563922071696) (lf 119857706958938) (lf 105563922071696) (lf 105563922071696)) (node (lf 1035945575395639430) (lf 131956025983066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873069) (lf 108860778528776) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260715) (lf 972888583474593862) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92368171745412) (lf 3342701) (lf 92368171745412) (lf 92368171745412)) (node (lf 12617883818) (lf 16912449560) (lf 12617883818) (lf 12617883818)) (node (lf 102158438020455122562727954) (lf 115455096930316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 134150351650836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 9297933724652820332584) (lf 35737953443865) (lf 35737953443865)) (node (lf 12765696389844703002650) (lf 14966980688) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 103365502009386) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10478020867438799962132) (lf 14227767331) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1135011022429847708) (lf 131953073193006) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443547845) (lf 118761349439570) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 15839461484) (lf 3293443) (lf 3293443))) (node (node (lf 56628540137479) (lf 6346436645261274316816) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519692063694914) (lf 1116992771199860790) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 7305757404690416893960) (lf 7584211023) (lf 7584211023)) (lf 3178809))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 8855193839290336739344) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772278987) (lf 954865382027067450) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 7674728314962298044424) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (node (lf 133604958691475) (lf 129749620613132) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135041812513980628) (lf 7305793440084505690132) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 113260972589096) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138003407855819) (lf 1564776) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180221) (lf 14496907306) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638229) (lf 14631329882) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 927837187193028654) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 129756868477023) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 972885283597484082) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 136349106503696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1941701) (lf 1080977167783559246) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323209296) (lf 882786895388639244) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 63225878470707) (lf 7822176177757792567324) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564368595) (lf 1564708) (lf 14564368595) (lf 14564368595)) (node (lf 16577781975) (lf 91266444738596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 92369916264488) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 9150449844055423057960) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 101162049855544) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 107764488110136) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 119859250413626) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584161833) (lf 7674512142180183867400) (lf 7584161833) (lf 7584161833)) (node (lf 3490073) (lf 882808888037507132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 107762072748165) (lf 3293523) (lf 107762072748165) (lf 107762072748165)) (node (lf 90068884478223274941366282) (lf 774711497837576216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 74773166129160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 851980) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 734172510832263184) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508519) (lf 136349911810076) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295802005) (lf 6980100132) (lf 14295802005) (lf 14295802005)) (node (lf 136905641107641) (lf 891813885987192868) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759285257) (lf 927836092177694764) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 11543511084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 1062972120760156228) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 108864805060676) (lf 1958079) (lf 1958079))) (node (node (lf 4362346525) (lf 105564055797824) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 136353267253326) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 93467615510536) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 8707755023276515573828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293831) (lf 3490145) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538124898341) (lf 11677319192) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948497) (lf 6375637004) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 9002758786880050085908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114359947894920) (lf 1335320) (lf 114359947894920) (lf 114359947894920)) (node (lf 9076653869361651925158) (lf 1134992876326617116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 12617244732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 12214362166) (lf 12550627475) (lf 12550627475)) (node (lf 103916399599773) (lf 8855419034664868462636) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852597349) (lf 122610043666506) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 13556842570) (lf 17249018097) (lf 17249018097))) (node (node (lf 417827) (lf 136352529055840) (lf 417827) (lf 417827)) (node (lf 7047094343) (lf 16912449632) (lf 7047094343) (lf 7047094343)) (node (lf 132507057823917) (lf 9127657480) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457327) (lf 1062958370959196230) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 774698307187736592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 954868680561950784) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 8707745983091911983112) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3228021) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 1080969471201902616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8043744303020015894674) (lf 12819005460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 972886381095862292) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944596496389) (lf 1134996726765027356) (lf 15944596496389) (lf 15944596496389)) (node (lf 136902151184553) (lf 11275075624) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980336853) (lf 15838576735) (lf 16980336853) (lf 16980336853)) (node (lf 17249050861) (lf 7674692304856976687146) (lf 17249050861) (lf 17249050861))) (node (node (lf 270363) (lf 1597536) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 113261912113206) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 74769206706184) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 972885284000137272) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 8855364976076177129488) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100949364644900102929465358) (lf 1080980466318442580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837136) (lf 129749620129804) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973575) (lf 3506557) (lf 1140973575) (lf 1140973575)) (node (lf 133603213631667) (lf 774704904257503260) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295916741) (lf 105015708942372) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 12348489764) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1116985074618228776) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 954855486422417448) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 891820484734795844) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 115461069619256) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 107214598307894) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 138550948364346) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 747672307484622856) (lf 7449976939) (lf 7449976939)) (node (lf 3473693) (lf 891816087292264508) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 129204361732267) (lf 927833887449874456) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465169) (lf 122604673597448) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 891820483057057804) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 10939924496) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 8855274910680699322396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617996332616565440534) (lf 1004400584578973734) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445854497302812229816) (lf 118759872757796) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330428900450345598984) (lf 981891932693938220) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 7084369473998944649260) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 1004417079401119814) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 14497120324) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830169) (lf 1080977171206242382) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883271) (lf 131955623329876) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408036) (lf 7674611221371986198536) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227943) (lf 972892981386952772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2751602697) (lf 3228003) (lf 2751602697) (lf 2751602697)) (node (lf 59927477723179) (lf 13825064984) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757764691) (lf 107758515421196) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936101522781798484) (lf 107762072190996) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 10939531288) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 7084324435803647606824) (lf 1515577) (lf 1515577)) (node (lf 14564376788) (lf 13289119814) (lf 14564376788) (lf 14564376788)) (node (lf 16846119099) (lf 828753597881057318) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 12885426211) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472877) (lf 9150666019036560490540) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693637) (lf 945870277333106768) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 13959495760) (lf 3162371) (lf 3162371))) (node (node (lf 10773096719422698307588) (lf 1135039058432458864) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436383241) (lf 7084387493895012302902) (lf 5436383241) (lf 5436383241)) (node (lf 16980484325) (lf 7305739390291907379208) (lf 16980484325) (lf 16980484325)) (node (lf 3277107) (lf 1062968273274765392) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 102264245534736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712331) (lf 1116998268757999680) (lf 1712331) (lf 1712331)) (node (lf 8855513644349823500462) (lf 891787499989942280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 1135023662652096536) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 909808494965243924) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 972892978165727252) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 11275624488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780456) (lf 7084369471799921393704) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980336797) (lf 882803389875388466) (lf 16980336797) (lf 16980336797)) (node (lf 139104664527037) (lf 891806191687614506) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221207) (lf 16107724912) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 12214599734) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 846751500762972168) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 891813888269008952) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 12349415590) (lf 1080943082923098128) (lf 12349415590) (lf 12349415590)) (node (lf 114912858267791) (lf 9298276022413756923988) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663541456) (lf 12348489740) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322978) (lf 102265050841116) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 108858027065380) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515496) (lf 13556596772) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 11544059948) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 95669054717996) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 936856481008582724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 134152767569976) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 927848738104918074) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 119859653066816) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 882780298319003656) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 8707800054874742849596) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 1134999473395925016) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096337) (lf 1004410478170505224) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 108858631045132) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512728588) (lf 864780748316999696) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957927) (lf 8855301932278463594524) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 122610043371558) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 1062957271447273508) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 1135001675037114412) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 8855274919476792344620) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 1062958370959122502) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 111063962566726) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813393) (lf 116561319559252) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 131955757547606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314358828) (lf 101164197019656) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424553) (lf 1098997069488488516) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756683911430455428) (lf 3178861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403915789) (lf 786456) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618214931) (lf 111057050353676) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028069) (lf 14496727060) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 774711501327269928) (lf 31339772715033) (lf 31339772715033)) (node (lf 16644776148) (lf 14966931530) (lf 16644776148) (lf 16644776148)) (node (lf 70926889558125) (lf 972891879862042662) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537051025421) (lf 13825064995) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135012671898730668) (lf 116559910174766) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6778560549) (lf 114356189388880) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 129756465823826) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923200854310916) (lf 79171279847440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477237857751433224) (lf 9150449851752004452406) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1957999) (lf 828737105206640648) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 1098993765584797778) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 117657408552976) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941707) (lf 954876377143345230) (lf 1941707) (lf 1941707)) (node (lf 62129722695761) (lf 118756383457288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 1117024657037197336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 1062930883168428052) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 1098997066267262996) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702747794) (lf 837761900606865448) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064422427) (lf 9150404808059149271080) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553096568988) (lf 118759201955890) (lf 138553096568988) (lf 138553096568988)) (node (lf 1056891) (lf 114361155321906) (lf 1056891) (lf 1056891))) (node (node (lf 778263) (lf 16644595832) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 105565599039546) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274537) (lf 1062924286097981448) (lf 7047274537) (lf 7047274537)) (node (lf 3326229) (lf 7305793462074738245692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 12349415560) (lf 774704900767711256) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092566125297862) (lf 1135026961187078234) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 13556596748) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 115455096930340) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554745) (lf 852004) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 878301994438541356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 113261241024556) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 118760409915460) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 14497054780) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 1135009371618508858) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 138551351017536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1062924286098178056) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 1098997068951617596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 927836086473162776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078771728) (lf 122610043125768) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 129749620686860) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817673) (lf 1134996725959720976) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1004410480452206634) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 1062963868517138468) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 11677491246) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 9150449846254446313516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1597603) (lf 1004417079669555274) (lf 1597603) (lf 1597603)) (node (lf 8657838145) (lf 129755660517446) (lf 8657838145) (lf 8657838145))) (node (node (lf 1335331) (lf 119859854442586) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484331) (lf 111059801817096) (lf 16980484331) (lf 16980484331)) (node (lf 3309867) (lf 972891882009526342) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92368641532038) (lf 3285391) (lf 92368641532038) (lf 92368641532038)) (node (lf 129754989961386) (lf 864791188308672536) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438020456222074355730) (lf 122609640030220) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 972875385979420692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 95668786282536) (lf 66524816023593) (lf 66524816023593)) (node (lf 12765696389844702937114) (lf 14094426194) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020102025499227553852) (lf 107763548586026) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10478020867438799962124) (lf 14227767363) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1135012671898615964) (lf 136351119769646) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 134156258156740) (lf 115455701016658) (lf 134156258156740) (lf 134156258156740)) (node (lf 3318163) (lf 16376332404) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 92368640737296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 9150666024534118629430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 972880882732335112) (lf 7584210991) (lf 7584210991)) (lf 3309881))))) (node (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 100616656707719) (lf 9150341744470226436112) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 927847082797678656) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 7748515291257270468616) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 927847081589604376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410953375891) (lf 134155384815628) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748884) (lf 7674728321559367811092) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 15944596496403) (lf 927831143905607708) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719529) (lf 116559507521576) (lf 106115288719529) (lf 106115288719529)) (node (lf 138003407855771) (lf 852063) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598973) (lf 11409358890) (lf 16980598973) (lf 16980598973))) (node (node (lf 12684894365) (lf 786467) (lf 12684894365) (lf 12684894365)) (node (lf 1581247) (lf 9298113871936450363438) (lf 1581247) (lf 1581247)) (node (lf 7986798663) (lf 129757339123820) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 972880885953560632) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 138548129792016) (lf 57728185999397) (lf 57728185999397)) (node (lf 129756332376260) (lf 8043744303011894837332) (lf 129756332376260) (lf 129756332376260)) (node (lf 13577380161132188991568) (lf 294924) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9887652997286160605188) (lf 3416479) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11289920813158002606098) (lf 9297915703657241051164) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311307530437) (lf 778276) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 11408850980) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910035) (lf 107213658783784) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 9298023796645367906344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 909830485197799484) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 108863999754296) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 837769597188259894) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 12483035194) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 7748299118475156291592) (lf 8121032745) (lf 8121032745)) (node (lf 3522841) (lf 8707746011679214305340) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3342675) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 11274616856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 666607518017028104) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 15838576652) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 756694357259911184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508503) (lf 138548935098396) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416725) (lf 129749620613156) (lf 16443416725) (lf 16443416725)) (node (lf 141303956054201) (lf 101162049536036) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84626873552489231146975240) (lf 927848737165393964) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 131952938975276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1099000917779185732) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 111063828348996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830173) (lf 1135012670153392192) (lf 6509830173) (lf 6509830173)) (node (lf 5839118407) (lf 138552290541646) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930667) (lf 6936741458422261956616) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326245) (lf 972888583340376132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741897609229) (lf 12214255640) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955422773392) (lf 1564684) (lf 131955422773392) (lf 131955422773392)) (node (lf 66528306045013) (lf 93468420816916) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1204243) (lf 548888) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 6420241649148895789096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 13154902084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 114360350015526) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 13087719478) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 1080958476085887020) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 111057654505546) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 129755928952906) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368227) (lf 138549404860512) (lf 1368227) (lf 1368227)) (node (lf 5436399625) (lf 136355548954736) (lf 5436399625) (lf 5436399625)) (node (lf 16980517101) (lf 129751499767816) (lf 16980517101) (lf 16980517101)) (node (lf 3506479) (lf 118760812642378) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 9297933711458680799248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129206509461643) (lf 9298113881832055013440) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 9002893888271801679880) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1116998268757737496) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 14966489108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 891794097059708948) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 774711505823563816) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532897448) (lf 131952670539816) (lf 105565532897448) (lf 105565532897448)) (node (lf 14698586269) (lf 15839518828) (lf 14698586269) (lf 14698586269)) (node (lf 141304224653501) (lf 8707709972986590625834) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270359) (lf 16107044899) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 765686706262343688) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 882806689014251576) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 954842292282884112) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 100949364644900102929432590) (lf 1117009263874277460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 11140382732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 3539325) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 8855211860285916020764) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443416787) (lf 103360468844580) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393785) (lf 12616957988) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691175955) (lf 1134999476013858856) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648923) (lf 8855392010868080934952) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337444088922192) (lf 1004411581708681284) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2105595) (lf 14497022008) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1080963977066709046) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 113262583201856) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 765686706262540296) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 8707755018878469062716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 954855485616750616) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192783) (lf 1004393985495842824) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 118760409694220) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 9664225296) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 9297996768450533867548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 1004403883113906214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1121531563521802424) (lf 891820483057057828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330428900450345582600) (lf 94568939520044) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 819749696624312364) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 1004418178912763974) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 13154189380) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 136353669906516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 972870987127537672) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260711) (lf 945863680867319876) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2751668233) (lf 3309923) (lf 2751668233) (lf 2751668233)) (node (lf 59926403964941) (lf 14227767320) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026200147) (lf 122608700391436) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028083) (lf 108861583835156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 13087014936) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558569) (lf 7600833269868454576168) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354006221012) (lf 14966898758) (lf 136354006221012) (lf 136354006221012)) (node (lf 9298289549712696230074) (lf 7748515307749944885286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 12886237248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 100067235512366) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693605) (lf 1004418179583852624) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 129756331606096) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923201055662114) (lf 702640708586242064) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7046995977) (lf 7822284278442500816950) (lf 7046995977) (lf 7046995977)) (node (lf 15906676909) (lf 7453313342881852227592) (lf 15906676909) (lf 15906676909)) (node (lf 3309875) (lf 1098997070293794896) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 105562780467216) (lf 1384489) (lf 1384489)) (node (lf 15906513099) (lf 1135012667535917120) (lf 15906513099) (lf 15906513099)) (node (lf 1974385) (lf 8707754990291166740488) (lf 1974385) (lf 1974385))) (node (node (lf 909820593553129611) (lf 3424633) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 855780147877691534) (lf 119853210615832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 936830092729516052) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 945837292588253204) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 11274838056) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261800) (lf 7600878305864728363048) (lf 136352328261800) (lf 136352328261800)) (node (lf 2072789) (lf 1004410480989077554) (lf 2072789) (lf 2072789)) (node (lf 16980549821) (lf 972891880130478122) (lf 16980549821) (lf 16980549821))) (node (node (lf 221199) (lf 16643981347) (lf 221199) (lf 221199)) (node (lf 11806492703664705568800) (lf 131953610063926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1108016365720617126) (lf 882780298318807048) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178773) (lf 972891881070002232) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 11342758024) (lf 1134986279256850448) (lf 11342758024) (lf 11342758024)) (node (lf 131405532717255) (lf 981902372954128470) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663525072) (lf 12616957964) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 105563585773596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564368581) (lf 122608834625572) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710259515448) (lf 13959299108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 11543273516) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 100067101294636) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450596896) (lf 1004417079266902084) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 107764756545596) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 102265520914490) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 12885688384) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 891787497707962376) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 9002947960054632546364) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 129205167022219) (lf 11543085080) (lf 129205167022219) (lf 129205167022219)) (node (lf 6510223377) (lf 1004411577682149384) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 118761215098892) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728584) (lf 927831143100301328) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107957911) (lf 9298023790048298139676) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1099000915765919782) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615707) (lf 118760543928356) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 1135014320024813612) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 7600923344060025405484) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925283) (lf 1062972120894373958) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 114362497499206) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329821) (lf 117658683703382) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 136353804124246) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091627) (lf 103363220307976) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162411) (lf 1062957271447568452) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 79174032212100) (lf 79174032212100)) (node (lf 59927477723149) (lf 16107044888) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 114355585286156) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028053) (lf 9932963860) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 8855211866882985787432) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 13960208464) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 9002956955159259398182) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 13825761358) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 119858445107246) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 1062963868517261392) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 134154512400466) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 8707691939896383438856) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 129756868477032) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 119856431841296) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712325) (lf 8855392031758801862734) (lf 1712325) (lf 1712325)) (node (lf 111225898279995991999184976) (lf 1062968268442927112) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 6346436651858344083484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531270608053633044) (lf 1062972117538930708) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 1098959680724336660) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558232961156) (lf 878304193193394216) (lf 116558232961156) (lf 116558232961156)) (node (lf 67624059232299) (lf 7600923341861002149928) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826911) (lf 97863514972210) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 14496972850) (lf 1056879) (lf 1056879))) (node (node (lf 778255) (lf 16912449571) (lf 778255) (lf 778255)) (node (lf 1153027620231151800) (lf 113262180548666) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642341) (lf 81372987424776) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 7674728343549600366652) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 10469212184) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 1117024657037197408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 13959299084) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 92369916026920) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 122609640030244) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 15838576676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13745439023113) (lf 837764099630121004) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 116559775957036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 122610043617348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 12617318460) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 927847087293972544) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 116562057658446) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 94564442800152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948559) (lf 74773770788872) (lf 16174948559) (lf 16174948559)) (node (lf 66528306159701) (lf 9932406804) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 87970662170760) (lf 107213658325016) (lf 87970662170760) (lf 87970662170760)) (node (lf 100617327796375) (lf 963856088607408156) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1062972119015325738) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 14496366628) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 13087653934) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187757) (lf 927836087681400876) (lf 106115557187757) (lf 106115557187757)) (node (lf 8929278100447367282850) (lf 945866978798223434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 134153707094086) (lf 17249050873) (lf 17249050873))) (node (node (lf 303139) (lf 1135026963804553306) (lf 303139) (lf 303139)) (node (lf 5436399685) (lf 138553095848026) (lf 5436399685) (lf 5436399685)) (node (lf 15906726061) (lf 114358336749576) (lf 15906726061) (lf 15906726061)) (node (lf 3326251) (lf 936857581124190278) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92368641532036) (lf 3375473) (lf 92368641532036) (lf 92368641532036)) (node (lf 15839109290) (lf 954863182198259736) (lf 15839109290) (lf 15839109290)) (node (lf 120410953392339) (lf 14496292876) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863588) (lf 7674692292762348781588) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 100066832859176) (lf 66524816023577) (lf 66524816023577)) (node (lf 14698569931) (lf 14966997074) (lf 14698569931) (lf 14698569931)) (node (lf 16980599029) (lf 108863060230186) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386186389) (lf 14228676692) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 138550143057966) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1062964968028889170) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 15838576744) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120682653817520134) (lf 7600815242275805528080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 864793389479493690) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 846751503716155400) (lf 7449927727) (lf 7449927727)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p32714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14841c08155208e02a406f51138296444643087a391321e8a14dc20d0426163c14d510f81ee0482886c297018202e403a47b58f6a0682885c54d0cfd1f5644c87d48feb22643fa5109912219aa883c6090c5d39960b0818a9123207c4484e619cc23992882c1d70745440e2c986ca8baf175c2f0855e852b1d1c14a81bca203017c2ca83dca1ff030405e8026a1fb153c00d8210a1ef14843ae85329ddf1d740878a7d213643da74ac34d1f71398e731849b092e3a22731ce95093a3f32247c3b7091d39867308e63093a3bba730c49b092e398287dc3571f7143e61c680b9024543de0e2834d21eb05540bd4fcf893a126c7e750f3838e21a40bd87b1902e1ec2878c17b04ee05e27dcc1d321e13ea60ad86db08d613ea77bc6e306813bce84981788a6f148429b43c380820f0a58ac6050c06157a542c861112f226444b4a7d8a42071c2994a4b94fa2a1452582f314912a1617f82f9162929f618082f705fa29f2247c659091d294e5428a529ccb399477b84991de53a0e7418fb909323ea27bbcf531cf612647bb448f8202123a878c5210eba14cc845900ea1df0ed42e1855e97eb153c00d821286870e241a14b1d8b66021429f824510e21f7e40487de950b2a1417d82f116392a1659282f517e9294e5428a5305de2a3a876c013003601d2875d0e321cd43a629584eea1cf014c10950e58a5214ac24550e38b26163c3a342a783ca0a9a870c2771c4d437e3718342a1071d8484150dd8ec60e82816c3b7091d1f8601f807a8f0340b43f04589815e0a32164c5890c860b2429f81ff0f0221c21a2c3890689436e1c486e3068943662e1809504bd435e0ea80e2853b0e3414e50d5870e075c1ce50d385324346308860d0abd433e0f18085048d43368668fd107d23f023ebc26f0fad43361f783e31fc1432e4398782a19343248658b8b05fe2e62865c2f105f22eea864ca7914ce0bcc53550c78e721cbc36850c58e9a1bea861c3890c96193c1a35029875a16d481490bea18300dc85e50bf83c6023412350bd8ada0ef23ebc56d0b660ea40f18085006e091c3eb83bc903f216c40f5013a082044a3cdc85b0f3521b638b87d989721a023cec8090f391f362a5854d0ddd1e462a185450ddd1a4e2ca9012825f116c0e887590a4217f41c280af0632217443188b3110a1ecc3f088b10f22220c85d828d01aa035c3118625047e160c0248085005616cc2b182470fba1f6442d88930ef621b43e680090a7e07fc097869303421cb40a886d5068942ee2fe8385015e0a2a85cc8a5114e220285bc0b901c542d61b790b38ec60e8a1cac74f06fe074c1ac8394a16317f42e58622a15f1d441c945358a421d6422d8534a15b07641d1506b810a41aa421c56b108542ae2b785b303c6021482b824510e61ef2854d0990ebe1d1a3f5c08d0489039644f87ea81c303940d380e0a14f040424942cf87060b3a843c37f210d429616a9012a147009c80b82af05cd4286405909f91661f8284ec5210a6a05e484dc85f0f53229c3d450998dbe1b742af50979d6e3b9c10d8dde8423079c108501383ce404a1d2c3870ece0c241d25095870e0e92849c19701a942460ab84fca11f17f431244418a5a0314220508d8a42074c84385352117204c432c86710c942261b6871aa10f074c1cb508587121bac841c6030e8d420629483890dda1d1a83fc65902020ada83ec0b920f7076406f50658a7e41942e950798ad207ca83bc0910aa2153c2a5826102ca009a83ac6090c651b4e13981f48d9f1b4c39886cea0e721dc3e05071909a22cc3cf506f87de3e32836c22903e141ae01580cd014141a62a3854107b1419e29f906590ea227c4355063847e09fa82bc1df006a415a830c27520bf187482ec5b10b9d416e1f08f8ca0b30ccc0de481b903621de4498876a0a705c408d47d7a0a61f5a82bc27503e94156354813b05cd20a64149053913e2062828c015001a01da827c571007612741de504d893603b408a504b8ae607d2824c6a902761392823c1c7034214cc3d988b310b9411606b88a5114e1e32821c11520831f0c3ccc87d0f3140fe414889f0f0540f60a6903b8d72226e3d28867113540e6260807ea06f117c81ac6070c6517560d381a5053a1cfc17441238c120a7208ec38302561a4416886b90fe622cc44a407f8246003c08e407d80fe002c03e45d18baa14e42e8463781e60462318c6310e6618da819c5b10ba503ce07980f1037911063098440a0630e3414d502f8a5a184c22247d38a5a11023c0c7810fa540b6459887e9047227c414476f8ede208a439c89f0fad210e37b85d28ef31de442147738ee621ca3f6c7790fd940ae4158893108140a61ff90278efa1f72450c5d3105f20a444f88748f9722843e54297871a0a5a3bec77d105d40963a986b68f93227c3e447fb8f92227c3fd502387620f0a810c0f70956048280fc0d9203b218c80dc8850f21406609a8139004d405e09b8133004d0e8e1c383a2a02b02bc06b501380be084a808c36103ae0e8a807c37f0729403607a82b68d0f01c40398026819f027406746818d0e1514340500b9c6209d478450099c4e3afc1378ea6a00f079c1478258a00b09d47244e1387c20fbc709500385aa0c420f8c1df03e140060f3854d055a08527ffcf410c3a3cfa7fec05700b606f27fdc26d04e63a9a7fcc1d30725) (ReplayFast.packedGroup 6 0x422c29b5163816210b28a8d15114f14586223846508c22f9c5e285a50eb217ec8afd14b0c4945465f18b11158a4544116515d8bce18c28adc15502f945460e3871922a2446c298875908922f9c81b8bc4a2a3071c1a4885f10d21ea440a915117760d8c5d5815502f6043c8acc517179d45463ae9150a2af205444447a18f521e828aac7a5102542de0cb8328845b42dc1a4822d03ae2f8c8a9cfb9177508b653c8beb16220d245f1874f039a446c4348815045a2eec8a8c2fb102d08b65f58be30e9e29e40e6911b10ba1ffc43087d50f462c4403790b706920d845d586d9212a29e458882ed062605340928195025a0c9c5eb82a10d5208b40fb82eaa29f11ac27d514d978a16942fd8624a29714dc8a3c865110d44d686980d6a16f44d485b9146a29320cc3c55147962229e45dd82fb1d5945163049030a16f2c4453c9135212a076403e90b6a287184c81851418a6e111c22a844917ce2f142f59034a27f217c447885d0ffe0d241af8bab02aa1b6419486fd227b08fc2e2827ea2771eb40be513585da44d289cc0d721a618923d6d01b0f5944d65888a7900de2b140e08beb06922f8c3a7911b1d76218442e885f09ea21b489284a50f4621443d4888f092a3b0472f8eb9029a18f40868107032a04a489a817ca26f1de440e5135979e1d3c4cd89970a162f7436b88850df6412c043866b10fa1dda899c6d709f542e685c86fca263446c897c6fd225b223c42f512b8a6a44a680e80d6a24f088c75e47df8fbe1eea892c4bb00fd448e3bf885ca24301a404e80d8a23f075c84a511d809e01440de501f88b6407c29a50eb834221c2870c0d50c46434e3ca8888a17b181c22150b783b228940348db0a16302c406b50af9d6215c476050ab8e9e446a851c4971cd942767228f7f04de3c1a848c8830c4542363048298a107201c43450798202196415c506b8016005c090504b8df615ac37e412f871204ba14ac38d05292c760f18b1ca08f0e2c85150298a42411a14dc1e705350b260f082c89ff30e348694fa983ce43aa529c1c7213914ce3aa853294971d3485848bd86fe423208ec2f90239033e0e180ce9177075c85b48b98a463ea236fc6df210522de0469028916709cc8704589870a1622453ca4b14a522961bf90ae913f0ea485e489984ea42aa3f5c5b50fd5224e137906a910b148c84845d583521752433c0392095216e0ef907883db077c0f6439786fe0e5a145c3850515091e0f18246848b078c1224857839e4052168c38305a107fe0f081fe83fb07840fe428d870a0a32143c385050d0ffe1d683fe85a70e0c16942cd87060b32144c385051107ce0ef81f283df077c0f741f583be07d2154c1e50551205e1bf8ff887270dfc1c9439186fe0e421dec3a9077911e61d78478879f0eac1e74477875e11da23ec3af08f913f629184fc885b149c21647b7902e1eda40ac8171029201e40b88068ff3205c3fc47e9902e1fa23d3c8170f4d1e5640b87948343219c0d047af90ce1eba41cc8671071202643388568f27219c3c947a590ce1e92004c80900111f1e40487c68f1320243c447f190121fc23bdc85b0ef51e1e42d8786908b216c4224883910a220a41bc885106d209e44288268fcb22143f2484b9132212a427c899109d209644c8824911f229c4524853914e214a424c8a710912006453880090d722cc435477f91661dfa428c8b310a12136459884c906722cc41947ff91661ffa3f9c8b30fe521f643e888e9057224c415478591261e1229fc89f0a7d1db644f876c907f227c41f472d91721cb245ac8bd0e5922c645a872c90e322ec396486f916e1cb2435c8b10e5914fe435853e8f7721c429f47b990de14fa0d0c7b903411ede3dd81a08f671edc0d0477f8f660682004c77f00111dee3bd80088eef1ddc00447758eea00223b8c77100111db63b680088da7077c2b586d286570e04195432587020c92193c381064d0ca61c0832889f7148c27d44cf8a4a133a266c5250999134629284d0885f149c21743fd875a0ff2200c3ad08010fee1d683fa88f70ebc23d511b8a4214ca297c5210a5d14c62908530a1ef074c87b4ef787123bda1e1c3b1078543761c390dca1cf079c87350ef83d243ba86fc38921bd42962ca90a48a6b074429a50878eba421a85fc5b5217d44060ec90b6a14f1964853504f8752413a82bc56f20ad41a602a906882470e340914299871a0a6214fc38d053d1116296844484b307a412c425d83d2097212dc1e904b510461da8410a01b07ac806443f8a5a10fa21ec52d0879110e296844285cb0e2c17242e987160ba2175c38b05d5122e1db848a868f0e241a3434187120d0219fc389067d084e0f38212841f079c107421583ce085212fc1e904bd401e0479006856707ac15942b783d60ada249c3b7092512361db848c841b079c10643db87660f6a274c52b09d1139e29584e689cb14ac27242e387160b8a173c38b05cd40461c49010857707ac15d42b583d60ad215cc1eb057109860f4826087bb0ecc1ee43d987660f621eac3b307a90f5e1d983d689230edc24844e18a561382271c52b09c50e7e1c3839e87430e1c1d0439d870e0e72284c5290a1143961d99100a1b30edc8724bf583d243622aec55d17e942d60eb90b4a09314ac824507f83d641fa82ac38b20a9446645388a50df5445e3048634a22b)) (q (ReplayFast.packedGroup 6 0x44528e5cb99025645c60e8806b225f14dc888814ca22b1d64897853497af02748e7462797c6189c5eb911517ce1d848b8511588aa2f5e313911517ce2f5c8b7c5e722b31194318460d852e0a74306825ea22b2b141a49159158a189c8e58bd7045a0d8c0ec8bab14f242541768307173204ac3ac81c70a6e21843d1814d00c244525ebcbd717c53bbe0958b988f1f1e8c3c74bd7944a189c8ea8be70ec245bc512862723aa2f9c3b085e7206e2f1405886270a422b147778b49013a070c116834901aa1e2c80d87ff10c620448bb8bbb06c62eac53c838102aa1dfc092812d02562f5c5cc85370d520c1c173871d05420c9a8eacac51dde2d243ac845b013a070c8e9ca7923a301ac8d380d8a39f02bc12080d52176473684f878aa397189c56283490ec645668e18bba9ddf2f8c313836d17760d9c5628bab14f23bbc8ac51678692459a8e4c42f0c022df28e3c07301c145561c991550299470e3ad81c522ca461a8d6c0b3085d461622d85368c4f2fac5628be30c4e2d241be918517ce29e48e18a2508ca46b45a4918517ce08b453c91c3144a1d3c0e3853710c21e8c3b481d9212a0c1c5cc82ed14f204ac0e3814d00c203828e2c6ed0a11470e3a78457013a071c1a4853710be218c3d4901b02fa065c03580d0a30b11541a491758b961d3c0e391850a6d1a560e3845b013a14d48ba8863032e406c06a46278c4e2f9c34a91ab88ca46ba8a8c5e50abd1a563138ac517d62f8c0e38a250d2a2eec1a4845722d1450634b813109a11a565f382630e9e071c1a4899b132e1da41af8bab228217fe36c815507021d3c0e3852110ba217c3ff87a9111e0ca4193817b02fa1bf437d904b010a16cc31f80eb0b9e21d443980e50a7e091415386950bfe21aa313cac517d62f8c0e3862708aa0d248b48bbaa27f116c8b446278e9e071c89f8a2503b24544313513f8e9e44fc29a517f81ca14fc15386950bf221aa8b1c5fb22c545f6057900f22f60352158c6e702ca0ac41a348af849240c23dac7a90f691ec63d888aea2a3111c07180bb08962f1283ac15b0db60ca2116d15122fa1d841168be316220d248bf85e723562b141b7836906e22eec5a481d320ea45dc2328813144a1e4c8e051bf962a18ba8d5cbe3038e45f48a885e722fe1d841168b11069245a45dd836d06c62d245d5815520ea1194512809d2276470283acf6f20ea18cc134860304b63c0a8bfd15122fa1d848b88be2a2fb46ac5f1917f1776074c8a88b11069245dc4098793237e28948be91c188be2f1403690b0a37f11948be51b982b613f28d5cbe3237246c422381d5235546f6130827ea37702e486b51b9a2fe0df42239151235f17ac3185191815202ec1458601178945fe5f5917f235e46441b08bab06d62d240eb91510ed208b45f18349237228940e88e3f04ce46ca8dccbab169244048dbc0e316fa02d412082591e0546468d78beb158a46445128be317d646bc56281c70e9e14dc8a88769045a44fc5a4885d213e45fc0ec9181178a44045be80b30c020a2c1338e3ea36b014c10851b38db21d3c2898bdd02b60ca44028865223546be5f191af2363115c51251afa2fe2f8c8d6c1d9235746042248bc4a2ff2f8c5f5874f22a22c44223917f144a074422f8bc500da02c48d4c0d7234f406c4318536a34744bc29b519197c607443a783490a6e217c43187a92036465c04e9190a32f424c0be517f88ca45428becbbb23462c428b0c1c114f11e863d08148a2a32c441a48be722fa1d245f19161232e2eec3b581d3201e0da41b88813101620445d58b490f261ffc441917f22a228928bfd19717c645f48b0876b06d22eac1b881d522fd465e8b08be322fa1d245f38b1106921d8c1b58361232e2faa8d2c06d01ad464e0ab86d709f945f61168b1106922f9c8c9916106de0da41b88bbb16921d6c5f181d3201e204c40588110f26427c441917d144a116c2d2806d0c4209d406c517d97762f9c3ad8b4917562c440ea917ca2c32f9c1a48ac522c22eec0e2875b230e204c4328be308aa14da8d0c0b10bf6035c1148624a33315bc13a9057231b41cc2e95161958a2f9c8c9834906da0d8c5a48bab02aa2f8c8c69161144a02748bac1c722e945865f38b1117c616947b681c722c1464e5f3834917d61d348c98be323322eec0e9900f102621948d08536a34729e418b82fb1e5546865f3844708b6113c512919f978a46760ea9180a337101c04b519996222f9c5f5919317c61d341a4836b06c2465e5a48bab0b961b648cb85a52172188285bc6d9149617f4120887f213e1ffc85b828aa32f075c223845b089e28948c08bc4a32b072453c519397ce2fac3a68349158a46345f181c70a6e45a48c28bbb0b96464689f8b48a31f221c312518d97ce462e22a8be28e3f043c0bd4627a27e14da310c6270e3e18828c4c1c70a6d461e0e29182a30b217c431888f11061bf43928622a3071d6c80751818176038a8a8c45b00da169406c80d70c4a189c13781970e4a0ca2116c22d0a3645428bfcbbb0692074c5888b490eba403c40888831016427c5f3917da2fa038c8a6c44708c245328bec0a901722df42fe8241051545ee3c98812a2f302e481851778eba403a8bac53522e7426c0be516f88a2116c8b7517188aa11248b7cbe7178a45b62f39036a2d714dc43287e6a2d31d748b3d00f22cb) (ReplayFast.packedGroup 6 0x3cec1ad9206885b2894136822d085a292c5a48bcf9e763adc1388e3e949708b48be8be7216a2f8c5258b7d16222eac29a885d10a209b45f586d9045a3cec289851917ba2f3c340815b09f63dc424b86f71e9210947b7442d885a3bbc5628a25169202741368e3e9ddf45fc5f34bc58c0e4782216cac5144a09b42168b49013a38fa588d1c904920e8c0d181a723cd11be0d383a2885b11bc5be8be3045a09b479d8759158a38fc0bb85351ce22174431883310a2220c5888bc50bf602c4216862307ee171421384c500fd2c462208613018a0fdc20188af17ba2eac36d888488df08b45f1875923f614d2136c26d08ca11ba53cc2ab004d266e3b490ac82bb05740af86868eef04a409382a70fda1dda238c15508e1189e0ae815f004d11be5f1846f039a29e2237c46f17c511c61aa862688df09b42308bc517ce11c405480b316fa11bc5628b11177647f45dd822d13352c4613681d501be1d6411690d507461ccc14e85370462218c5888883229911be5f38eef177611bc8e18b4888df2f9c238826d08c22f140598b7d1dde2eec116842322d20a041a6846e9ddf09b42308bc50bf61d6411690b317d647cc43188830c4617142e58283169111c65f392050eb23bbc5dd847123fb47f45a4447184da11845e2822d0a36108c29b8beb05022174238823f213e2e645be4eef84da11845e285fb0eb208b486a82ed0a6e218442e88630f4620cc441842f0c4a45341f48b11060e3bbc53c520982560532902d20517cd470e1ab91c2a1670764859520797d608b44cb5205958a09b42308bc50bf61d64116841f0a6e21744318833110610bc31283e11e6e3d3471c8177224a39b2901c72909a1480616f82b6a27316940369138a3ff14dc0a7d111029d0cae2fe80af10ba218c84f901b110642ec19580d4a3df1e2443d517f845a47ba45dc24904f509b651288bb17c609b48bf8b49045a45f45dd919523fb146c8b4835917d547a63508746a3a7180421651b38dce0d0c329c6530e8d45fe11691ef04d945f60eb90e18ed20e8a5ccc601051509b61368be317ce1d64512919523a509b645d826d0a362faa195c26f0c4509b61958b4917c62f9c3ac8a25232a09b45dd9165072909b61958b4917ce172c5128be30eb2465413688bb045a075c86a83a30e6614d4430886308ce1fd444180c50c46188414e87290b4a2c4417681f704022e6453c812b05a10cae5f18a25232a09b4116832b1776266e2388beb132f17c414144fd82c247a2238c22d084645a4140834f08df09245d5432b97ce28948ca826d117608b40eb90b5074647245d5853510ba217c44788510ffe2fac36c838104c61d642908171045a266c4cb84230a26146420f828117ba2f3c340823f02b613ec27e91b3065611c4237808721c21be424b8f50a1c3171c2e486f722fe3d4c3c18037014909b61368b7ca143015403b46eb8dd60d12136cbe7144a02bc45d8be30eb2292c5dd887f01aa43848be878b213e42ec13691fd169121fe5258bbb0eb217f48fe8b492142188c43f8889213e205485d826b22ed428613b826f22ee428485d51fd8eb208b48fd8536949742d45f58759045a14d443191fb1106292c5a451fb8bfa2174431909f110642ec311823f23f3171414051f78eda1ef40fa50e1815e17f487051f586b61d4480751d5a176470611f827c8bff0d542ff48bb97c62b1445d8a25038647548e0901b10c614c28f9c74f0a6d47068e08b10a3e32d248f7c5eb050547565f18be7144a2b1445d87591622070c1168a7900d201f48e88dd702ee378c8928d9ea39309243978733068a06bc45750fb90c6220c80d885d213e02bc2fe908f0b12088c06b48bb97c6289445d8bbb0eba085c0e1822d23de2fac8ea845f0ec2179c5e280b10a6e218442e886323e6212c419901b17561b8c38d865d0a2e2f3c8b480d501ae43ec0bb8b49094647c41f191c8a3e70d340e18869102a45da8eacbe3144a08b44cd899717ce47541ab834d16922eac8f88b7d025e14d28f8c5f123d947565128be717c61d740e191d4a3df070c1ad9168a3db092413e48bb838608b453c88bb17d61d8c1cf82ed060e2e64095806b029a47ae3d188610a6122ee53c81c3045a1d3c29b88610f4622ec5f38769073e01ac17683071ddf3bbc0a648bb90ba1ffc84f88baa3d309248f3c8af23cb1cec1a248bb845a108c45d835d06aa2d245d58281049208fc85d8b7c917708b434a8b49050208fc85d8b7d04922eac0aa86278db20ca2116c8bb088e189c11681d501c602ec5e291e388922f8a8e7c5bd04b546de2bd9022917722ec5dd8a7903960d248b48be29177189c1b08bab06d62d2411681d5239e22ec8db51cfa39e1194116c22d17c546c63a891de845b46c411651e18ed218d28efd00f23bb1bf4447880c845b28941168be2a397080417481b50245459e1208328845b08b45dd875d03a2459a116d1cf0c4e08b41b7876903ae42545f582ed060e29e43a791caa3b7213c26851d980d6035a8e7cbe717c61d6422a8627239e0dbc5dd81d3069247528e7cbeb17c62f9c8e791d91776074c3ac916517760d248c151d98c4e0dac5a485cb06c22eac3ac8349216e2df445d8461178a29e42fd81cd23af452c31151cf97d62f9c5f18759069228940e891cf177647568b29182a39f189c1a4836b06c22d245d585cb0db2))) (q (q (ReplayFast.packedGroup 6 0x22524c14514914af695e87ee8f2f1db43cb4879a61621e42e9530f8f9207f2986c5b30b9d4c0601e9300a6074c0c665530b903e413a984d2fd03e14c1e1c4838b25654c161c4838b23f94c0e10c8ce2a6034bf40f952ff8d6619aa97ed2bd0f894bee13a81f0a5f307bc676d0730b9d332e66592d319da34141f292f9083e33da97ccd0519964b4c67392f787c233b297acc1903e14bce3c1882307fd4bc63ee8787255d4bbe326902ca17f0a0c13d85bd04c11f7e2da87df217d4bb617c82ff16994b3e1c4838b071a096c9678258a5d7062408d52e98ee616a2973c81d0c7e4b9643e866aa5174a2c57f52e38d66045a970c5530cfd4b7e0058017023d4b7604280a0a5b7170c04a8260a5b300bc42d52d78ae607ca96ac34d08594b4e1c5838d25a3165402f8214a54700e40a292a2a59f152c00a8214a59b1ef43e287c110461e1c43b83ff0142114c2e752cb8d5a13d2964c08725754b1e30e85cea58b134c961c05507b5023604685b508014b0604380a4a57f134c27652bd903e0ef295dc7c50f0e0292334c7c310fa19a215dc3890716040432c82baa57307b460cd2ab01412fce60c82f917e52d465ae82f116a14ade1c4838d239d4ad623280e2a567193c15a52b1869a2eb2957c08501494ab600e811ea5571e143e044c980861322954c38b070e0c42953c7130d014a9655b8ab5069e2b1a951c1132082216a950c6ad06214a7e2e7853b0b514a7601c8113208207ca94dc64701de11e294cc0f7023d4a5e2bd84bd078513262bd84c8a52b1cdc3a086caa52707d4335887d0f854a46378817106ed4a3e2bd83c2a51b18fc335528ba5160bbc17a8a6aa517291c1788b02a5130e2c1c3830ea50f0e2c1c6928580a60832941c5fd0c4542f623190bca5030e0436c886aa4ff069c0d7818aa4fb1fcc40552798a9a0f6493c527b83d2079c14c5279891213a293bc7650c5d194e32b86528dfb1b6437e5161804e43fc8b05275807207b2939d031053a0934102855ea4e317f422c8624a3a702cc8e9526f8e621cfc31751e78e9e479a936c0b5016e009a8bdd17b072d49ae0aa92698db20c9a933c6a705d549963ae925ea4c7070c42e88630efe406c0b980d0a4c30dac1d1487f83a2114443f525f83a2115c29b525d83b2496e1869252a4b31f1c3dd52579eb60f8c7a75255844a3af2929c767212949466ea8f3104523ab2927c86110c6225c44186b90e52187a926c53724921fe44345173838e055c8b9911a81ff0be407f524b88c20f62924c2f902561a4416852479c8a09d475e52459c6a09d475652439d763dec13a8e42a48304ec274523f8dae468a91ec1cd0299401676090051f0503fe095923681f703fc07d81bc87e716941f9523b808201ea91cc00d002a01ea91bc755225f07348975235871205840de523382c20d12918c72f0c6948be0359208a4034004900499d84ba182c4ce522d8c260314221522b84ce32928cdc0bf233548a67578e3704ce3bea913c34b244b090483a52238b7a09728bbc1d322ed46e636d91b8a4430dc44cb521f8c9e1a0a90ec1cf21761d6c84f880b072d486e04e8e26a32f070c3c987af232d486605881c308a2485e8f9901da03a035290ac1d12351448e290812d224614da909c5770cfd484602481fea393184c8e4520f80d60532906c5c104bd482e36b86fc8f4b05343d287f6a40f00fc03b520582660b8a41bc83710c5480e0fb8234a3fb03d415951fb8276139a8f8c6d9225b43148968534a3cf446c89686faa3c720cc4269203085d476e11f8e80a3471d3c8d151c9818a0a728e1c14d2367066c06b519f88822fd47405195807e01dc8c8c01702311ece3d9814ca317476c41a517f860e4254398873322991ec63d8817ca22b20043f147b38f461eca848c5cb08b61d3c29a911510c61c94848516b8f621bea8b0c24b2061454e1c087ff0efe0c9c09282a105cd450e1008299052e1cfc8a1514d84020a748a1c1b505d13bbe2ca805f07b52c461af8b109d0303148a14be781422f8e3c48820944b091c02488bb8ef61f72116c06103ee08ea08bc117088e08b445d8a25233e478c08b4bbb871246ca562c03f223a009a53ecfbd1d0212747d14999a25a446a116cbe314fa2f9c4cc8bbb158a08b4777835723e13bbe4cc915297d71e8c407839694fb462c08b499d8b861f4a4cccbe3022e2664116899b08aa2f9a0a7c1c7021e053c53e4999944a22ee08b845717c513262649022885b074c8b4426d81ea047a08bc42d11760754136822d133a266486b80e1035e02d405b818b007e009c08b84f51ed52eae3048b7d8ec218d245dc8bb158a09b41168f3b1c7e05dc738851700fd22ee45d8bea94f3093c53c48bb917606bc0d1826d01c610b245dcac522c22b1445d91f317c522ee216826d10ba21a484f881523ea2eec8808b7d085a0764136822d01c642b479d91910e5e0d5411f88ba82f3043c0bc485390a6217a5a4c06901ad21fe05880d4885b10b443f4a4b9ede09cc75b487f84da2d241168bce885b10b4512887f149522ee1a28baa90ff2f8c136822d1e762eec43f8b7d11762eac1a7920690ff2eec3ae826d1c7e465411680af10fe2f9c77787610bd218cc14085f5047e45ac1454eef84da38fc8ca887f17ce08b479d8beb0bd63dbc37b8f7117bb14643404a4b958a10b45dd826d045a) (ReplayFast.packedGroup 6 0x112c51a4a2d88ae11542248a2c9c2b16341ec4e1180b206f2705c20705d1381611592549c07075405b81bc87cf380c7028e1507d20f9a702ce031c2238141f28e0a9c07380c70a8e1907cd380e7088e029c3338541f88fbe87cf0f9c7e54e1587da0fbc1f18fde87cf0fc41f38fc29c23385470c83e11c2138561f583df1c29407e0d981b11b17194c15c4d878a5a02ec0de4d81a48204ec25484e69af32adc5d88d6f821e29aa6b5c34d158135961a68abc9ac30db48594d238c16157a68cc73b0fa533ee057845b203a14d245ec75d117933be2e5874d0c4533ae05884530bf610ba66bc75f0d9133562308cd18176333e0ec80e2999b075c1d04cc98bf64d7a640c157189d214e45c88530a6131f60e3817a98af074422891f2989f071c0be4a9b85e60bc454d4c1f8c7e0a9a215cc4f18fa332464085d318ae1d0c39a852d09861064212841f1aca361c3168d730856187460f4cc998fa323c6274cbf80a601da654c64f0cfd326601c904303e531f663e8ceb097a4db2643c75522e5315e62b8ceb18fb0f846274c57892a315c2a2857b21b231f4664849b197d31f66278c57092a151486c857b0af2106420f8c7d0936321a62bc4950786315a643cd6b190e362c13a8d7898fb15a463e8d611ade3604215939b20c1315e627849507d24db462e4c4f989e14ac2968c98989f34646668c571952335c31e93a5189e00bc11485690a56125466a81f30f8621f49a84ca9a74a313c1148ccf1892348c66a84c1195208f45834ccf9a464e94627822919f64a8c6678cd50d8a4e1a666cccd19de335a666c52b0a520edc8538ccd203e419c24a849d091a43649bb8cd0a0cf4e94627822925b21f0c43e8cd50c7e15a49bd501f98924df466a4cd18a5614b46684d23892a34669b68cd49a1f0f5c005902299f703b40758cfb18ae19646664cff88922f8267dc52b0a52039c076849318ad33d624d866a99df4d5c2548cd499bf1f140f84ccd8a5614b46664cd38cee0df2666cd1921ca333262bc52b0a5a334c8728d4e989f14ac2968c5721ca313a66dc52b0a5a0f52667c52b0a5a348c8728cce998708a496c4ca98d8a13048744c9f85aa0ad2647c3e11a7d322e0c4807e98b7074480f4b6581de191c04445d396ca174c6454b658ba64e8c6614b63803a04822e9c5d31a12316c5b18c9f26d2355c1f08d87272635125b1cc8f19b6174c2088c5b195234243a187350c5e09fc5b1935519fd2d8e0ef856916c64da46774b638b6616045b18cfb08260f846754b63875e14ac294861d20ce2d8c2398b6499b7174c2088cda995309d41338cde98b7174c20b8d0918b6174c20d8cea8ba73124654939d006a34242b481df19ea343c13a90570b62021c9aa85d3092a1314263938ca73b10949ce8ceaa74f03d408c53a5a6ea33ba9d1c4bb26d94e8607782a8a73f0ef45f180a4a73b34242118c5aa71b0eb43de87c5103e0ef469d8d47271a18f429f4d798ac635e466b905f08564e6e43a88232651174e29487c50f821e1c43b80a50ba64e660b886f10a394e5e2c18049044607f2836c56920d94e562b481f09a9b16f412f4c5b87de0f841f58d4d26ea316a9aac4b126a932862da853e993332848728cb69927074c3ae8397211643da624cc49192632441f08d089927107c68483e5193131266848c9326ea31249ca83ef19214e5620f8c9907ca324c9ba83f118914e4e25f936ca72311440589214a71f34241f78c4ca71b14ac29685830b02334666890e51a5d3356295852d19aa43946a8538b807e08c49ac4cd78a5614b466b90e51ab14e2602a87e0a70f14ac279538580864e0e2bc9022a70316f42f951d78eb2475a9bfc569006a07d2995c64f265521be44b886e950b2a1435c537d89564d529bdc52b26a34d4433553799052227a9bbc00f0a8a408a9bac52b0a5a4d3a9b9c4a707851046294852d012a170c20853718e2e14729b7c64f05714c8e9918820a6db14ac276536b865a0dd29a9c52b0a524d4a9b4c52b0a5214b41ea83d70a9600542085367865a0dca984c03d26114d9602184bf023d2e660598b98a6c7179c23353618bce18ba9afc75908b614d49aed1470c494d6e44f8be326651dd63c28774831f063c29b535980a601ea9aac52b0a524d529abc64d21b14d5607b848ca6a70edc85353518d5a13ca9a7c05507ad4d36347812d0eae0bfc1cb880f0f46213c44b814d09a20fa435c534b8dda05b41a251df8ea21b5c8ef534983ce08d29a3c5210cca14cc54286b6a68b12cc1e153438eca1b429a0c04d03f94cfe13a88669ba7099c6e9533d8c8a191c19352cd810e16c4966533984e24ce299dc32d17e9211642287eea58f1f1c82b5067a0ce4b1a99cc177208607d299bc063013d4cd62149328a667021c050533189ea4cb43b28746a65f058c284532d89ea1a74276532b865a0ae2994c087264f16c41ff50cf8b6609bc867532585aa084a908c6e30e351f2e2c192108ee31f2c3b853238f3a044a990c63d01da077c13a88670f7a1f0c41f887d263f11e433584cb0d5a13c2809d01320ad4c7635492409143021c2d888a107fd4c6e3e2881f263300f42ba83bca62f1d7429b486d8d8a21b297ec575007a4bf298ac713262715dc34252fda5fa07d2988c5b30ba54c2e1a78b3a81130aa43f887ba809704543cc881d077900260f080890096)) (q (ReplayFast.packedGroup 6 0x52960878b06a947071c0aa942d21060c92a50c51709d9517e22483c7294214da0cac10f039201ac22b853128fa217c0ca945ea94320dc8d6413181661124098549f83ce08caa4ec1d108a214daa4dc447278952662a685530c2925261db83b3263a2522a4bcaa9069a2ce2a4ac2e705ca04dc108549396962ceca1a8aa8a6d30d049b48342a92305a412e548f836a038aa43c73b0e7e0ab4a4382ea941f50d4507524d8eaa4932a46c48109c9522e0d183a296cb07945b2548987b24c72a43c1ad068d52160ea80bb08c2038aa41c1cd268d520622380e0a7f7079c0f582e48297070488d886110be1e8c3d493fb0295348e3078d22a8ff13d4824547d821e14c4888d111029151ee09d931d0cb20baaa3cc20106165042a3bc66720c951d61008236a8e70804185823aa8e31394270813907b14bb61db83b309c12d469768b50a8df07ac1db86590abd45fe183917f0bab08042ea524da49a08b407f4951929e25442af4ed99db20f8c76953c78b424f1aa36c1e903ce4ecaa24d44914ad51ae1e28fdea8d3199437d54678bc645629e5c6910eaa4f2a627cc4f0a6150ce273943309c15196047825c9fbb13cc9214fc99fd63f241f08fdca8c714240d684e89f8704ac7e15461821e2ac2889c1cd0256444aa2fc7a918f9462e05981318262462aa2ec35905fe22924ccc9990df94ef617f93bca3170f1c34b918aa8b71d3c8974f919f323e441f08f8a993303b464c5459894e13a2a2bc35b155951562248b3ca8a7107c2be47758eea0292a28c32d04b536066c0857ca83b507408b544f803a005c0635113a22614c2a26c13b05d547fe22491fe899f04c4267544b9586043c5e654499552043c59f544780c208da879d0f30a6d51161008234a8870c243655441839a0724501543f9566043c5c74c4fa136313aa1ec055087d50ee399873f061a1b2a8c5d18b085d50e623584ce97fb0bfc1788bfca86f07546c3542f825a50bc838d071029950d61ad8816a86704d42484e8d9d123a341f08e98a85f04b4a1742cf82560b3a8adc1c706a2456aa18c755249950be1e384d18d1e1342926c1cd249950b63ac85368a5f1d6429750cd846e0804188823c9c134334704540d8b425032767c3ef07d23b3aa15c13904294f469e881bca85300f41de5427867206f2a12d12f02562e2aa11c69105f21ae2a10c75d225d507e07e81bca83b03fc59b541b85e22cdaa0cc6f310d5505e26584f2a82b162c1e7541382da0594248541182760ba2a07c4bb191550363a9811ca81700f40f94cbf808232fa987d30f0f7950268538fe5802e01da7f1cfd307c23f8a710ce211fae0f8c7f253418b164d02a03c8650a5d1986330853ea80b113c57a5403806a4ffc96e5401806a00049ffd2ab03e11ec60ab87b124154ff601c81f0a3ff1d548ff53fb832a05ea9fcc3d901820a5a9c3d3d700be4e1a9fbc4f509e6129427453f582ca1a1a9f9c75722a94fc608b8b9705f229da9f7c05b042545560e59154a7db0efc2be53eb80a213a29f4c16d068d4f5e02f8210a4fb016c9eb503b8d2240ec9174e1d8eae072c93e4e138d224d1a704ce1d1c2638229e8c1af27a20a5a0b1c16d02c60dea9f3c05d09b60f6a9f2c32f05714f8e91c825ca7c31a4409590eaa7bf014c02882eaa7bb1d549edc1cd0a6d4f66095912ea7af0b6c10953d5892a01fa93ed24924fa0e4a9e9c2f314b12bce5798aeea7a30ccc048860ca79f0ccc12f4af3878e2bca9e6c06f15d92a163aa8a84a77b072c9de53cb838e2a129e4c3c709a14f1e2d38af6a78b074c9de53c3822e4f0659d82ff14ad4efe0da80de9f8b0fa41f78fc4902f43dc8458816a77b1d748b28816a777076484a4a85950a14da9dcc20105d1048628d8120a76f1b1425c84f4814f1b1427a40a38d221ae2000c0a70002028a9adc03726b54ed604080a090df21bc35c53b381720a5a9d8cbb9022e4ebe17f8a76a75b0a4430a537da6fa2bda3cbc79702294eae0d181af01bd4ea60ea818aa74b04b4897539d80aa0f629c6c63f01d60aa29c3c6131c292c9e2198e1495472c9c1ae8aa2a6fb168457c537b83aa037a9bbc0eb183d4da6048825ca6af0a4412d4b65875e2d9297cc56f25f1404e01a90128fbf0eb43ef5161a4f64582939d0d124e547fe0e691fea4631cec9185123839a448a8e8c1c923a144860e19120963b09bc58e50478ab2411a97fc56525fd4d5623280e0a0c315bc8305339806a4ce29a3c74b268d480602d9200a6a3491c7bf522f839248ba85bc353216d45c622b9170a50f11948c04fa9a50e3ea280fc0fd203d33ee0e88cfaa5f700d497d5345807207ca99fc1df267d4cde01b83bca06715b4819505f8ac6417a27ec36509f944fe0e8913e8a67148429950e984de43a296cc7692129382e09b8e0a9b031aa46c0506d805e41b23e5c2230f954a8e2bd9344a4d70d5493551f5838a47d293cc1c723e543061d490c08fd7078c3f5486783be219a40bc75d102d42f605d90bca4c3068c0d780e2a4ab07ac0f4924186ea47ee1be8161068d43a604285b3048943961d68087266e1db286cc0f30241429e01f811ea0cf1aa48fd504383ae4982167c691059d3f7e29b8837085d3f2e02080769f8701bc17a923c9f7f1cfc39d865b1629386602e83d6984b005c09a9278945b28b470c844d08b2309270cca2d1456) (q (ReplayFast.packedGroup 6 0x32b69818cacaa8f1a7427355458bfa02bc89c55439bc63de41f78f4c9dc73b8c775ceeb044e0884750554187aa5304a9fc5910e8d49ee777829d0c26530287fd27b004e43fc029829caa7b1684587553b83ce0a7aa9ccbf5053d54de0e7900e97f71d4c5fd5041807207cc82081109fb315343414e9f9d3e3f62a9ad1271e9952de2a694b6aa6715042a585f29dc73cc47718eaca6172ce49858b4aa5ef339c97b8d04aa63070c1ae809d0f6154be39d872f0c5d4d763a9845526b954b67ff8f3aaa572e648e988390fcd10ae2158d08aa531d9431a529d8aea1264076929ca2bf1d640e3915ea2230ecc88855279d7a3adc1f28eb2aa470a447bb548d8eb21d3c60d547b8b4a18827c8ce4504ce3c1a566cf91159a3e3c1ef8f94a40303e49004ea58b7e3a9270dc5751c3551e6350948ca8231a7ca3c42cf85f20b3aa02c6a928f546b630091aca6af16fc9ab4c258d42309297dc56f25f54fae3549410a7af16549eb50e580564392990c49b264102260f28088a273116489c477782561dda9d6cf311e4a0f84793538780aa4faa775ceeb04323af29a6c58f270d455ea4782e89dc7087477151118b1a157a857c1cd2221402e007801700f540268048dbd2016099c72350a38022006403d4f1780aa385277acedb1dea395c78b8feb0ad20874a014ee99d763de410e8ee89feb163421b939c9eef014c7034f0d84ce3c32569cad315ed3a7e7fa84991d3d39cea918e731eed3f5e75b8f6d043a3b9a776c0b901bd3b862c7820e9b833704a8a4ea58b1e4eb2751caed148a0bfc57c4dbda01209a48054daf9b7a09bc13a8dae95a750145774aad955a2b4a6eacdc12305366e7988f2507de37526cccd9907c2366a6e1c1cb269937068ab90a29b5b2abc5ad4d8f84ca363a115c1e904f9087e2b98f828437086c10f8dbb1b5a08846d9421f843e089c10c8dc2843f37046fa421b843608ac10f82251d49086e10d8ea304463b1a10dc22904363bb270dc56d0ace3b82707c5690ade15d47eb4e078b1e08426e0c21d1b8136ae85785730aea3d4a6d3ce071b42369c24b8daa9c0f381c24e84991c35381e707849b1c0d449e7be849d1ce936fe8938de51b7e36c2893d527224e3a82a93c22904363baaa92cde5044e36c2a91cf77093612747a54dbf845208746df55218c7a19b2a8fcf591bc60fa47bc4c4f838e313aa8ed31d09e554467a792fd1d79495e92b94ef9bbe3db4a5cc3ef1e91495e92b83eb07e2376292bcde507da3d3a6edcf451bca376c1f08dd89e8b495c1f483ef1e893e663ac915e9f173e2c6f883ef1f31374e74583ed1b5136f66c782691b1936766ce8dd31b7951c614894b49537385454d80170921516632c94eea573021413392b897ff15bc0f94ad397fe2b4a9e9cf251e4e0f8c6ea4f5b9d6e09d471f4a4394863bea784cf092a223d3c1ef8f5a9e133d247ab83e11ed9290e7fd8f0904ca3afa520ca4314813bee77d8f4104d23aba5a8cb5114b52ffe5ff835116b129865a893d314c12d5627a945909e52b367c883eb07ca3e22520ca4129712abe5aa8aaf06962b329aed42d0b424d725fdc5a10c492a6e39f858d28e25302540ca9b17f60bfc540551b9eb23de41f08f4caa33055c63e55179c863de475d8f050ad2500aa8ac75b072d544e72286b31c91428e3ad86229ce7428c739551187ca0fac7a25147a28e18825fccbf905e22a628b2d165210d39567978f790d663df25a9c3e31ca92b2e8459176955b2d4c565834b1559543e201843e96ab0d5c1a68b5496a70d5c1a68b52aa1b1c8c194540384ce500aa48cef72922437a521ca4103960714521550b8dae055c27d5083a4f2420c2384bfb95362feaa6ac7450e8616fc13094d5011e06f2a84c2a10649541e33291e6aa0b0d94141550386da0a0aa80c5eb295d53fe0f4827aa9fb0d7c14154fba0f24c720ffc04d03fd53e63a5911aa9ef02c40578b84a9eb3e5c7f786b31fd553ce0e98536a9e3223c37c54ef820212420c7c0b308921d540c754ed822e285c17f89f2a9d752dc2745415809a5052a74ca2706b627da9e5c4492795422639d87332111539e84a81a505d1539622b844d1781538e2248a18a9c311344e454df9446115c5f053a18c7e4e82a6ec4bb0315518e39d873f28c5416e0aa8c4e9f273e4c82d8f9aa7cb1d143a1873f05d606f4a6e93e4a07b2e545608691025616840e0903ca9bb1d143a180f9283d536e1278096a7eb05a49fa54d98eb60e4aa6bc2e704620baaa6ac0912985534e27a8f2ea9a300f401c8e88a99f1d5c1c942cd82560b32a66c58d07b9532e32782b6a99302ec21f4bfd906a2ee2541ca8305e62a325f9cbfd17e5531e24184e49483074c0e381cd148153167dd8fa307de37f2a61c5bf04c153062c683d4a77f06949df46158a821852a5fc42f046d52f67dd8fab07d237f2a5dc27f05060d9413054b99516070456954af83d209fa9e4c2810686098230ac5430c2920d6561834d175110be3a2873b0e861ccca57418f8d1e0f1c21788351066213c42e818f27914f463a2874305220a4c9e850598e8a1d0ca53946520b127fe501844913fd0cbe07e832f056552de02c83d8a96b16fc12e54b3812206f2a58d1470a5d52be8718214a7d307a40f589c327d226c2a47c1a5291d52b600a83d8a957055c81454a985f22dbaa53c5bf04b5) (ReplayFast.packedGroup 6 0x2f621e9c16700060f4c25c852117950f4e69e8447086e11f420681670a3e14843be83d2881b0edc1da83b30ef10f4e6918d0309ce1b942af840d0fa606e41e9874688fb059c00185230a4230ac26184b91a5110ee1848ccc886f149429081671852148c2858c36877f05b43768342836f35fc24c8d4282cf2d8c0b381b9017606dc21b80030a46147c290844713ba276c5198c3b0d3a116461c86072ab61d1c31685770b72157c1e883bf083610f221bc5230a4206dc0b380bb14661254001844708b230e430384370aee18b221bc1b90a3e000c2918521017628cc22c8c390c0e556c356916d0cf90f4e39c84dd087106de0db81670a2206e428f80032ab612541e9867d09ea34b21e9c1b7088e100c21e81670a2206e428f80032ab61c9c0cc81930e42148434e90810e8e1ba424a83d107662104201865d0a2623b42af8577084d06de0b381b5092a000c39f860f0c1610ec27483b70c9a21041df41678782111c65781b70782000c0b385110fb1059e1e0873b036e125463084d3086e14240b3816b034620b4223932f0c0e182c1e983b30b3a000c32e87270332064c39085210a2223b4013882b252e2104021863908fa0fc454c944b188d23b64f388ed1216317c4db482b80061b1429084471056109c2bb90952222193c23e905517f2304a630c4472a1d317e1aa916b0e3d21062bd90230022157a2cec60f07a2110a1dfc59d07d60efa415cd2507d6348231cc0030c9a193c31c882a88fb000c326864f0c7220ac30e83eb07e221042128d150a4614946988d3918da03bc23e902b048d21066a1929718c120ae29185251ace347c6be80ef08fa21044158247190506de00185230a4a111c68381b718be18e4327864d193610dc6b18d7b1a3a03bc23e88411056091c63f4c5f8e7e182c24a8003286634a42bd9023002244420dbc4950006147c22387d3088606dc1e88d29076a15ec811801118bd341e2238d07195d06deaad864d0c9206dc2724d079a7a000c2238d190c9a1cfc976860b0c1e341c2af4d3d800634b62bd8d299a7a0fac6c14d198e7e326c27284371969341e2ad8495000614443424d038a9a15441e884e6997b059c01344e79a4610f4221840d036a139c2af4cb5835a06d468c8508995f100c3e94439835e10e42844c9b89c613840da873f088531ee17c903a98e347741c94c5f880a157a625c43d087e1cfc0da84e8988b06bc2844b638a4a14845e949d38a4e14845e0482d82da47123dcc5111861000e0018d068efb142c4e94779a8c610f2372c6e50dd2157a369c6070fa516766a983df1a81158605d84428783148c2908bd882b314840ac852317b10566293852108062f02073c00d16c5000e1e08d0301ce344c2b28003096e0f0c81184190052010c0ac83f118b2311c6258275259a4cfa23bc04121410f061f58ce8877f0f9469640e787d633a421280e682b30fc462240e7990a039c12384191ad1039e0ac8d850006344c416877908ee35fc25380e682b3000c24a80e787860fc4630400789a63522001cd1318be000c2bc8d0c8007000c66283bf078210646b385b107f620c441688230f8e1de443a91371a52001c6be8c830da655ca003c5230a4a18f423b847d0936039c9758c9a80071584291852507ca0fc430e841918e218f41e083bf0006316465c8d491ac6015463a8275006a4c840ac8c950ef24e2423e821700ee039c064811b02e25002001c63d075e148c29285b107f632f4418882d0efa1bdc3e3877908ee11f424d80070006039c3dc859d17fe32bc9758c8898e3150465a8c7b2aea0fec411887520c231c462292c518fd55d662c8d63258a352265ec5b107f620bc2e64c7b9abe0fec411887520c231ea65acc4b196a33049628cbcaae74cfcab946d3806a4cfc3698c9b031234a2ab9d10f193544de139884298bf317c68942478a4e148c12344778a46149431e847698bf15842a085230a4a33a41f683eb07be317c6c18d532586134c6be84970c7a11dc3bc881d077a00dc6415053a0a6029241ec5230a4a125c31e889f226e11da1fdc5270a4616c41fd445d842e01ea1fec2272689091e04383fc82b3149c29087c3107a07c422e8217019201e2045c8730116091c0ac876c854f191c15355718ec60e7aab7c017040e0acaab6c5b1080155ae1ad913eaad3529c96d87d2a2a319bc33a8d229ffb0e2c34f87469e27176c8a84f118c1254a276cc75b2a8936de02f8db69d9f1a743654e5b9ffa08526e4cf111e260fa46e44e539c9e394c1f08e5a9b6b36d47678ed89b7727f40358a469b6f16541ec4db59b7636d41f08db6aabb01bc03689f289cf1a94273520d866a483214cc6090246557414c55678ca60ad2949c573252555964d2956112fd558e00a80bd0426048aab0c665022d557e32a86510e8d1a8635087470caa13a2aaec0bd04bd556e32586490e8d55660e1835d013a05f2aabc6e3068d55561ac900ea34b073c22691a4aaa718040fc8588a2cb1d6c0e9845522c9554634d86990abd48be1cb819b101e1e8c8c24beb839e0bc45f5922e8baf1d942eb86990cde1b2a8bdc1cf22f5553e34e84eb0d915536999903f2651552e0e7806922f745ec06b44d1825a1342907c7672775452e8a5908ea30b072490746b58ea6116c8c2886110c6225c44186b52a931ca4312518583a24612981c2ff210d))))) (q (q (q (ReplayFast.packedGroup 6 0x149c05886f910d2315c4c641ab91a2070cac485590a8e15542a781ab128e255c29380b10c1a45fc49e895108a249e443487ad0df223823d6c3b5076e055c0aa894d105a2502306c8d10356255c2ac85470aaa153c4a889112b12251c05881c308a249e4431901b01ae01a447041ab835615763b48609220e108c8f041ab835623420ddc9a5130a1d342e5835d0f6106ae2a385550be602744ca8e470b9626920bcc97311a2276449c809d02f243b40d588ef124e01a46c841ab91a206ec49c817921da56240b881ab139e05e404e81c30036153c2ae830913c614dc42f88630f52406c441915b0c1a437c9928dbf123118360e1891f137626d48d0921a8abb1d8c2ac8025003600842aa854f056e084c86f860d04be069c8048719074505e604e8171035656242ac8025004215548bf82b721be097c8048517084605e44e78e3e88df1eb464041bb8ec600842aa839f06c61c6412f9009127106ae010855503564b6469481a706c6097c8a241ab8ec6156401280210aaa06ac8bf82b721be097c88391450e3211ba0d5c763004215541da83b703560e8c1b1870704be06ec6229144835718241c681a70356564c091874705ba15720bcc1c3139626e447789d50a4e02c41c08155135a1ed40bc49d992e6265e1b68996935b0ecc1db812b025a26b498e89d893c7278c4f2875913d5278e3a9875513c5494e0eb9252ab2b13d470449cf88a2116c4e752198766376a6cac09d2431363e39783a29b1b36546c78d8cab2700842aa873b0dc6097c81841bb804a006c01085550a9e0a6412f816f042645140d381bb036a425416e8294ab2317ec8eb548b8bfe49e286fc76306c6522c86f52ed8d3a4bb2ac7c23f210556361aa86fca2570744895558ba036218c29a55898c260ecc1da80c50889561e00d801300ed5616303843cab0721fc8e68b98a05f0314817558186120e7aabfc3090d3e0b9c0d283a4aafb15042a691be9d473a8c990557b8d26472228fc51f206155e61ad92a4a5634ac4952557788be36daabac45f0c6155ce8e48e15053914163a38505066d1c0e38687030e8d55a6230841d0fa5552613c837caa7707641d2550f839a074c5464337aabe12420b1c163066e1f32732c3651cc953ee17485910d524b0aa6dc16929b5468e0e391a2a98f1d7c36586d10cee13b2a59c5910d3a4b0aa26c5c1066a098291dc0552475512e3038f16a86716dc2dc8746a84f04ac17c923ca56b4ad41d1541f8c9a1a122efc5ef0bbe157a9f7c2df284d4e26a258a76a65f1d7c368532195ea2bb454f943515f54b862a192e0820304048244ed5972e29dc1788bb89da71a74a634e1b8e7e1ccc368440f817e103a707ce0f1c363b542b18ed2a61f19bc33a855ea1ab0dac86a52118ec648425f3d0c1006e2f9a978c69d09c94bae3b283c0a59b09e491152b5834e0a72955c73124131cfc31a440f881e1f4a8f4d07920a941c63b4911689a304b483884d0a3cf41fc78e51dd8c0e53328e2c0b90539118e05d860708c61f4a41bc8370a690fce22a942d10c220941f951b1886e553a8a5c5a50eb211548a543f388aa0fca8c5c5e70ec2441a459c8b31d7e09c4723516d8d5251328b5c4ff28b1451e97890cea14312bc850511b88623862888c4311b6d428632684ff09214186100829ca0770bc46e0503582aa0d540be502ba9f6415280fc259017e55a27f8c5430aa61a1260fc2f1241107ee07281e10c7e03ac29f876d03f6307a6c1c36d074535fe26280e6885710acaad4d7d8a5647a26bdc0b91ad3075495a4d53a106111c071432582aa0c920b3c1d702cd2a7609d86a920aa0bac1008316832303cc08f40d997e62a72069c0d3032203626a1c753101e204444b88831093552435c46f9870604ac3db46638cc6172437c44a3a236128c424885e9a830c5c1744d3d8c0e117c31a4d39815e0352696c5e7206934a63b4839e9a4b0db4ab84d219b6e419a68fc1d9250d0a6e029829a9a3b1da49dd4d1990ca50b268acde91f020fbc7a94d079dc218d2308c0b9276640c40de861127dd340e2a0854d0d0932f622d91470a6910ee3b3843a996b096404794b2993707e405785fd0b12473406b4c838bfa4d7a195c7590a6a116c1954bd783862f5a630d45926390a9e07782a696a31cfc7bb82e894c329845a8409f806a07d4955809e98bf07a4a9d4c4ba0ce4f5c9f54c478eca0c2c3684c3b871604cca0f8c2f8d3e0b9a3b8c627031507f63b881fc981b15bc67692fa97f30074006811896c709e495b4a61871e29824eec0f3214d23b674d8fd309323fc2420c1cb039e27d2415c33d203d1ee6300918a8efb06ec0d5852d01c628b23bcc1e3010a1db2374c3ef1a111b9633b8cd68cfb03b424d863d08f518e698781f08c5b1da4317451fa7ae03146db44e7838e479a270c06b029111f60d2909488731a7427044378cf219c42af43d3871a18443a343c1962a18d20b5c16b1979000e00189d282cf0dac8704003886e34f40b383c107a6000c384850b0d0910de0b380030d821c243ec440d83b20e721e9c3c1000619340b387330e5e111c201843d08721f4a0b3c0030e4e064c290844702ce10dc1e9864b0c9a19242068c4b07824cbc4168cb5087213943e984b90f72181c56d8c05185a0d5422c8639145e168430e85a5185e46c4596925d1819103629185210806) (ReplayFast.packedGroup 6 0xfbc78a41bb85720f7a0bcc1bb05e2259c0dd82fb05da2614468891902f251144bc83b3076e4c744c081cb12be26343ae89e8930b032449cc01b0762004c1d980771bb52446178896683770bb407789730ece06ec1cf447b8d3e0ba20ddc2ed12e603bc3b38e9d11fe0edc1da882d12e60bb473180ef0ece3a741af81bb076e0ed441683b3263a03bc4b98e630ece03fc4d2898512be2604096909508f607644c688d10e9e02bca5541bb869223fc4b381bb127207644c6891111a21a544ca41bb83820bb407782f5123224e492e92d911a2265404e81ba9d3b0d846664e898ece0d7c1cf4e6392e60d8cab840ef81de0ec41d9951a9b071a4417c948298f71d4c2d08c7a92830bfc0e595148c47116c31140ef81de13d244ac763277519fe0ea8eec81df145c077447587c239b2077c0ef134911761b083a68657074419540ef822e11d413180ef07660edc474867f01fe257c22e82f92a3a259a22ec8e9022e2634279852108ba1d2c23d83b3076a0edc98e8967025645c44688895128221ac94086d712d620b44c24941876617f43008995217a25e244ac79f10ba2254a1393dd07e21ae222ec3b3076e1a3c348845c8cff045c17f8c93131911d623a89731272045c47481cb28ba204c43290f7131911d649c81170a32360c28580210aaa0e3c07f825d11fe26144c684750cfd24464c688ff12822442727c301022d36f677c8ead04ce38d26c1c0210aaa0d246c180ff12e6097449c835306ba25ac47f92330e5e40426c1c3591271326e05c906098af17f49ae49e98c02517a4f1c2fd2869273e3c580d082f30ecc1da8178935b0d5487a497fa9e2217a476c7631b05219e3ae875113d11eee1e391ac8d070a0c13f835f04c1191e0348c9a8a8f1a7c366447b86fe0e1407f895e88eb108c804446d9d763c141338e42836706cc3a3445d92ce4c744c043f98aea502a1efc69f05c90f264149328874f058419f41219f560f847dd40ef939e004c00d807b042e01dc06480ef07620ecc1da81210aea00f40f887c50f0e0f241f083a71fcd0f2607783b3024200f406483b1076a3f6c1d3d3331ca5077e7e483df07d63f82090ced707c23b7a077c0250762004c1da8fc71da203bc24a81211c9e00d404381df03ea1f143c3905283bf15641d8856f0ae63f4c98a8fd482430ec41d98fc1076a3f1c1db8fcd1da203bca6889ad092a15642a383a707620edc341931525da23b44c083c908da311a077c3b107f23f540908ed101de131c4bf40ef8762077c4e7801b0026534474480ef0f7a117493a40ef876e0ec47e680ef0c8e0ed47e383b31f820e9c41f847907961db40438e4e87f30edc1d88fcd024203bc76883b51f8e0ecc7e083a70ae60fe474484751f1a11ec0f782271fa111ee1db83b11f9a191c3e1887d25fe3f4223ac3b1076a3f1c1d98fc1139e0e9c9c58ef1009a393c239c1df08e504861d883a707663f041da8fc7076e3f347688f8502423f542b981df0ab2009415b82b9263a20b44c08985079611d47278473806a021c8fb43f98c7a15cc0ef803910ce03b43de87c7107e11e423d83c907961eec1fc876c82430ec40908e891da253442ac802507660ed41db82b705724c744168473076e0ed4416865d07623f347e3893918ae3e8c1b289e298af0edc1d88fcd01da315c2b48fd098af4ce47274c4783be15bc2d8925903e911ce1d88ed103be0edc7e683b51f8e0ecc7e083a70e263f4c2b785b1130a26040fa847307924962090c559004a151c00984c702421a12622c575261127ae3b390ac93cb55e495849e391fe26944c2898d09f2139a4ecc01b002601ea097c12f08b643ea4eac767073d273e1d983b11c1126ee34f8c4693731c5c34249b58aea07c20ffc58b03fd26b61d883b712af398c7ea8e9d09323fca4a8c6cb129b1ce438d4941888e23bc2248978922326941a481c1071e03fc0108555076a0edc488882d06be261412e8939127b48fc48fc5c51b7924464b5874f06920704298885f111e21743ff8617074e416c37e847103c609bc2ff48ef87660ed4ac2417988c2532207fc17901fe25ca33fc1c729f2217c447874f07620ed421385c5241503fe00981d9003603fc92d807b20f903fe08b88e90036004c83e910100c2111c03d898d22fe03fc4b341ab89da4cb42744179ab1225cc46881790356157447f8979132a17ec229867f123223bc4438911208626343b3935f0b46045a488c99512f217ec49c8cef0a362692477c8650a6a263233fc8d1132a075c2ac85470aaa42d492d89a50cfe045c34888ef127217cc2e58f830a325592477c74d2b1225e42fd8527162225ac4c692810f6b217429a47b3a1aa410c3b383128f6307245a441ab82f225cc0d588e88f5b0b7410941ab835642d447f460d83ae496a0d5c54703562344ac480210aaa0ecc1db88ff134a24e44bc896703ae4c748bf898121da2464034860d022e0c2421d92d906c217cc4ca825f0b963672306c06903920c04a1741ab91a256242ac802507660edc58882b912ce4c748bf957f134a25e44c08919022e04b40348301131a1144a2d417992e623440bc81ab162223a430689670ab2009415c958907660edc98e917f2afe1eb403489188f5b070c4bc896b1302246408b852701620e040aa812d06021eca306c8e903562c444689589134a25ac0e1815512f2)) (q (ReplayFast.packedGroup 6 0x290a00dc8db03d615242ab81e900360b244d0815102f226bc190845d134e0c8c2f9893b0b960d4c1208f0e864707ac0f4832108ba236c142801f217d0c864d0815100360b240bc94ff120215242ab81e90be624ec1ae8efa82f30b248be81791202153c49d4151864234a44d089910e9a236c2fe88cd131202bc0e8845b073e1d9c08b88e502a20c8a190c9a10036236c1c2830d0daa17f43a688cd022e23940578691039223040a889690db223d40cc872d116a1f943fc90bb06420b3a47ac8db0bfa02bc0e4838519ca4f820a8c8db070a07ac0f4816d06820cfc0a889829183268446088fb06ba231ea7f89349183236c14281eb003e07a422e90bf12451b564c8917d02f223ec49a854f86ba24ba164c1eb03ce0c1c17282e30e6206941d041518daa054429193e080f30c344ea401b91b6262403c81790a9e0b2446e801b13d90b2603c8179132226242a788cd0592236a2a7c07902f2262446d81e9118e24a40e885fd08b647e48eb40799312236c2a4855703d201e42f98a43121e2554465895305931d3c0e8845b21f614d203cc0790a9e0b24036890e85930b2403c854f00da23d4497454f9182231a03cc98905921d3c008801900f207ac0f4895b0a9e24746c68995067e068c870499592060274469495b91b6232c05781d108ae46a248ec1eb03d21174008801900f225a42a7c8db03d20d4c1208dc68593004400c807911b626240f581e911ba25542a781d108ae40543c5909f059211744de82411b9a2e6422f89d08593255446e81e9121a02746c6424384860b2247ac1eb03d2243c1ae8353123a117447a417983d205e246dc95b03ce07a49d988da931b168c3124947926a25a41a888fa924724d44b483531341236e4ad894711b626342334323a7ba21843fa886910ba14841c18691059e1be44b4832310d5236e4ad88db28da233246dc8db122a079c0648923046d26360f381e92119236e4ad81e703d2423446d496baaae0dca46dc95b128e51b44c6899512d6236c22889cc932b079c7eb498d92b651b410b81e703d200444f0896b221a425a4c0c0b122f525ae4ad8947130225ac46c498192b6251c22d8453139125e62fd8dc092e744fc216896b889e235a460c06d00de23024b3c943138e0d4c4d8495f869e54da4a4c2fb2a95251e062861318bd24e671f82671d6d24c67868e4a925f07a4914492b83d607a41b38ef688fb0b94171873108f9051e0e48069028d0ec619f81a31b1e0d020b6c16d0761249e1e391e29247004400c807692370c3403e491985560d1a488c4d31ddd23fe275954691e329dc2e58a7a91df1aec360874691d318a4315955a91c318245a848df8aea159c75e48d19796116c50d48c98e7e1ccc36448c38d36165a376c2231cc1153e497806d11b90ed6303952887670d545de43b183d607a4376834683772cb45528b21286a2cc207fc13b0d524fdc83340ef828a378a012c0251bf20fa47d2402587c60f846ff4021802619c433c927280371694641401380260ed407f8021004a006c1d88013076601dc9e94021804203bc186830b12e623444748967029b1d6c5f540ff81de49744b9802507620ecc9d68021004a03bc1d883b3061623a44b381cb0256545440787a31e8a0532010c3b107663d1407f88c3088e23a4010802512ce04aca10898c81ff06ec01080ef0036153c07f8973042a0f9a461c3b107663c222acc30d1a4915560ea94dc87cf0c3411a43b78eca441a0ddc01b002601ec01081bb0036153c1098dbe837706ec010892b12360edc46483e7088e1134477892287cf009446f812b230a07243d188610a62249a1dbc8df02560ecc85e8923004a249c91e81cd089247aa098c601026106ee0dd806107620ecc1f3846511e201bc49541bb83760edc46f402181de00841858013076b0ec400d807b243106ee0378dae804300840dd892b11e2009400d83b100260ecc03d806f0ab237aa0ddc02103760ed21dbc06d11850ed687683b68377008400d801300f64d52010c0ef0d3e009401085550376098c4ca91cb04ba36f20ddc9950376006c00983b5076e46ac03b43b7876600941d883b71f123e3c1f48dea876f0ecc01283b70ab337b41f08df4876f00941d983e307de3e521dac0ef0d3e472c4a4823d11c204b40e58931004a0ec41d98061029a1e7c4199587217a251c56683c7088e46b20ddc0ef12e61d9c07f81bb21fa11f423d41bb847a03bc4b9801b0026276492e807682f317ac13e402591d224e40bc82ed01de1564012854f0572244434f81bb01fe25cc92e949483770bb42ac8179004a0ae40778911185e06d41ef83b3076e4c740dd893903960bec48c898d12d608043ae895f07660ed447f8447089e53244bc48ffa2d20d349bd88fe922324e40778f1524ba2442433c7650d9506ee49c82ed01de483c4b982f102f2006c009807b046a269443381bb12cd219e0e580ef0036153c1d983b7042a4c7434f94c710ce257e1d98995131a26044af90bd13d225e24d2c93905da03bc907897303960bc40bc83b3076e259c4c6896b13964c7434f94c71f0a26924e5c3b3076a111c22584552992272a488c91112e53e161a791689e2b246417a89669df302c4228912929393bc604e82411c6136be03588c8837703bc2ac8025040206ea6cecdaf1b39398e42b91cd0b112b2e5659264930b) (ReplayFast.packedGroup 6 0x23620bec01b069205f44c48241106e10b40be81dd04820c844c48ceb11b602bc73083e919910c8600d88db13a226fc1b6836f06c625144838bd7136509060ee817d1312006c46d88d711ba0c8446a836f06da0d8c46288cb11a6071c1208b991a321f9a190c98902fa006c1a4897283bb23344c481d102fa236c19081dd044717f48eb41dd83ba172c2e288db015e398403081d10eb249e487d81e7295e243a0eec5cb11b617f43ac85150b0e463c46d80af0bfa07442c387e7051a42ec2e385c90b961d6429081e70c4620ec3ca80d701aa0184111804903ba08dc45f462399d60fa40e887591df10776402801b0692236c1c281dd0056088c8a392af0db21e0c438808b02f1161e0e8886523e5145600d8907137e0dac4a2446f90ca14d2190c6231311063600d88db13ce242c1b583611c22253a0bec18d064223340be89890036188c237835f12d111be4df89b11256161a0bec8cd0642063400d83490a2a05f4237842d120911be0e8801b0692236c237863b013a34e480d8863102249e48bb89c713621b8c9f4446f80360d24237842d128505f646d801b0692253c4db890b013a05b40e18d3913b61e340ab87a902f914564668321031a006c46d8515129e26dc485809d02da0d8c0e18d3913b6279c3c681570f771ea4aac4515831a2334190801b069207a40e8851511ee240c0b68363121224f4486451583a2236c28a863b013a34e480d886324f21eec4d983232b051eee00d816d06c6277a31dc93f02da252a28ac93508df074400d834911b602742378d3886430c84a80899086430c840c6801b0692236c46288d711b2232c0e3815504822e643f387e310ca20048b3871d0a6d0c860c688db064227244a7890b0482070c04e8b99239a34e2190c18d0632236c19088fb064624d404e95828643236c0f489071de225120c6c01b11b614541b5836106de063446e8955137a27444f3824103a22e643f38793216201ac479418d803614541b0836b031a262400d836106d625a44bb88db0c761f9c1908b988c771d3c31d418d80360d2446d88d711b2232c469874f0db209045cc87e70fc621944009167031a14da28ac99100360d2428a88d9085a235228ac01b11b61eec41c862313ce27241b48371136e253c1208b990fc61454400922713b520e600d834911b626fc4e3836906e226c44a1824117321f8c28a8801244a270a3ddc8db03d6079c43f87bb03a21d3c31189bf135245b44f489c08f77006c1a488db03d6079c4e289c913561d448b6953713ae204c41c87ba90ff006c1a488db10fe27144e487512a6e204c4058793213e215caa98061124a079c11b487f80360d2421681d100360d2446d89bf1e2a26c41b2816d1286270c8f9923f10ba218c84f901b173209bc43f4f1586321bc400d950106e918ee432949c8c47006c1a4842c8b0f236c300852711f6070c4d0801b06920e141be837712de098c18c816d0ea247d44c188131016203436b91df101220e484f886b111e1bec2b59193235a2e642c3863b0c45243e11b890e9c2342dc4db405d80ba3842789c75923113c3e04a85c304b93c3606180269df70d5c2164ed983a2541a769d3d7088236da730c45b22553876370871a9bff2dcc5d78b8b0f722eca6fcd02b1b6e4faa4e7c73f0e661b2a493c0b1025a01ac49389ce97f70724035913517f537b62c6953e890b121432781028027004c9754dcd80264c3a2efc0130bbd371e009957c9b5f004c8d84437802610da6c7c013237d05ae009816a8ee3004c3b843c180260f026c6c01321fd189e00986268baf004c2eb4d77802655426bac01322a135c60098f1294f3004c53c4d6d80264fd20aec01302b9348e0098d229ab7004c7df4d4b8026458269ac01324d9346e009927299f3004c8684ac580262b1258ac013162933960098ff89977004c8544c978026426263bc013202d317e00990188d0f004c34340278026009a2afc0130abd2d469308096966304b4a1044938caa14042494aa5807218fc949408981d618fc044445d88ba085c85141b3862a229c6de41b1836206ca3fcc1c70ff1257e3a8895e93cb0e3c4f249ed817655a2215cccb085527660e6914a939b073c76c49cb816246923c0d3d10f011cb6240872c936b495400d45578ab6155a48cc165123126be01e89b4934f13ac76949a58eba53ca4ccc7672b010ff62b483fc9083074c4204995839e54524b3c75d2919103e305840e92b7000c64b4953800633e24a3c0031a6924ee0018d749273000c68d492f800632ea491c00318ed24760018d769203000c6ad48f5800635b2472c0031a95231e0018d709183071c87947f98e9e26623f2c1c128f91dde0f287768fbf00d495c471f83821c7a3c0c5bf20b11cb62a694888dab0bfc9f9462383c61f7a2e6c45723a1155e35190468a9f0bc470e445da90211740f484650a9324e4781445daa0224d21d3c56d0b990c8e46d89690643090449a401ba9fe24d400d892e859702ec3e9422b9c620994713401b8456006c85a81eb03d2006c77b896912de0d2c463422b8596006c2f8822b059724d40f581e900363bdc4a3892e859317f43ac90bb0f02188a00dc01b125e231a00dc9a1118e098c00d81eb03d20d641ae8967074e2412121c2cb034105e619382430651054680e8536803715242ab801b133653fc2f9893503d2))) (q (q (ReplayFast.packedGroup 6 0x26ca4dbcbb314e20bc45c849b3806a4cca4d8c2750b6230324d5ceb31dfe099c71d49a9960a112458649a1a5ba1de43c14991a9c628824c4d455168925de7488fe91cae3fb44bb8eda8a0f194c15b444b8a0e112c67f4507978611545e041b18a0e06c24c1c6e102dd0f2e04383ca92ef03b4809497596962aa459d8b4513c62ba2204c16b0812025a4b9c16902ca009a4b7c9ff089a115c59449699e123c5c92b41338266040a442d1fb0681211e9ee908b26051fc60ea87468a67073403783f289f713ec22a844b1406158459444fb96662814224856116550c9e303845f23c1002636d81c70a6621744288885075a055c27d885f0f521ffc43087f507021d546408c7d06520c9c99e8087021a041c3bb929b2052211c00487f124920a9a4b1d0ef0b7a109a4aac25302d24794818405b80b6015c0de40198c7a006228fd34d0a3e4f5a4a5c03f0a5925169eb92d10616415249fc60708be1f4c220946491371d54a11889b284d24f604881bc926b1a7ca21492b8db20d5427349279d823e041148de8921f0a44a61490d9efe3d441f783e11bce3c5c7ae490b9c8a38e41f783e11b223c5c71d405d8e7e164416583d8800b001402e4909800a37b2474c00511d123be00288ee920f0014ab34905800a50ca282c0050a090cde00283368e0700143814903800a4fba0c8c005032123ee0028cb48c23001430843d3800a0f4a47bc00513b923ce0028c3a8d43001435048eb800a362a46ec0052abd235e002955a91a70014aa048cd800a396a45bc0051ff9224e00290d8906f0014701477d800a4cc2329c0050ca51d1e002923481f7001407d4743800a2b1239ac00517751ba6002911c852b001414a46df800a1b7a36ac00521c518de0028fa88c67001465d45d3800a4212296c0050c6d03ce00280f28a5700143a341bd800a06f2294ce052a4913463a59468899f001402e83d881d303a40b981148223153432882eb29ae46d2017c53d07fd0016088852b09da00bc684852d0a5600149a783e10ace133c624803b0222018424a84b9094a20246ac8d4f1032208440e863d01da20fc3ce887d25fe1f8c00c904d09a219aa267d3a3022111ce5f1904e822300bc1dc852d0a5600149a78d51191e3422017c111084a044420f87430e6a18cc088802f083e1df2017c111005e107c6b9402f805e0442208cc1926fd027e0bb8271013d0f2e82b83ab806a3062088c0051a7e4dd469783ab0222351c267852b0a5a13cc27686ad092a12ec2528c911a7603b468485650cd6222c41f8c6f08f2104401983c7079625d43b64111822214ac46684ed1a7d10460438085106d04462618004805f12dc9b64005800a1b540178cb31a12234c65b83e9189900be9c7800598a61ba436a80050ba631249c98c6e800b1b546298005084a108c69b88d71a1100160028c6f11a6107c6848c7307ca31e2002c0051a8a234c68483e91aad0016017905704ea1f143cd8787082205c400080a5000a01ac08844118a52104425b8419083e342428e86f107e246642d88d5c8823415c3e287870f3615bc13a802f0a5222dc378851d092a129469d83af01da104469984732666018c08944118822105466e88931a6d22de82b87c110ee15bc45b919919ba16c42088d3291b32cec40bc8171689235e1f88c548dab317468486d507de35cc20f8d3e89a3070426843ab87520eac69748d5896e13b2469c52b0a5a336c25b85411a1d13162628c8a8987130c94748398aee20e2466c4b9098634fa465c00b2321231625d90a6917f413c40c80e501d618fc9bb8571209e1f8c40e82f925c922de134931090ff0a0c13f825106ed20ee01f81188dab0fc41f286d518b920e62de871504f217ca41bcd3308223372404c56700760ef23f1d04f00764c8a36ad3751aa10fe698d83f88c7715c488494288a9f074c6ea44cf8c7a18fc69d93531a2d0da634d86990e7e35c493b43238392249a190c54f025607dca2386d485931d3c8b842438d2e133a0c6c5d90bc6157a0bec5dd0bda35da0b6c2ed1a3a229a03ac23500f90066076849908f100460b682170032079c00880751b7d05b6466817d003607a40c68935134205b44b7836306de0c8c47d809d1c6105b60b6875d131105b61c7893500360d24a9b881310161ebc3ff824311f60dcc04e816d130632044c44243926a236c00d836912d2489c2888982831b05f44d085f1295d05f646682c92a020634164817d04c6236c057842900360d244c8896f0bfa1d340e791831026202c40a8809213e42ec2c4832106ca25a436c82430a26260a121c8db070a07ac0f3852302b621ac0d082430d120494175896286431bc400d837711f60c640b688b72326260a0c6c91506421f8c4c8898908b60632164c9150642006c46d863b0fc620dc1b08991126a0c8c2e582c9131120de19087e30de2006c4c8893506f623ec3a685cb02da54c44c147e3978a05f231dc96f00360d2456589888643111c0be845f119a0636378832103a2073c0e1818d0c750c8619089908d9b027490b43218e9a0c84432925f13110c864c4801b0692204c8c188db0bfa25bc9ae8321022d090e12188b48c77072447546238f064aba2c3c69d0d9914568b6831086430064008830d00ee527a0c6c18d13c109060e880d483bb1d64312417d83ba05f422b817d29c207760be88d70892) (ReplayFast.packedGroup 6 0x521c1bd851908d906ce23291590bce098c8f081b3290a0df20d9c16d05c21194a4792ab23c235047ce91590bce0b8413191b51af60df20b6c2e12472098c0b681b30c1252d41898dbc83670b84232948f22b2179c8f081b3196a55227c5c38903793b7671c8eb104ce3bf265ad15904c607546bd8cb487db3e2c76e83f107da3e3a76ecdeb07d637d272cc6cb252e1b4207fc0ff09e5300e72c8edd04e23ed2139ce2904e6392a599c4b720452b3e8b684f29593300c5678ac906a62b5a582cd931b6609d46fb413196122bfc57e8b0d02622c12002c005166606f27d5cbe31d9e234a7d4cc671a1609d46524d219a4245b27d2c11716062c349de8a469f2b38c412c83891212096419984ce9f1336d4629827516a53e161f78de69dcb558c12d4acf86960d645674c0386ae0d741a88c0284b3096c12c854b29590f061398eba85c34d541e082e104c616041158ee5046243e4787846308ca54a47a0c42512d13bfe1f28f389dcb0b842c083c100e2006c11a84652a523c44a4789cf085e30bc2bb864f002534fe75e8eb307c23ac266ccf3b1e7e0fac79b426584ca3c0a1e0c46500e60b8400d821704c616044e49261045616f466c92311dca08c487c9223239e519400e834321ae046415683c12426519c58a84251a7d3b96170846504c616041158cd9291e006c7d28235040208248e782ad031933661708ee519b108ae914822b04e209ac7534ee593360c4269fd2311b563ea47c48d3f1dca38e41388eb09dcb0fac1fc8ebc9cdf3de41f58f4c9a7f3abc9808f3699b30b844cd90c90b6d178613192b719b116de7918e3504e23ab22c0c8b31d5e38dc13a8f4085c34d542c0915905c24974131807308ca48c4a9486050b6e519c2f3837506fa26d477f8d688b034564170925d04c61194a4795290f0207547c244759cee11d473742e1a6aa0b842329231291e3364038858103b21da49438f948b030b84236858104c6179c28c837c88db13d423643c18ec217841e04cd999b248ac633458185c240222bfc57f0b0616041ec8ee485c34d54131915905c216f411890f928ca5144232948f199e0c4469f920905d53ea624a877d2a693e5631a8d190e7e3e52170d3551a3a456417080b908ca2eac07181d52a910b860389159046a16f41318f0f08c65144170948f1f4a3e7410a4fa5a5560b9a7cecdb70b263e569fb8f599ef23d641f28f6a85c338c495b862b0c520374541852b05c232d27c6ce3304ea3c8228ac51509e5087e2b7821e908b3aac75c88451d813e2675b93011e9127e60e489f89f0f343c1734f858bce55227adc091279d3d1668782ea8fc712743f14f1583ae4b6277fc55f056234d235cc7530d711d2e3aa874b18813be6a308a649de3255c5374d73828a4a72659c2910465040608090548ba70e2429585d31ae521169d08845253523ee65988fa996b488c65a92b7016a06f276fcd770d913b6682894b49daf1d849b04ed19fc63fda762c5171a893b0e48c8d349d1f52149ce4e318b8238c2742c7610c5d39762bb88e90d09396e2bb92e10be539460b281bd01f20d1a09ec0150279393682a8eee9c630cd412d4e2d880e1f4a715c1a90372037a710d1e92091385e04e8ac29c23144c37749358ece24d2706c05b04191c4638387109c0b4b3c0d394650a962332701c56920813666687852a9b1b0dd415688849833005460c4b539b1a36641f78b529bf70ccc0c183789bdb1d7c45b4dd189a653026e5c4f31c11372614782ea9b47182414288db071a1d946bb852a9b2f1b541094d8d9c9a39441f48d969b17040c01345b98b7235ce373855e9833002c60c4d5d9afa1a942af4d5994ea355e17c8b949aa32e6c17c8a7a9a9f285c4f982f1142535362a9825e9a8f35a41be4d4589ea3b3c2764d3f8e621d94a6b831098f3074476c8723268d305619a837497e32fc463c8c149a77045c53d9249173534de8bc8733277534ce6e689ce9a5f13b43af8ece8e231c442954d1992120f6268bcd171d1636a41f18e8e9a2f345c1f783e11b45345e6d083e91d09343e35386a30abd342685793da99ff1af4361852a99bb3b0c76383e11d89336e76f8ed107c23b5a664c5bd0abd04f600e813c99771c641be4cb78842038265ac33301223532659c33303793246382870f0a55323e35f86c70a5531f626c852a98f30be45454c7387ae4e7426d9077037931be3438d35012d300656a8351180131767c38fbb0d663ef262ac7370e8a18ba629ce211f8a38341f08e16930b372462989851b95314e1f083e31ba12e666bb86ca804b00945cc8f9c989b273c93b4c49802a52d23d6c5930f5930ee3af871a9833005c6c64bf389d63bba5f1c7390e5e1b2a5ebc4870a3923464688bcc954f01546db957295472a8c1ab8359154d2eee09e81bc97333eb41f78dfa94fb125427a8a7c972335dc31947638ec64ad2599c4db07ad2cae91c9222958b115c5db4a838daa0852501d3430d9e15dc6bb49ff81ea009a4f3c4650bc6004a4f1c04f287927862bd84b3283d277e50d89f3021e27da4eec9dd1c5a158c71549dd8ad215bc72e49db822e52a453249d79eb63dba4e8c093037927260d481b901c5271602889c483db4aec0f649c78082129c27984e9270e2716a47807681b32fcc54180d8938709fc1998282938315cc9a249bfa48a3cca4dec03527fe)) (q (ReplayFast.packedGroup 6 0x2a967a98f1b1d622a947364e7f9f6e3e7c24e8e7e9337193c4cd416da35605b2766cbe5176e0d6c5604ec394ea0bec58642e39f0e079c17149c38506270c1bb4eaf804e34d45a84ea384fe36041304dc79e4a4bf47564d8184fe0cb41414d7ba01609ec19d88ea9ad71964a0990789ad300d497a4bf189e613d45958d808e5b13cc39684f495032a045f84d5d849e0d1a190c5e9064134765db8c7194ea0bc45ca4c5586ce098258cc0fd0379293e58c8a4e984b4ccc8f7905c8433332c10c8ca494ff0bec1778a7e890312049c34b6b9e620fac7924b69976e35ac5d34b61861a0dda578c1c515e12bee1598c2505692bc63a88c7095d735b44ba44858d02121490943b387662e72566ca6b22262e2a54fd2d1046d298662f84e4938f01cc3438c5f01f613a24bfc7611b8e18bc3018dcd119125d60488260902f0cec13d46dfaa0205b22dbd4d504fd155e07d833688cb513413f445d8e9e25fc29b44498d3a4cba190d3490ec23154190416da2de05b2190d26f1b8e313436f8dcc82db16dc68e845d02da112487c8d7b08ca0c841008ea2864305b42248d7b0b6e34742328a6108ba4c8440b9493064111962328f110891118e52f8b6905fe2d62224c4650b6e112411e863115d6079c4ba8449041206342ec9467040e4aac54f85b700e6155c00e846307b2523c93094d728de400427491cf09e631bc20d81de88932a7c9558aeb0b6e347422e816d15da291457d93d715f20bfc57a8449291e4fdc7cb497595d616dc578823d15d62bc454f92d102da16dc68e8a61255618c403882150a8225d47cb89c7159925d685e816d0b6e34745308acd12ea14641e14af1a50a0382575c4650b6e08d49558a9f0b6e347422e816d15da291457d8af903960bfc57a932122ae2bac7098af09557037406d81bc953f11943b285b7255618d41da89690eca39649aa444982da16dc68e845d15da1124a1a8aef290a2a7a2dbc4650b6d298e6ae852a947b1d946e345b78b6e2aac11880e0936b2d2c7d08b3a902f205c52f45b78b6e08dc55547f986aa1fe22dbc5b703b203740ea86310bce0bb40b68a5c902f296c5319435147916de23286310bce205c5b082ed15560c1c943816d168a05b408b8a57246218c42ec90f900e616dc4da8061167a524c8ff815d020a4ea2578c51915e12d861858aab88ba05b4574481788ca205a52ed4931689205e87c8817255618c422e80c9291e038c05a922328ce2974a25951709e613a49b98f0894bb205c8f0831092eb2974190844916ae2d84a1a8aaa86432d645b48b4f12ea0c8252eca5d0892297a4cdc64d020525d65b58b5891c31824770445d88ca117244dc05b042111768ae846501c211744ba88e11336076444d944b1ad2182410b8f7701b63ba4279813b280a4f926b4c8e103b2085c851900b01c634d4020897528963c22470c46512ea085c22e889b291e0c5c4704d079d9a4bf47d14bab9d5e4bf479b4a599e9a4bf475d497588ca0384232897493130cc44754975842e226c9558975291e26249ac859500824fdc0ef4989842e226c8f0898892eb05b444d91e1042e29648da80b901c607544ba4a59842e226c4c4c3171dc5226e232889a8fe30df43f88374913703843b286350c0e05b488b82171eee26247eb45b7936a0df41ba90d728ca3b0a22eca59042e3c2c52c845d02da085c52d8b4d16ba2d642db85a71135271e2bc89c70785296623288178eca18d4303881683f307e459b445d9ad211742238217071e0c540b68a59117a3cc42d38b6888bb117410b838f1ad20c543b082171756341c7714d6988ca085c6b4838f042e0c3c77148178c623d0431a445d902e05b452c845d071e3eb4a498b6a9f5b0e3c1be8f229ad31d9488b8d06902f085c1c7830e88bb119440b834903aa085c6b481af016e1174070481782da205c52cc2fb05de296217ec2fd022d3e861ad8aa89f3b22f45b44eff917a2d12088d459022212425b5d45716d5351e24e849b1f4125d64ba811692d725ac1be4c478816157a595c4f30d522d5208dc03f2016046a564c1f7041e1b5666586d495470eb462345b7a79a296a170cefd07de37120b6d35522de119477f915902da08ac2de899b05c2098c9308b2b24621d946a38aa315920d0c9f190f926b216dc02086931e1116de16a846d0b6d2cae8ac82e104c6445c5954eff82da119479d8f3f1dfe05b479f84651e760b841f5923b1e6d351e6bd94651ad112ceaa784eb09664bc268fcab706b22b1a65ac351156d2c8e1a58357156905961a281650a0e0d0222ec7e1031505b60b682e108ba24520b6c46501c205b423281d905c2402c59180411a6a038a591c46502da478468f896882db05b49aa49e78e9e44c20b6d1590bc617642f3816d0eca0b8413189e71646428c5cc837d06ea0584861851926252c8e3b28465222e45642ec85e704c651946a349e782da1d94232911722b2179c1708263246218d4a478f7706fa0dd44da830f196a521c4f340138eca4aac00985770d952c6e5288b2305e22c6a58ccb2105e22c625ddc6e9177505b6232816d01c13e3e29492509c2338441bc4f0b8ed20c4c9dd4463880e118a0efcfc903be3f041f28fd088db11b408b4d418d4a165a236c30105fa29aa0d9ce491d82099c785416da2b2179ca3382e104c648e4851816d036618247bb8b15296a) (q (ReplayFast.packedGroup 6 0x11ec44647e184fe170c34145058a0a1a12088c07d0fc20442372cf0f06be4b6a282d49911ad06ee4fe8b0f08b62c32088cfe3008e044418b830f071601f491c948f24c2361c0ea869f2146402c57981bb0a0a10647844505862e1b14363900b061e0e2c3f5923b09263fd42828b2f08aa2cb2282c30f07160c5c64786c720160bb42758eef2586262493341bb9eb201f4187838b291e49847f18d8703aa0c5c34f90a32472402c579804702220bb491d86e50a0a335ca9a81ba8dcb011c7fa923b1fc60c5c187838b00fa48e420184050d3e428c8059261291e2bcc24a86e5102e33fc21b87cd0b2a0c64933841d06761f5a3a1c26314fd0446088859d8832011a088c047062e0c3c1c5807d2146402c930948f0fd604442258d8703aa100c2ce85050ac235d428e45058d861b1434f838b1fea33fc46b850520923bbc96182eb0a824dbc37186848b3b101405d86c50cf219c421b8d230b3a15847778ee882230c3c18b869f00fa428c91c900b24c2523c579838b05da011c3f587430d8e112c2018b0909da2c6c916811109d12c6e80584930fd6404a584c317061e1a7c03e90a32472402c930948f15e61d0c27587eb008e112ca428f09062e1b1c805830f0d3e0e2c1768ff51dde323c175898991d62624371833b045635ec52e4af387162c6a3a1c317061e232403e82bd1fc615843a18ee8902f10745f7448d89fe12323eccfbd007600dc7114743a14a35c2208c54b0d05027e36287d8808f011c1c3807d214648e480580c924c244040ec8b5b0e8600a402088171eda38fc7a48f611ce23adc2b38087013e3cec20892cd084d104671f80871d6e15242084817808e01f43f0c387291e49840ec8d871fc51afe0ea8e648bbb402c3f0807c87972c245868a4716622c0a023cfe10fd6177435f82ed08da01f4a478ff72476010494b807b26b2273c023847b07951afe2ee807d291e49844e4900b1fc21fac7fb923b00822ccca64807b26b2151441b8817062e0c3c35f93df0572360457984ed263a1244288837d0b022972579c4eb08963d5c4eb8fd715e53fde2ee8426922b3ff423645dd884a177240bc44b1e5517767fb88170ebe40441768713139e2f8c6f686370bba17b477589151731404603e948f24c22724808900b0fc31f8441b883aa0233fdc40b875f00fa27240648fe10fd6402c8088f091ff2124c275901397962f348b28bb0a0231b1438a8f251d5a38d47948e691e46237c043809e902f205c176807d291e3fdc7848ed31ffb3b8c23d928a96374e2c58d82ea902f01f47be830f1fc23fdc36386bf291e49844e487eb1e12402c02a8ed31ff20bac26984eb102e0b2c6c3873b03aa142428e48179e1225a468c83d911d6262440b95329ff34d3c961860f05950f4e1e9927d05293fde18b8f7d08db11b45238b031fe70bfc08b4fc584920dda58dc03f1f8a4e9a446ced5111a113c58d4fed86ba0d5c5de46338cea18ca7f3c1d90dd201ea7f1c7eb08953f867d0923b1eb13e867378f6a9e5b1d9c8214e25887e10f491681a7036a535268dc7670d3e346a6fdcd810571051e3d181469b8f17042df8cfe9b3336049b742f785ee299a552c38b0d3e24124abcdab15491f7e01e8e248c730e2c6cc458baaf648b227dd02d12ad0f2e77180c91e4e158444684fb2a4e3d5c7b78e3f13ae3b9c2b780350fbe162c1e5952b0c7122fe24e88be97eb40246fd858082373a045fa902e80033c9471a80371e6615b403e80c9201626fc6e38ead092a07d41e587c51e521e1c0008171023639a4796849d21423cd263bc03d1f412cae0208c771655258e2a5854312c53df67928f2b07d63cc2793cf2b1e620f947934c4b80aa2a9c62583d68e8b1d1420a851d1efa518a7eac52b238a5132712c035007238924bac16112e92a9655292fd077a3b049738eaa9fa33bfc5764f8d9b563c2c8028f1b209e207443e928d1f1a3aaa7bec4d70a062aaa69ac055164d2fbea9a8a59a4862962249c4931ce52d9e39c872f0d912d6e69a8cce963f3d0c735849d1e6d2c5e5ad8c9316cd0f061e08f3c88e740242394a7f9e1e4022446ca4d162e0bc458f47858f0a2232527ca4f14fe2fbc17a8a6e88e754442398e391dfa02147be4fcd9e7e3cdc1f08f389f9315e41e14fc583aa1d0a249d2c51212134c2494473a5fa389c7608ea71cbe00dc23992dc9e5b3c9473484991e593f0636792c51ce517ce2a285f29f7f348c2214fbd9c7200cc7364fbb9c8a3af41388f3e9f4300dc7134f7d9c7239b4758803308213c7e23082ca9e03021c20841df9556077a6b8cdab1d763df478f8e751e9a54d401c92bd26ed1fae0b6807c811b1fac813808c8d4f1a8c3538d7124dd38160438f009a370c24a73444d834a062a191c44d064500867db802096a302d45a84ce583963e823b8c01b0ee12c8e5919496851f0a3c70240e9806603a2656cfb71a3525567db8ce484330864656474b8ea61d2a36fc1c7215502f605e8954831b1b7c0c649a788a6458a09ac135134d1b7e36f80109f6f51b400846d583ee1b520fec1e103f93eb63a9924e8c230e343084fa18bfa40ea045c1e301153e5e7278b0e92070e2c4814f87892a4e227bbc26f228d198e3a98662981b09d46064a7983d629e278dceb11ea209d471c4f0b9cbe39e413a8e2292c7154c4b147d79ef63d3478287d71c85) (ReplayFast.packedGroup 6 0xf52579c0f9056d2abe309902f018a54e252ac5ff0dbd03be79780ef1ce9221ea038886949b3adc6ef82251e550f569f583d51c321644174429f8c260a7a2e9cd0f0ba528ee6f9906f1f350a7e062829e93e329444f88a3b14aa36545264a4f9bce36c413a8d9090f7172c3a695308d3347cc730885d032e214489943a18d361a62177c3a114d60bbc53343a185f60bd45c54395872a3e3c5744395872a293c52383a110f5293e1ca8a4f10f50e561ca86ce949f05b455743959e5e386c8638f8f161a291c1ca83a182da293a1caca47161e11542978869102a0e544fe806b15e636e21cac39516261c5c6f683a12515293e52789fc95e701ac58787590b9a09c413a82671bfa387c41c8dce95e3172c3104395872a483c5814aafaaba378a527c06b1bc5270e21095428d331a640c648ff94ae2ba417a8b369077295c0378ae8902f03e415c47eb8ece33321d0c1d90ece0e823f0cba7069e2f922eec6c311ae17722f9c5530be51f7e1a989e68faf08740f74637a9b6009a139cc0304e609d413b8eca8c23113cac845dd8dde33fa2c9cbb117422f4455d89e50db22bc22abc7590e9a30c228fc7df03e9113630994cc830f06b42264183830e060c0de45038e821cdc36444939caa045a239c38b01f24812215c541221506c608b81b1022e2bfc17c8a4681f303e458c43cb955e30046d6432f8b263244a9942f7831a0a6e30285968433371c21b41b186020bda03dcb45283a295a023c27f1f8a0a0a000d2390002402c023807d007e01ec02893590432205c23d811f00aa23fc14d844700c23b8c0d8429b9076062420642198002402c4628001201620ec023807d01ba00fc03d87eb04320e1c374817f07461d9c43d42198002402c41d807d007e01ec02890a3062e0c3c34f818115e506c694583ca8003011c20f8817008e01f406d84730fc2000480582190d8a1b04276920f03620cbc97b93ad0fae3bac0fb90e7053618dca91842b0a821bfc342432f80fa011c805800108e6086440b86c509da06c490787e10d262caa10cc07d008e11843f0881701b62cbc03e804708c20004239881701ba1b0c2ee830f070e0e8ca8d8055164e41a468c88d70e021a120d8c38b02764fac82a8aab26de35ac19c851f263900063f08473102e01f402384610002155c27681b1241e0cbc73984d72016011c3eb82191556140c248854d21ce3b8a197c7d9149e3ccc7348f351c6a3c9444f88210f8e4cfc75641b188e601f402388170fc211842ab84ed265a000480586ad01ba036c3f586c7061e0e1c1d1832f166239cc24984d7155606c428181830e8a0d8c0b7432f856e0acc283832f29320cb43084557800254d42ab920f149e3cba2abd5350002402c356804701ba036c18783870ece0e8c4e18bbb065e2cc2000c04707160004276813b1556155c9f590551b6e2c266b5931c8aaf0e2c023800109da04ec555869f2a76037406d87eb05da1b1c2ab916d1b6e4c740d8952304fe4024415cb17167645945a24557871635ac9c3931d164e20ac68c4001aa7654d42ab8b2d0001155ea9a855693871a743644557aa761fac1769012836306c42ab45dd96120e2c09d90491a4235ac55544738bba12e4023807d0fc21774805881709d6125435680dd01b6032459889c305660e245dd833908e5270e40b86ad092a1f84598804700fa1774275953b0d3e270ca6380010a322ccc1418d8106ed2cce1be858114bb2cec52b82fb15d1270ea9d838b0d5a125459882ed05ae2aac28b851913862fd452e4b318fb23e344ab45dd80fa011c2308b09008e01f423087e1102e036c2ee8b2fa41e546c6258db716573b8c3ebd28b0001177640b869d008e01f42308b2b0cee1f8406e92890d86177402a8b271b6e4e7468c9289092a12bc28590490f9a0c3c18c83a31faa1f5a595c7e117dd2c269a7951a902f205c27a87eb10f52b4ea65864f131303f407c8f8b0569205e3f5881700824d644c483131dc6045c2d38a4715fe0be47984989902e428c91d87eb165621ee2d38f78902f1f8424a87eb102e169e2d38116902f4d44a8845a78b4e54f23f0c423008d177625784388b3b40241968580808f16740234111aac22d2a023cb2f00fa177466780b5220203240888f49008e3db47b7856d1c7e00dc75b89d70fc2205c78787891e0621ec98685a52805205e71f89d70fc24b747878f028dcb1d7c36545dd8bba01f406481111d6e3db41138f490aea38fc5978f6f13ae4beca0087c502e2207c8059319107639c40878a468bbb044403e948f1e560c5c9308f491fc2044475b86ad19ee011c3628f710bba39c424e863b25fa18fc1318bcf0a924cec78e41118dca48ec088807d1312205c668856108da1cfc3998e58902f262403e948f24c22724372804102223f9c02087eb26b2205a4c4c6e52476044479346e5961226243724a7f93e629d422d8a768dcb044458480470fd629fc03e9101241e103466786e5016a2cbc3f0900915a6393c52b4b2f883a011a58dc5f104fe0a0c1b392da961301f44e4948f24c22c246c381d51cde04440238a7f08da428c2ee8f0908062c6c27683d1165e10144464b2f88da3f04596cbb114de0bec5834b1b88da13ac77794fb1dc64a2a584c07d291e04443f58a7f1e1236dc40bc81708d929fe0888b6a9313334403e488d886e373428e48179dc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78431f8ca081e303c42744b4d8b7a52448e7493194b622f452f481b969a22f45a7426b839a206a07ec2b7056a03f486d426584d609944984b2396462e7465a8b3a85270a4ca324ceda8ea488a672ca57168a211c59d4ca984024faa135ce291d5209ac76546a38a9a1a8ca4a4b5b96b6045a601c731180531760e88a169747317408b4b778ea6187a5adcb7305fe2992566d3af177127b607c82b292af01a48974949a882206a0afce911fd203b476d8e571d163faa0a3c75b072e2524407819b028d025e0af80968fa71f4c21f860f07b525565ed8bb5172629cc6728b768dcf0c2c11b8291085d015e349902f00ad030e22093d70185177e5d18d651765164e6ef8f5707d23db22c6cdb7088237f22adcd4b042904860908fa2890b108c2424185895654720bfc18502fe1ba2242c4851e1114260078fe4890b1b9c2428d351d2e3c5c4aa919d019216349628ff50e76000410b85f104c64984284851d092a12ec2ad87d90b2638e47a78eb11e023d1a2c9c3eb188a3af22adcee31ce23da424c8f48890b3a5c2f889550b261b9c36284f309b615dc000823100e613d426085df24c2484c65484850ab62d6c6e345df8dce1b14230842b2739164e3738e970002177c185830d296608c44aa91c50be2171421189c9191e255c27589ed273a164c17685130f9a1afc082844b1ad62b340e98cec8b271b1c03f8593210214722c9c30d05da2d841d9844b1cfe164a4abc9ed269d177e74b86e70be2255427984db09b2000410b805504c613d424a84230bbe33442258ee28bbf49844e486e7000201cc11883110ed60bac29581eb0ca6177c20e850b0f9a0aac53c8c6e92ab1b9c74b80010462085c02a85f104c617141768077007e108c77a86c512360c2c4ab84d309d625547398d7a92ab098c4aa95732392092413c927f145a0ecc73f8e9292af1ab44ab4ef59d2e1b9c2118001042e098c27a84951dc63baea6f845908aa2882771cf49188a3ada74fc3890565255e02a8077007e00a4007934f2586153435382b7092a255a74bc4231f413a4e7cf8c451d9538b62258ef4817f009c05f8e2c8cd318fc33481ee91ef23dc0c54e8b8ad24ce2599cb331c713a1e11b83169cdf0e6c3b54e5f92aa4b426d2ce5f25fa39b24aace8112a9030693d80c1018a0f5a373c42324ad0ec67438e9307de36921a2c3b1068a1b9c15b495592aa36dc2a093f89c4b4b6c7124e67870e0c1c46682369ccb1c948eb4e5d956628fca188ac09c6f2e245349431174d387e9d588cc953f0c1c54f4e19860e52fa35bc7550d6d1d1e3a382609c0f07a410282911721380611b830b25a11a860fb8ccb0a9a50ac3504dfd9dde41249684df385ba0c42061c43f087a030c7034dcf89a6123a4aace811b6e2554a5b82969b9b085418582109b8f4b847a283109b83069c0c54db9846e0c2c4664d7b91a235ea222c42301c108a675b8f6d0452377a02bd3d7041a3b8402b8444876727941d992a490e317f4438474b8e961d3c3ac8c42817f02fc7864dad80ae110a6a0cd231a8133b645e8be119da2de26a0c3d11a81191e0e486469b3b0c2427a4d95801a4ab262fc09718bd35ee50d8bb116ea2f340e78cec9ae347f48068657246535ae5db8b9516f229d46728be0867b06f419e881682df134c245405998be05bc01384e900b206f2699ca6914f60d3c53546558fc22eda1a0d34b28b20d0419f8655282533de0e58ced8bfa3702638c5a30c41312e2d1908e98932f945608355174d300e39c873f0e82298a4c4c989056d30065618be906aa2ea24c1c20f0daa1b8c0fb8ccb041e083470686d5002a005c4c14bf596022a841a68b0296332c645814bef869e10b258cc42d161927c674f8fcf1d2e125c745493d95b6027451746cd83a21b32475ce0107c63eba46ccc970e35033671b8f3b019a375a33dc08f1279175e58c84268743519447d40f581ea23aa119c23307420f7c3b2869f0d96193c23d81b50da206940d693eb071605b400885d7154a15dc0098b150abe230c22f80048baf1d9434f86cb0c9e1b440b680111b1e19e427643a1874217ac11d8bef04661d9431788d90742098c11d8d2906be410c10d86170cf50e8611d8bef13e208cc0b68011070e34a41d088d90bae1a6c64843a1847627c47c782330eca42540d38123070e0e5492b83a11cba13ac22f813093e308ec4f88bef85de366a4f8c23b04661d947c7816d0c5e23643039107212a075c4fe8ae913e2376c0358e15189236721d0c3a10d952b165628a1696db10b46384a558e0223ba46cc16d0022180c3028d32914f04ac16446a787a213b22e0c06b03a244a49ed433b8676170233dcb1316022c34489891714aa2a82174d30b11b107d62d981f4846708cc2f58d9b047608cc17488a727d613cc33d42e982da004496c81a503621a9c1744b339c8a0fbc6c8423384662cca1d3c3a7113d2cce6cd839509e64fac0d84b319cf2399c1378e22965f53a450b4a3b941622f450649f5822e2edc17f8a7493df070c4fa481b83a2071c4f743a790360e9a33dc6310cf655dc704467ba4de4d0c3188a3b03624fac1748e0908be3862339c6730cf6157a46ec3df05dd07d62b78ced03e9122e46e848a965b08fc595cb0d16262a848418b0085df0bbc9454b1988061472377c5a516d917062e086ee962f1b5444d43d59b6e) (ReplayFast.packedGroup 6 0x7dc66581e70c650e4e409839285931d3c1648e6d83364852733c2fb11790e5e17d83969c63203c3d18e2d825a461270fc0011bc53866000839497f702bc2fe8bfa8eaf0724035875705fe48bc8bd4e0780fe39d2700c2ed105527264e48e0085d308ac1744e01884a13d47d049c9939210941768519197620ac668cbcf19433eec1f58ca0939327249308425046205b40ec8cd11c02145ca9984cf1e1138068808ccf016a488c668816d019213d47164d4d80020382255c4ab25310ad615982b5003a3532415c16d10553716258929883f32cd40fc8ae891bb23742364db98b0216741ba4dad893a0fe26cad4790fa533b60b6844a99cb3d4c6228ec08ec70db43b14b5d80fa0e52079c16d13f900f675d8f4d007a3404aa1803f2716000477489af0f8a546c7d0878700aa01dc06480dd01b6545c0798e4303d24ed434342d98a560b644834aad806a07c2487d2d11b5a08523f9c41700ad031e02780c68fe3099c6e247ad80d624c2373c05b0f59093616e8f16830b0384012846108421fcc11b402581c200940c282ed24ba0a0c223858118b900960128189030a4974012807f1516038423088cb17f208dc13f824d1b6e51343738c8f2a3d1196341831086731fc453a81cb176d0cbe22a8aac830b119401280e108c2108411b8db72b2a0384230816d1d1608dc6db84210a320cbc19c81851c110ce619c8310865f08dc9d58bf911960cbc801831119da25aa197c237275605b40ec907d1c320cbc733446588ca0c1c5ae8ce5121e08da672d00908ca2d7464fc0e1088e0c1c11b81f71d2d2d7623281d901be02d49d5907d16b92d9e7c28f5096bb1044733446581c2111c1768b5d09ea490c62e8b5d004a05b4141807f1b2a4b7c28d937b06ca19fc3b5846496bb038423082371b6e009418881852a3d2a0e1b58282921f0c44147907a88cb08dc13f8465121e14ac16e8a8294b71ca454248d98036335c5b3817d187523362fe8dd4804b009407048478af2121240dc3e91ead0ce60b681d9216654cc83e8338804b009411b87f788c21fce6db8dda804b108401247f1839a074c53543399c3e08da16bc2d7067206f2329cf9d16b90096012830703b2496c11b81f70ca6037c1479009022e05b459b8b47281a295a329c025060e076411b93ab20fa037c141805b08ca0e6c54141bf8d3a335a012c1bf0b0208dc14193ab2752111c1668653040608140128b67187626d492594bc804b1b1c92587f1136a107c01247f1883e2362329c447059a380431cc41f1bb50b366728116837f0d2411b81f7088e0bb431c82a105aa194c6dc80b91dda4dec0df83730b3a296c40d82cd0fee1fcc432880b0a620e445ac4653846e400c13f88cd1b020ddcab78c9f0ebe1b9c3294639a77e4eac11b8639108e36e405c937b0fe20dcc4b5825528a6381a6dcc847061618e411b93bf088e0bb462e90091c620a3c3f8875f15060054a388c8f2485211e31c844702da045c67293510b422ee45f0884714ed093613f8237049a09241bb93ed1c0d347e5608b91821e29d231cc8cd083e18e2466c27f277e4eac11b816d03aa4dec1b8867f0d7e02d423294d51f3e152c4668db905ba39bc29546398afa09fc11b81e70c720c2c68f8205049a09241488b9106ed347e9688dda8c7309fc11b816d0c7211847524639846e0c4416e827f1a3e0c442be81e702da0d9c12883350ed618e268fc71106ed0cee329833b0a55297e68f8e6c94b7296c9e28a5e9f4700ac0198d9e8d57134c6ed465189ba164432886aa9f3f1afc8de471b8e661cec38d4f9b865a27b27c8c6cf265e1a127c6c90907b50f768b6926707b9119605a846491b3006c2be88d89f171b8c61d4f79810e55b265bccb70909318663090549eb3079c02f80269e672c8c7994f458a823f62584cb0920a93cd64da8f33968a3ee459d433981220ce46a688169e4f2ee47dc8be095e703e45794f179d4a14aa68fce7707de367a43cc56b10f126d668f89b495e72bcca4c85068ddf4df49e386ee930b36d44c2826716a53c36242827e9e034eac4b547b9967a2d0459b87b9166909c66da8b5304e2009210fc21f1d7e158c75e4eff977222f45f04ef5870e4eac83e8e0c9a8716846a14c5d9dfe2cea545c51706f9294630c94189083210462e4a2990822a2c0e48a2892932524a208a5093df07044f74a8b9082317454545f38be64c4a46fc8df1d6215a47a74ee39f223af2241c01d0906298276dc20123913aa65d888bd1795347e7f68d1e9d3f107441645079d3e141a74bc11714ae2d14a188b369d272cec6498b44826f1cfc8b682eb026e47726d3cb4b168a2aa43fc8b388ddb369c37689f08fbf1b643ef4c218a4214942938c20844f3db475b82271e553a2e21084849cff108472bc5eb0909362e36a821481a3072406846278c4e362a714cc5d176d37f660184e4823f53d408b40f1823e4a64078415f82be3eca6e3cb0116260d3c58147d78ad21f5a6bdc7512aa935961b192108bc317847d4428f835e0a3a51ec55114790a4e2df829293ff07ac4ff4cc983d23322494c01102da24a2639c05518e505e63918178825f1d640974c6f80e631ba65ad2951f55004e009863097f711645fd4ca199423ac22dcc5b924652e162fd8b8498bf06b40da8c5e848b021495790cb048907b601a81ec99433cdc1388e38969f)) (q (ReplayFast.packedGroup 6 0x25ca387c56d20b90e5e0e583968e1b0e2472846e78e821b9a241c00f09050cf639e833c82d305a46ae4703908228a2352c1c713dd1a862f2884680bb05b402e46999a6a1d12097c1d1025d19a622d86988caf2a7c11e416587120592204c015081119362b986688bdf4b44350433d8cae0cf213dc16d0506017413d44b582ba4eaa249cfbd227a420a244c2831369103683993fc84b70d7c2db411f808612d488740e78842376a02ec0e700ba124c08f85ef27021224073805d04b6236400084231391096e95b87050e1e0004038825b08c2108468c951a84b700042de81e90e1e3b7c12d840d28a2523c1888d0f29ad17be07384230af23e82244c0e713860382222c185061d047e08f8444885f38ac4e8411f8846000403880730bde039c02e85bd03d2523c2178d0f29ae29e483c9049084a121464b86cf288a047c77792db299233b2217d48f0bde039c02e85bd085e109464b442f9f8a00048e380530d9e047c67680bb091210bc9688560891307a48088cad0522352c6b984891bf910362068f6a84b716f485983632202096a324c4210fed18de26c80c081cf039c2118425017210740708441154e3c22206cced1f8a47221d0c3f91e9104e657e8aa1148e2c3c58685fd0382475a073c0e70742108c2de9465199e4e042bc813900ba108c8928cbb136a3cec6508b1f17550e8602e813901ce09e4212848507421034131823d046a01cc03891250c6e111ca478ced0c924b44777905514f24b6c1d982cb139e29f45d546498ac21cfc4e793f68c6f039c2128485027209e41d0823d081a07a42118f3b0766093c343863709da14742438e9e8c6f16f409c80e704f2109424283a103d208f42068235224a108c79d83b3049e1a1ca47807100e62bac252810314f24b4478443a18846353215bcfc116250986800855f04120ada073c0e70be21c64386805d088a000413080dd074208c476243a180023ea418589c884c316f48e78b4d28ca0e2c77489031f51039e2f880e682bf300c6bb84f281cf528428b92b70b7a097400e8719169a04e402e80e7084a057c38182b720fe52642308e7319a22cfa0afc70d0b7a07a439f86a514c504e680c815f027211120afc5bd12ea155413c815f28ca4dea0afc519027309842de84ed0272057a130c5bd001a00fc91186bf04c104e60ea8015016e04e43a3415f89da07540af84d7074237143b843a18b7a09e45b183a083bf18445d7415fa70613b4996842303aa16f4a42948f01c613a4a328db7192d01767d580010e2615dc02e823103be192c31b864b218e484a02ec5770e264e047d5800100e220e464b841b251e108494b84c925461254a47815f1ff2017427241df9f5620e40ef841b251e108494b84c9254612542c6815fa99233b40af41df90723eac0008231081a07dc66585770e2616f40f48649199208142c7859515d61934989921311de14640fb8ccb07660d0c90081de8c9b15dc3248cc90b1e20e40fb8ccb0e264e041319313242612544778d068c9320e47d58001046210340fb8ccb0aee1c4c9c0807303d2193432489c50492092c14888d70ed61b0453080c1203240861d98120a033108c8dd49c58c92193c2a68fab000201c4039821529ae108c4e24fab9f5615dc38993809f57406411e8839081a038421084611f56407617783d51bb5406673f80e0992f12147d4489b83b20e1c0008dbf20fa4eac44d4a819a460b2a06cc0d908aa2a02531c5ed192e298a80bcdb71f5140566db823489c71394271859107b12fe65fc89fe9b53035c86981dc9b4336a41f58da08f5b1eb451d501383a2469c06a44fb892a13ea62ac28318aa09fa03ac075047540468e485952459403613a8c44a017085c0004ffd882a40ba7fbc6070ef926ae76e8ee307c226aa7f6c8c92a5112ce259831092d318d43038968918b14244624d7d8456229a4f3cf4907f23ada4c8c6d713cd2516a728990920b15dc02f859507b613641ec92d303ce1b04482855f0c96193c6be86131289130626080a69fd74f546224e8f892e31121e1c4bf00fd03c67f584bf0786150499684ed007e3a3c0784feb8a124d921b8cbbd06e22ada7f3cbe102da28821a9c037273d012e01d804a86970d4c5de8b4b06962eb21a9c6f126160d4c1ac8b9c9ae305846b8833e887f0304916443d887a0a4c21f4fe5884a18c2619cd0322052e1e5c38c3118660cac5184025804a0c5a4e8c185047918de25c8684804f079c07c80270c6e205a013c1e701f20b7c4e8802692e725cc86d454fa94a2a82227c5fb089e153a09ec13d0cf5151e3b383090a8d33d631e8cf49fc7197ca3b4fe183ee4faa7ecd0570f8a1e1c3de8823006a16c404384012332029427b93989ae73bbc916890e844b08946b94e5b828a28fa136c043097e09b238ac7151cb53f5e01f90209fab44542c44fcf8d3e1b927e2c231000114ee97d8c0d0f7e14ec9744fc195420d6c5814afba0f24c7457d48a7966e2d2c5a28a09114e295a7dec6d906aa468a7ddd3eb27ae40aa7d9ca6f022e0bfc5d84faf8e363a1206ac0d5048228a24a6c73112993eae0008d9a98fb01bc52b429fa05e0a7c3098c7d1ddd3ea611a80009f3f0f5498e4aad806a4b245564f9d842e00047c74f858d8a487a78bc769220d2e8e4da8ba29dd30b5c5a64e97807e5022249c6cf09253a2e0ab914e8c67) (ReplayFast.packedGroup 6 0x203449744b1806e20f21f1cd13192e15ac38785cf006e20f441483e3082a357a1f1c70f0b9e344c64b856b1052148c29285210f42105464a84b11ac630ac614851309a63f5c1f147a19a26325c38785cf082a00dc2b583bd10421f1c99f88291971173e20f85ce823b0be40c9819d0e421eac08e924907d21e9223fc5270a42308423f8c1c8b9f28ac6898c970ad61cac2938193033e1c842d893291062208c3c487c710ea107c658827513664bec89c85ce823f05c408f470f8f42325c387841f135e28ae20a8d30935f149c658880da6524b1c418470f8e56149c0c9819f0e4200dc40684151ac64ca4aa6870f106244e43e389af1981203613a8cc08f57149c29294148f431e8464b84151a2615ac3d543e398b20f8c6a447ab8a4e33cc6508ca68f43344c64b86f7092a149c291819903260674390852109ea1e845488c230a262b64087817b0f561ea43d1880d029201ac0378a2b165249748078c068f43344c64b85230a4211843d0851317b11e8637b8199032606742908a7514422b0438f806b021e1e82650c2751141325e4178d0c99230f846c44c8f924624044a38571093a20a61238829266d20be21189528e1f4ca4417870e8f1f01ac4e1878f029132360428e0498c314642898c6109d931ce90781b098cf01ac0e4886110c61e8c80d91c298a312141414c1f85da435205cc201017124b620b809691ef07540ae88f6852f4cb436740b981724714496829694c71714239405b80b6298a601c4f51ce92eee0e689749757172c8eb4b63865a0b625a6c56f231a07c233dccbf046905365d88a1b179a29bc0a68b8e888b19ec90641a983521112592c1a9286d2c7e0d48ff6827b06a409e40278352009a012c1a9004905fe0d4817e8cf706a433d429f83520a7a0c2c1a903090b660d482d8962f06a47c642d783520b5a126c1a904992bce0d48af295d706a47cd433b83520cea10cc1a9043127b60d489ec91ef06a447b416f835205ba02cc1a900b103d60d480f494ab06a452a448b8352122a555c1a9162d17760d485dc902f06a440b40f9835203e20c1c1a903052a8e0d48c90938f06a44e34a9f83522aaa53ec1a9177500160d480048e2306a43884a7983523462531c1a91b2d29860d48cfe94b706a46474a498352383202dc1a900b528a60d48c72929706a44a544cf8352133a484c1a9121123a60d488e891df06a447749078352241a19bc1a9066d06460d4819091af06a446b48d38352234a503c1a91b0d224e0d48892906f06a441b477d83521df207dc1a901f51ba60d486e88a5b06a4296452b835214aa0dec1a9037928160ec876a93df071c93c909b2069274625e91b6939300046ed49c5836a53aa4e1c1c923b103f607e8ef69373100c817498d8396307a4bad35d0b42115452d497385fe533a496c16d0c262366752823485a3203c40587f50ffe5434168447390ba1ffc46c424b81723edc8a1820108e6092c8e286871965240e2758c6091f70c1c69245e98bd23a12282c1a90a0923668318470853b06a43c0829d11f521c610b80011b7d14f637b853c908709dc4214847962a49da21ed22d1e1e10f2401ceef026a3d62134c26926191cde1c787368e8329ec1ad8a3e8e6f26d41a4827a8bc32acc5c5835b173516a62f48fae8a0718f424d80ed263d10e603e9256871b13ac21c4389870a21c21c3c3e91eb90c562b785691efd0aee0578240843b3b6480441b98f8621f467a41a9999632940d4821d1a0906a60d486ad0e6d06a66808ccb1a0a160c6528569062a32341c48ce3057634449838ce10072216c3df87730b521ef43e480eb071a07dc0dc81a9070e4a5c3628c51046e037c6338049272e24b45928a070ef2487215dcca5062a323401c838d199634142c1850319fa0aec670863f084a342c2f087408a07332c6528d05043a0c54646803910b61f0c43e87bd107e34042b9838d071718f4076849b19ea11e435684cb096e13c218acca50bc2140c1c48ce31a020e3466581f707160e1c18a8237078703c41e14503999634142c18c67006a4c14670838d09923444281863f097e4e14685874195461064678473787124aa467143899a0a0e241c5873719c24acc3a04737871a1cdc264874185da200a39bcccb057e0bb41c687370e82211c72c88d925c63442423cc8d19960884176884691b30e3494b8d00908f07dc1c5823b14923142401c8471a210e36665838d03ee3ea446c438d871a0bb41c385e11d250e36131838d090a185c6658d050b06339c2b3838b070e329410e89af0f7e1dcc95085a8871b342c6738c6704c634142b38ccb07120e341c38ca504fe0a0c10e89af25b61f046788877100523666828ce707de3142458c6910d6d211e94a92e290072ab494890329003134c977479798062982379ca3f154201a44fb45ad89723e120fdc3af01da1e5a0b9c3830d2221ba079c0f31409020e24e803b075218fc075884721821f8c02586f50de6206440e81c102e6039443e9377271a4a3409584710d22200c40288010fea068445882d1010616b40fd4891834a2d5243ccd471d0514f6423853d10f10ec61d88dd307620fc46d048478ad619b444890c0908333bc2e5874d217109966508264907317f414647f78ea626323b8c495257e39ca3a3c0011b3d1d169b9854125891cf632789b88813007c20447198036))) (q (q (ReplayFast.packedGroup 6 0x472c5ad80af02c2176438189f5031a0ab49b48347069208fc7878287127e1f9c84f8793101608f48bb806101ae11445d746a380260bb43c4464b82da53b40578061278618c4223870301ae1e2c84f8287047e40222a2c0130a362f72009c5cf05da05b400887650d46004c2a685530a8a280c5cc88e90c9e192c4148f110eca0bb41c4401382da0044176801308461a8a433cb6d1bfd1a8e176926f0b9e1a8c70587650c5e4d0c3188b2718c11a8e1768765220e54bc1c485cf85da3c540b68011000222b43b286a324de54bc51e8c4d220e18bc1778603292a193c58a857b0466173c00a801729760ae42ce8a5c8d470bb445687651e2a0bbc34f8aa510ce15dc211869f10ce05b400892310026368c32786a2915b0bb478a846c905320a461748a39fd23fbc24d8e90914304b4a1c47098dfe1c24295488180d24f6243dcaa115d227f45878b1310f62c2a3ebc05d22f115962d883ad0aca160c0f0853f0f7a1f5a330c5b1075a07c45a686610f791fc66d88a4f1b2201743f8486f80023792435c85d10c61ffc80d8329032e035a422cffd08cd21062309016844b3cac6ef8e711e9208947b4483d87d60f8479d8d351e7120bea5881dc8143032464680a0905b135c2764829a7ce318240bc54f148d20363658be30d3e2b22400ce150c5d1ede772825e8f5705b403a47a5988a4be47e940bf82da004422f80be8f43505c00c478f9e960fe475c42739f6a3b2c72582731fb23ec23c4cf1521911dfe01f920702fe0462395c4e9086a2712393c37b06322112390c45f0da514e60438aad258214e4979430188b61d5403483011cda48da387c1eb153e036c06e8d6d102d1c2e38b90b30e260bb42c0827b10551be68018e868dab1c5c13d461fa8923a322e7c6d50421159e05790128a4f05b40088b148a4b0a1446d8cf8871308d411e80531b15000e001838882e7000c0b94523800621ba041c003010514860018a508a3f000c875450180061be227fc00324c5138e0019280898f000c8a941a180060682246c0030efd121e00187b688ff000c45a43fb800621aa1f1c70b0e0214aa1ddc75716b10a5611e823714c237ca123c051240d06de14a8aaa833f116c638419da0f239ca0ccd00905da253c45e894281c7038c0c9c0bb19d90566a428cec823f1cbc3b09240823b138c1eb40f7841e08ca01ac4a91001001e7268e5e800706744a983e318d200d429385230a4206dc0038c2315c2000c1dd849508c228cc04e815908464dc428e86f101ee05dc64a88a1193903de2938d2b1142349a001c15907c6001c2918521036e2b8463489530a4e308c2308a33013a064c0cf872b0e42117c61c9139188a067464485230a4206dc0038ae118d205dc61580350cba1c9c39080f70a2e000c61e91191101000e2918521036e001c57085271846254c63483e3006e000c3958193033e1c84230845f146630e404e91390c3e311408e8cb881ef0f8c63480350ace20a425c8d62800f254c1f18c69006a197400187270a4e06640c9819f0e42148420a84230a161444003882d01ee047c60e8c3107f63014230845f02ee28bc61686fb115a228c45587930ffe220c194823f1d022dd493883ef01ad047e4a98423082a0674634811f01ee14845c840f7800e14442858953084610540db8c6907c600dc29385250a422b7c56c8adb15ca121c22f8ae30b9613fc07b84991abd001e288850b12a6108c20a81b70a4e14942908469048e2b7c56c8adb15ca121c22f8ae3000e131a123c0350a22142c4a98423082a06dc63483e3006e1974001872b0e4e064c0cf87210a42091c23f8c3108c2117c517893d185a44e462283fb02ee1bec45588831972047441485670c3d0fee0ce8c6907c600dc64a811d1939091e4a98423082a0674634811f0a4e14840878a9107c631a40bb83bb0a22254c211841500061cac393852108c2117c123809d146e210451a42478b9e14040ce895307c60ee463480350a3e0fec3de8823048e359c2468d490866134c47784f28b9f31a41f18037006a197400187270a4e064c0cf87211972331caa688a1198a1bec1f79044836f254c21189d312a6117c0b883e30772148c2928521082a144c28d8519186e30e461e8c2b09fe126426380071b1206dc1f084d31aa9001e63483e3006e172c07b8d671abe123400344c798d20f8c01b8d85098e358a27fc19d18d20f8c01b8c95193a131e2e580f6890f06741f183b9006a32740db84871b0a20046488d54833b0674263851300fd131e2638034833b148c2908a970a4e308c08289530006064c0ce819f08c21e3c51944b19b6e4c72246c3e107c731a4674841f084a10641f1891c823f325464e811f19110fee6b1811f1b090f8e2e7890081ef091c81f92c0806b03dc20f8034823b4de41fd403581ee00d44178d13082a32146368c750b620fec411881910ea413c631803518fe319401a882f190a344c89b940f18d503de491803587c6344c417891d096223d446384a5125e00d44a3811d12b603dc08f8901091a134c47283e11275047e293880c806b106401a8900823b12c447a88c7094a15ac29185250772413c24e8c8f1032207427f916b0ede039443e8c271272134c9bb928d11ca047454940358a4e4ca441887c70f1212c447a803504ea4cfc960811f12b512c625889470b9e106448045cf8a4e) (ReplayFast.packedGroup 6 0x3adc2b483ab1ce200e47e28ee70b06078480592971ee2013424a8fc908323dbc4eb86611ec101361c9900b075639c475b92971ee227043e088770f7a1f243b78f6d0ad200e47e28ee70b060e2c9b984a70e8a15e47ab8f6f009a07fc9a082bd13ae0e8c35684f109960f3c2d081f520ba54aa1c5d00b075639c475b92971ee227043e1887d0f7a20fc7b6856907163da21c9c393252e3dc475b8573075639c47958f6d07fa1acc3e1887d19ea3da49b984a70af23dbc20c8e3f13ae3f647b043ab807e0eac7b883c31e920eb424b84ab1ed10eb675b800107863d2410b83f8875713044e883939e92089e75b85750772089c1c983ab1f52014c78492070b2a36dc9f380c91c7e4984a018b251e0601744eb8fea87570ee492b4393844e0e4c73843a390b61f0c43e928d19ea479c7b443a19c7e05dc4368f3a872753bc1c98eb71e923dac1d084991ed24b1478443939e1216547d4432f865e0f2a1bcc423084a3e821a7cbc112f22f82191c07f1af239a2172d44900fe39a20aec15d01b6155447b42c18d02558473d425985820fea125c12f0a69083e4f18fca839f2f2c4688a6f179a2c1c50d875912ad056e4dc8466817345fc5dc837f19522f541008a77039604b405c8ac3039e288c1258b472392056c8a18bc3047e09240588ba9106a055410781a10e3a0e4a125ca7719522f548bf8bb90496370c08b424b81722b0c0e78a23013a29dc6548bd50d3e453430983231785073e05c8ac319522f548bf8bb90402326c8a1824b1db61cfc5a38bc31c160b941ab844d26ce0f1c79c40b9817245fc0e78b47144629dc5dc81cb0a362fa43a88d7b1026219492f8be0839f056c8bf8bb914ee072c6548bd52442092c8a18be9144609245d4834f1c6222920adca231db62f0c058917f1772073c8a18249175232a45ea823f04020de428d8be9069e09640ad851317b50de65118edb178602c48bf8bb9039e450c1248ba919522f5411f8201158620d40aa825997720dfc53b8acd025a045c0d083df100a5422125c5d50495022659a8b451412320c5a3408181621232017d55d1b75007e23b80550082007400f802f06f202042108088810300bc000847706f238f471380b50102085c72385b104b2435c71f8ced1afe10a471183ff007220c43e38bfe84b3000401783a31c8e247c048858104c611dc1bc8e3d0b6239147138569046238bc2c18055016a55cc2308a9f07ae096426f8319065a39045b28e32805f107c017431584ea3ad2017c01f003a11dc02a8041005e106c044c05d1d5d00be23b80010102032410b802f062a0d6c75e8eb719da10a42038eb52736417a017c477016a000486b823100aa55cc040826326a240244eb87430b0233b4214840f203e35fca2883191e1600cc01782750ac63a8475a8eab0b060eb42d8808909863b02017c001042e3afc7b38f2101d6216c3de80e5104600bc15443a381020c54000821708ee27747228e2706f2107c71e80b521ae38fc6bf905f081a388a1bcc413080e33b471f435b87564bea18ac4770192000410b8ebf1c8e0c546b4411d886a0472099c2d502650d163638e6e85c7283c5054271a45a3892109c33106f103c6078807e841f05540d08805065108361c1837f07022fb20d1c1d11b51058e05780d72292474a08dc35b0859039ea3782e2817b145c27a407588aa50b202dc87100b6085c34980012a3d016e02d8075042e1d9c7ce83990236039c52d861300021a4c77a80bc8237058c28d898281cf06bc0d6873b088a40c202dc21700ea3e741cc80010d26292477a805b023602f610b80010ece02f202dc0751f3a0e6410b876700b600045248ef50d2602f64a2822908ce039c883407593aa085c4388693000201d4362951e80eb275410b88710d2601d41768767074607640d391050002249c0d1820d0c5e02f42338447042e1a4c08d858114122cdc52b8b350c8e2d1a106c21710e21a4c9ab88e11dc21c6c521811b1696282459b8b4514ae369c51686f51101068e10b88710d2601d43b383a303b200040d188e11dc2046c51684230451068e3b389d5042e21c434982ed074607640d38001017a068c453842104e1068e3f99362817b110c2c540758ece0e8c0d1821710e201d4107820d0a96005400b825d068901d610b88710ece0e8c0ec81a3220a006c00080bd0a8a01d41098017068a51c412a87350a0e157c1df858b111a107c211857c80eb151410b88710ece0e8c0ec80010b1e01d42c5d529145a08a203ac767084628f403a4545842e21c42c5841500ad016e02b836300b63a040b1c20f1492058c564405b8b863d6c19a805a89f7083c4384075874607642334013905213ec2a2807500260bb478a828306ca43246fc902b027610d40c144fb85da173c2e98075002613cca8f85eb05da173c93786a31c16472c0b6850920a2004c27982ed0b9e174c03a8263042e185c28d920700ee52ec02085ab0aa64b8466d84fb0f4920a62f580748ba73bbc3d54545a35e01d628d82ed1e2a004c2a280750ba51e2624e8f4e8c973e0c3598f7e8ba70dd41a58f4325c63cfa03ac5cf0ba605b417680748ba707dc00982ed1e2a1a8c2e985cf24de472c5ad864b0479174e3c486a30b9e18ac314816d00220bb411a82090bb2178c2e947898d46173c1768631246208d410481f700263c540b694ed2556)) (q (ReplayFast.packedGroup 6 0x5b411443db813a070c77943d3914625da12dc25b050509860f38260804f009c4c442c988ae0b221e7c61b0a41051e0e5814687970f4c55543c985da23721d5c01b0b710e862a08d40843307a410c439baa2638d21bac6cd24f2065c3dd885e86bb01d444a405780ae4722117c09d0b9907fe465800f17f107c63a7925e82730d748ba40c3913208ba050c0752775010e0618870807b0dd428d8372805318cc372400f80520a0ca07800f04c6010c01e403f88ce07fa014c3ab001f00fc11e803f1f1e04e402188df0142098c01f8029001e366c59992571bb60f1c0f887bd10460e6c6fd8d810c9e0acc68a83d5085210c408b86b30c964ca47b2439b807e010c6ed8d9b074239341cd43a1807e010c6cd81b10273028401f8043001e550c6cd8ddb02720f241e583a115060bba1e5c00d001603041ed854b0d060bba1e4ce4d07bd04e692b844705060d246fd8d810c9e0acc49a8b188143010c01f83c70bd600a4021803f04c63e3c5999257082e02842338429027205c429c8f471bba0fbc7b24139807e010c92b8ddb0bd600a4131823d1f1e2ccc20b80a10016119c21a85f1164e111c2e28139206222bc59640a191be0174050878719be0f1e7588db107de3af21e1c1b51b910efe7778dca875b37ec2a98ea28757010c72b43a383762f144b743a189d601fa1cdc47d11b90cc6275858681eb1d9c4cc957f116e0cc407a4393869212221c5ca1717722ed45de8669176d0afe1e490c082fb1d7c0be852a854f15042a6869b1f21064603f81d503210a764da837d00690a3e2b08cec84db13cc79742298c12181ca27422587f621720dbc45718ce497a0d9cd8314ad05ce4208f9280eb076407180df04f606cc114826d0e9a01d406f82ed06be0e6c08b85a1174e0e0436c82250b8a335413f8bc10bf605cc2918b950d120c1c0db422584da037c1af8075045206cc5d382251582045c2d0874d05da563445488ab112e220c35c872916ed06ce92e8001045206cc03a8b0d0b4a01bc6f2426d81be01d46b08be4845301d4113c16d17c108961b5827a836729d403ac0df1ac205b417680750e9606cc08b8a7714f611542d08cd504f629b41af82250bf629a418386d902e6299a112c001148e08a483d8e7f20fa226c05a84108367073406f8d6102da01d43a582ed19aa09ec1af839b06d6045c22581b327b616847d68a850b8a1a24348827f036e0c1c5598b8908e62e6a0dbc23f04f60dac1af8d6103b20004595907b277e4eac83e8dbf016a51340db40e3888e038a03ac0df13d60d7c796830924ba35840b6807514ee29ec51f8a6908aa124a03ac1cd036601d443087a3044a089c13684730b8a1fe2136cb131f862e6a113cab31f862a82112cb011f862e220d9cac317522fa43fc8a630dbd037e06f81b324ba0c2402d8ae8836706cc000830700c2037c0b68b47168a115403d41b381be0bb41128c9f036508960b682170dde31f46f2411182222cfa0d9c16d15ea291457c8bbb15ed037e06f80010366017413181d902da16049df93ab20fa0e6c2228781140e3e549a885a714b6547a06fc1d901be038c01640df83b2098c0d98225060e08dc14780de844b0c3418382170366017413181d91f8a036c2c0829d15d6089492184f309ea135c26584950a32107c78d851707f21c9a112c05d248621b42c041b3a01206cc07081b308423b743f883ef1dc506ce13181d902da00047e2821700e20c1c18693b304560e6c11280db08c240247718af30e2a108420b857f0366237c76e8c7707520324a8b84f5092a0fe41de8ea11d4e3aac75a8b4f1031089601681d901c507fe516802c83eb19ec03e4035883e109401a41e58ade14ea0dccd951501039670d88c2809b1604a244035aa5a18c42c08283168d00c60dc89c0805b3dac016849500623db40728e7103ca134c2478f1d1d6e00d47b8849d0c7e3d24488842508323b9c7b789d70aca3d8201ac04d006200d400789d129dd07960268592805b00b473880e583ea010c2558030805b01346ef8f6d1036079478e803109a63db40268ddf005a05147958eb701ca15a443e94ef094e13c435686c5251a3dc20f2c03109a6013424784a729dd00b60268ddf005a00c40728799022603ac78e8f6d29de0fa42538dcf1ead03963e1804d0716377a018c04d01ca00c47b884bd092a08a44f3403181ca01340188eb703ea12fc0ff8e708063039425b87c5103e039424a804d1bbe3d240188571077903967b480e51ee23adc2b981e51ce208943de87c3107e21f4281422583ca39c475b80e51ee201340ffc229138107967b6804d1bbe52e40728f7104da3c7402682291d6e1094a078f6f1e76292c37b92cb0c9903960f280e51ce2089c2648f4881cb01346ef8eb703ca29347958f69020a03b40a282250af63db411e8e3f07fa380c3de817701ca3cec1f4873d1eae3c741538419057e3b4c77341e583fe3da40268ddf098239c424c80ed1e9215ec43685ad1eda38fc1d08bcf1e3a3adc114906d03ca380c3de87c50f0e439420c8f6083ff013411481ff1ce213240fa41ff9ed203b40268ddf005a07fc795814502261e643e1838b9eda330c75b41ff9ed23db475b8569074232620fad4ef009b402c02689e7009a3d241c983ab1ce2125424e8f710d8a13c41d58e71009a3d2424c8f6909a63c22026c3931eda) (q (ReplayFast.packedGroup 6 0x252c038846109ea0f6492184f50c3d0016230800100e2036c06e83d9035a0012117c44710cd06b62c88461269e06b42a88001096a0154039816b045d09ae0068fa8845f147425784b909c9083e00792988417003411e42078bce3eba101cab7147e0bc455941a183421f9c41c41eb86d61faa0e7c00d0505060e1fc8e2682fb17f43a9862482bf11b413641519aea0f8a08fc151157629bc50d806b02a229bc50d811f17962f3403f815f179214d4430884f10ba427c0be8183287e45041e28383025a116c27f80af01622dd45df88452459060e8bf8d1b16ea07dc2fe858882fb0544537826b1436047c5e58bcd00fe057c5e4853510c6406c42e87ff025a116c3ac854f039e01a417a90fb22424e44069943f16ea51245df81772afe2c4474082a1174208fc192415f89da39d208fcbcb02a22aec0af8a1b02a201fc5378079160e00045e68069023e375c0bb8c5a82bf286c537815104d6057c1af8b3f179a054450d834914de09ac0af836306be05f43ac822e82fb2b748488aa882bf2aec5e68a6f0692057c5e68a6f0eb22f441b6822f167d057e22d87590d5a49e442e885f10d21ffc3d4888f02be2e840aa86d9135a420c4f7926b209643144be8b8f021a041c9468501111602b43bc415fa4f221743ff830920aa0a849358ba082a33cb40eb815102be075c92d8b0682bf2f34537851b0aae085c3b38f2d179606dc29982ed05ea0f1474e8b5d171e40ac27641518c1a0e9402d8a00823f01a43a340cd83ae1d9c3068f2d074a447c2a28b0e817f07440a840778d220be435b405186ea522a021c1d108ae4f6c2558d08801b109403b8513001a0334021842300ee0c4405f811f00a20f5c784411f9a42412428c9458817f010c05f8076819b108c0f5817c808705f42119529076a3d02006c04302fa117c00640438bd605f2006c17d0c0e54a402191e1001a3b6c188400d82fa181ca948077001a02fe28c84f4801b05f40b6800d00a23f2c7d0405f8b7a3c3ca3286d2801b05f402186070c6a54a48f080770a36017c0069223062208dc91882ed05aa047c44282e880bf05f402182370c0e18d4a9491e12462014403b851b02da02fc00e922306220b5448c811f069608ac0668a0880a305f40218051046e082c101820700be181c22f890e80bf00540be85eb0086014411b82032446082c0c6820700be057c223862b0c5210842f789850f71057e0be816d053901460be8043046201540b680110bb2178c1bc815f05ee014418684f5090213ca028c04302fa0154118816d0022005403b85d90bc6013c09185eb04ba083c1bc815f0536014428d82ed055e060c1d542af807a35f2107c17d008608c42f585d900ee178c107805502da004428d830b060e343c9ef82f7055a501401e834b09e60482107c17d084205b420d820f053b2514016407782fa17ac0be85e7084601dc14e837d136a336214ec17d00ee07ae3b4896880ef05f402192ab00ee0a7415790710cae07aa157caa902fa05b417689b506fa03341718a0c853b05f495582af00ef15e40be816d0086010414e830d06f213cc03b9373270d0abe0be85d90836010c918823703d616546db818d0c0e110449f91e1121e363411541eb82fa00b420d816d2b0a25120bec17d08460e8a0bec42300ba010c0be86a1090a106c5a880e100e6408c1188071291e01d401680e319da069c78f87d30e6607ac259417d80ba01d4176817d0a9220aa0bec17d055701d470041eb8e7e0bac0f58687055e348a0bed26100ba0384676919b02b2010c03a822b06fa00f44b585ed0e0a07ac34382b10556348c0be83108743153410483a082671a4c48881328a8b016c18740438846010c01644398c5600b206fc055162d010e02180df1289010e22380430c0e0ed48f083168087111c06f8a2d0376010c223841b0872037e0b680df000232da133cb230dc626d206fc16d1a9a151400080df00ba111c17685c5276621c458785530842099a2a9ca4515da33dc573454580021922160c6f10581150e53a82f5172909ae352826b13f114ee3af89508a73114c85843b1a73a546a1d1ceeb0059068e05885fb03450b861708167102d0b86587816d00fa0b847f283b085c30c2457f82ed088e291c8898b0c85330db42d44167961e1d940eb81670a720d8429d82e1239e16f488b8299074a000421086931bb50b86587816715d22c3c29d816d0002099c21083a284cf3b8c59983c704ce0b821d1c3a3005914ee29c8b0f125214ec0b38541a0122ba229dc36102ce075c3b283a5147a1edc2a185531b1d14e68be8b0e845308a448342b3a036218c8f941c5a136071498b4229856608a44f645238a121dfa283cb9b0a0e2e52290c7671d9d141e559892b1711140e6b6870d14f913c618584f289a70bbc79744cb82da2ee2260d1b3246d12ae0cd9128891f5164a3f44899ab2045a241cef916e90a2e2c48a25051511f652e899488e7116c3f2819b1cc1113674587231141110e37f851c886b20b454f44179c46392424e8e3888233e043c48e7685f701fc4ef8e6b142e28241ab89f682ff05fc835414785f6051a1e5c6e707950a3e223828e817f181c05f42bb88b60aea207c90320cd09a62b78268881b1d4c62543a18aa20e82204c00d08110ffe0b68a0487fb072c4b943978eb60e5a011c02309050f7e03a891a8453) (ReplayFast.packedGroup 6 0x374048809313da025c01e815d0a5a2c8c7358f231e8600d478c88bf1e6d025e013809101b6007400289cf20622f8c000829b0002009c92e83390122024c06d801d000a273c818934900e201cc223806102da039404b816b153e049407c912f0a6e3b5443088650f46028409a8b9d16e62e2c36c80030d2e26dc20a8c5e826b0bc45f78b8881f32edc32a80f881cb05b40648967176e1d6c7f340978002009c92e83390122024c06d801d000a273c8189349088e01840728a9f096a0ddc1d98097050204ac2e28b95173626445c940e5804e024404980db003a00144e79031000249742238061024a039404b40f99a3a4552072c0012692009c00286cf003a01cc20a851918be13b2050cb9b131a2ef204bc33902da0ddc1d982810b8a25546b58991225e2e6c1788bbc8127036c00e8005139e40c45f18001269235b41a38a9f24023ea2048c005004e273c5f18001269249746f6809108c20f5404b84150125025e01e834b006a3f32048c027012200049a4800517c600746b68347153e0b7c7d44091804e09ec000800517c6273c9a480dd01b623cc3438ded003a09fc06d801d0002009c92e892d06ed009e00e800100e6036c06e844700c21184013809104c6039444a839d014234dc86a835f0e9214b404b80f9022e032409a8e69027a40f47f3413d81924f6491b8b8912ca2acc5cd81270252354c4f7810d134104d608b816d1aae4fc44ed8d5105f24f6c2fe8b890a0e217435784e2812f29d401380e501224354230816d012e09b409e8117147e29dc5368a670b424f2a04bc0dd0122039401390d501421d241ce835f003a34dc44a8461088e05b404b84f3027a4fc44ed83850bfa045c53d8a3f14d2299c8c486d90d22089204bc091003a025a072c02708c20074000813502d205cc3ae81d3030243248a1813d01c9060609a8173012200040139349003a111c79793c506920a040ae85f10e6d05ce53a8169826a0244000802726921184030816d03963fcc797826d027a05a45ca898d0f46203c0b994d907fa30fa0b9c01d00020d24140815d0be23b320b4c461004e024409a8ff304da04f479780012692007422380610eba4f149ec8349050205742f885e0826b05b45dc802708c200740008135228604f413689f516b61d642fe8169039a2ebc4f48bb282d32a3c543818f151104f61ea800100e2419c82a813b0e5a1c3a09aca6b2192111c0308bb701f71d64a1240f99bf213cc04bc37904fd024e00e800101b603746b6870d18dd0246013811700020074002821701920e6c04885a11e0e3cc404284230c9642741ad8ebc8123001472a8461003a05b45a38dbd27e20f5427984f51f3e129c4d54027803a00140008217088e05b406482ed001a01d413f9009168e107c6d589310ca6009c2d081c11c8a500475e40278ca625d40138b58809b003413f4027aa2a350c329401d883e017400082170192105400e80271e8e021c78d82ae804f017400e8027009a000410b8f7b201a3aea026c0dd01b600040398461009a2a9c514404d8002009c10b83f91a7d009e06d800100e6001424a8027009a0644739404d83d2000406d80dd01f610d40488686804f125406d800100e600140c89534803b007471c8495000a000403980db01ba105c72488930302125c72184351c81007602e8001042e00747138c451c7100760c18f1a800b01340028681097210ac04b400588460134000925d004e1b0435d86c5269203e46818ff109da00140ae888d0d32420413d85811e65001601380f909da01347f8800100e6036c06e8d030d8a4d2435d86c124ba01c40b68461000a271c00e80932656415411a8ea5042a23bc46b855b04a6384207cc4b9004d039653a8a7114ca27a45364027809a009c6818097883e025a013c02703d2000492e804d083e039421b8461273a146407c868704ae04f207cc001004e07a409a80e5086e1464230939d218e4974026841f01b6037407c813d1ada09445458342827b0ddc81040e582d204d470d817308c2152c013800124ba108c02680dd269e230c0728205027a0974a5d8393045d05ce0b98595095e0e320b9c1351f5105a609a841f02e504d628c804d083e05b4000802705da04d462882190d8649741bb83351212546a09ac00124ba108c28c8a8b0b0220aa013c00124ba108c2238027269252bc0cc4027809a107c0138d03012f11841d84093882a102404b888c804f000401381350d0e1a740b4809308162a7c09d851903590abe7a88eb106b638e20d6c0db01ba2b4c000925d0846013420f82af067e06b469a88410a161772157c27f19a506b614089b5024105a6000807318be12bc27240278a32009a072c30b04120392013c6710cf21254000925d009a01c403980db01ba06b418588f30d3e386c8638687055e0ddc6698d6d02d2536c54f80272236165c62342af8846013420f8281148626d468341ad80024974211841f02da06b41768f0d053b402441541ad80024974026841f01b60374863850306ee0ecc4208120809b06b433b866f262a013214dc75f071101360d6867706ba036c06e851b12961b5414d82670e020134735429b81ba036c000807300e2146c4a581ad0cee46dc36a84610ebe0d740b68a790e2e1604a248e6b16463a3438c88ef014e23620d6c517254e146c36a8f45000201cc8db80db01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4f242a5872a80df008c002851909ea1b1c27693ab277e2c9405386bf1bf24ea41a486c10306107c2238ddb1b361dc45b68bb080471054011801b014e098c211841f01921f6406d80e500de3d1c71c8f51010e16c499987830f0e208c3e2840109ee147425c8f53267e3ac2037c02301b6039420f80a704c6108c00280c9023201bc24a849909da1aac6f04119888e008c072841f0fb2029c1318423000a03241f78f6516663dfc043856d2a9a2f9c61285fb105e347a072c41f000a297a06dc0231cea008c20f87d90846029c1318005088e03247b18e431ef63d346f180872a9a15b45f38c251a3e0fbc0ae406f9b22379c9ad8ddc804701fc053800f0232449401188cb000a107c23083d71c11006e002841f2a86036c00d8183062e0c4403786a909e101be03780a70272108c0724139803605cc27a80a701b6006c0378183062e0c4409c820903ce107c0b686730b7e3c3209cc0db0036060c18b8005046d006e0378717003601bc06d86bd0cde19d43848d2300de146c33b807f088e060c06d82ed01f21af438486c50cde107c00285111536345a07cc169117a35e2072c3e30505036e06d818301ca11b420f80051b3503960c180a7244201bc223867701f21cfc072806f01f21cfc06d80a70306108c002816d05de4fec38b8d75277e09f4752891482670bbc39f94950b1e0f2207cc06f01b6060c07c869f0d76134a07cc0a7244201bc33b875f0a561b8422140e581ca22f40de406f8a2e01bc13d80a680df01bc0c180f9014e43241768005277e3ecc1b3851b00fe107c09986a909de54d2099c19d05cd03e603782ed139e0a5c388406f88c2145c07c83490a36063c09c818300fe526c6bc8133164201bc5374133830604e428d8423000a111c07c834902660094a4d8d7903521a7c03f818f083e1c444648d171b6e37443768b0282674f1419140f98a3604e40c184470a2e03e445e832281f3029c00293ab277e108c288871b129a145c28d818f0272060c22380250ebe03e445e8005030606a403f841f02da35e47358bf517fa2ec42d289f128b2122c19b8d2105d604cc68b418f800a10ba09cc51b0272145c0de413994ea146c00281850a2e05a403f8b0d00df00140378d9e81f30d9c7c540dd8c26326a053c0a7088e03e406e82ed117903760c784610306107c00280db2039029e23080dd030604e405381ad0ebe06e4276932d0322273c29586e31bf2347428d81bd80fe05a473441918272029c0dc84ed030606b423080dd02da146c81c819102d239a468e83d51bf24fac2078ea50e2e4d2a0c8c139014e06e406e8183035a146c81c932d0ebe14ac52a8267032106e606e8183035a11247978d1d0d3e531a0d6c9f529a5029e06e818308460014053870b0049029e09c81ad014e05ca0d6c005277e06e40c1800503521a7c21180dd030a0bb409c844705d6146c0d68c3b06e621c42ce8fd08373060c00281a9084603743af813908c205b416a851b035a30ec1268f00835b01fc06e818304ce1c1c0c8ce6b02d3347c5e540f983062edc0c18a6b0306111c0b681cd17722cec3ac80f9156e04e403f8d7927b6217c3d4816d03062ee43ac841f000a111c2308baf0bf618448788d17032e51aa09cc51701b903e628d80dc81cb1b9433b851b064503760c18423083e00140b6818f05da04e40b480dd01ca03e468e8c1308c20f542e58c5281f311840c1816d12ce03940ea82ed03060014223816d01f23b54546950f18124f6c776885d1706427c059860113d20a347f08c1081f3060c22385cb01f22a1c2fd888719dd03e60e68183000a111c77680f881cb060c5de40dd82d2063c176841f000a111c0b6819105e2072c06e8be517d22e6c23083d5178e1844216827716a503760c881cb02d20d64072822708c20372072c1690322072c6bd881310ca060c072844727b506460b4816d08c229ec4788a7514ee29b41ac844e82d3295c0c7816902720bb420f8005283611841ea8c611c1105a60c18b3a8273060c09c8b3b027205a45a24139830626d452081390322118411380dd17c9064609c8169888e060c4da842c8273060c4da837d031e0bb4211841f000a05b409c8d1d182e304c23085cb07aa23ac7d341398306132c0b48183088e04e45de4169830605b456a816915ad03762e580dc831f06440c7841f000a2ccc13a83c6833326d40b0834a8323060c19c844702da11840c8834f176d064623081830672111c0b688bd03be2ee20c7c183088e31720c1c07503b200149df93ab140e107c0c18db707aa08ec6398d9a8307001431c4181aa862fcc6ed4173883e0014aa1416b82da304c0b68c3f05fe2a620b4c5cb02d1037620f8005088e1d6c06e900f1baa20442fa88830fae2d9c3104169888e2904230816902d604e43088c0a82d718445ab41698c222b420aec5fb105d04f649288bd124104d61ea813b161206f207cc2230c222e0206ec8cd170a375206dc0050479010e03580428143011c1be4097810a22ec8744093801a08d2048c49d0a7900f69d8845513e900d622a802c804f02ec0dc401d815e3982002c001004e497400e800505da003413f829c800b05b401a8a770002009c92e8a6b01b6007400289cf206229943679349088e0ce453a842d04460d242e28ffb02ba0a0429d8f34806b009c00286cf00024d2492e807301b6) (ReplayFast.packedGroup 6 0x1c02e802707d63af47b98e8f1f01009e7a78eb11ea638e47a886b30c3a0792003c263000e07fc7398ce52a2236943c786b307d600c47584025804603140138b6b018a00a4011812700024d240398027000a05b47d4827b004a36dc8ce803d1dde13646db890502a213ac2eb407380ea009e01180050082274467680bb0af64a8c264928f018a00049a49261291e3ea40388027080e1014343879713363bbc7df4029805201cc062c4c3276e01d60028fa080e7001401680e3005200340399009055501ce0148001046200140168ced2392069c039899d003e10f2039c0c5000a00a4016800d084e03740c9816d005200348048b47000a4984016800100e201cc03a90d719da101c4ff896b1ffe0cfc19740c5805200340008217000a00b406280d901bb00a40068005084e00b400082311e1e472467640d98fb2087c0f980d9213a1044a8840d981b20fac7a840d98f8221dc30e83eb04d23bf2062cebd07d63ac2014c005005200b201ac6cf0a2e34ba014cced0176000401a800502da4d2486b80290e7e1ccc4e78d750c16183c72c843701b100a6676828f018a3ea400282cb080e00d4a5980bb21ae0004039816d0b2a00a4401928f01b317cc2eb40c599da00141658407006a0a3ca5980bb195e435c00080730dca3ea4401851c806b00d407f80051ef900d6062800502da225401a40c58002031400280ff1e110316002802319da02ec06c90d701ba03fc7d08b6b09e6460482a81d907fe04d406282cb136a0df479f883d1e6d03167fa8f0f018a084c13240d9804603fc5b5812702da036207fc0a701fe00140b6803593ea00d49d8413582da2d1c22a8462824f076407140ff9e5e12dc27a40e780263baa063c11705e62e2203ec0131899014e0b6807d0a12004400980db2a5e49bc02987652686117c1db9277189a28f4073939d0c0610dc2768e97018e3c541c4812720aa40ac2ce944908e9031e063805381fe05b403e823500a607d4009952f01b6004478b92d90ed218b40d29037071234d4a8d872d17e2363a094d57701b5031e009816d00fa49bca9780db20a21d949a1845f076e49dc62680c71a6a12e4276838918c2076c09a41278712366482a40ff82da01f406d80ff2aee1eaa07fc16d03ea4eb4a8d80ff2191047628c94d2823349bc368410196b228344c08b5e81cf1d9472c40e58db21342070c5f91639036e00986308127004caba405f815e11fc28f87e905861622009c01308461094784401380be0004009800d084a36dc119405f8026003480a4013801a181c04985951dde109422f91e10c6a54a40c680130c9e41548648b6b0871004e009805f000205b404985e70c0e117c91885eb0b2a06342848b1f0bb2178c8f08eef09b2244402a85c50cb6146420e837d127e110411582611b4d031629584d901bd024e135805f8416003402f93d7084a08ca02fc013001a18dc06091c909b60f4434982e708be46bc8cf82ad0319004e2f5816d001a2d7400680c507aa017c22f801280bf3bbc0494013801a03141ea85eb1db6017c009816d00220e8482490550202196406d855f0b761b4c0d786eb0571036e00686070c6a1d8476d805f246226ec6948577174648cc71040c5812636dc96880c508be1074369401381b646bc009800d1c31004e06d80931dde004c2c6841b1f41036e06d95770125036e000800d0bd60e52009c4df0b2a036c6db860709ba2a8c22f91e1001a004c1be40db801a179406d85db01cd036e006823504f2397a05bca231c2e2d1a009c0131e5d00c62b98030816b049c094877a814f07640718022810f00341db406f84920d940b084fd1ae23702022c8791cd500960028f0880470014016401b800a0382007ce6508b90016007873f0e72060c002801b052a10ba00dc00f0e7e1ce40c180050046021c037801b0d3e23bc269401b8036060c01280238046003c39f87390e62029c0c18423083e00149bd93bf295e09ec05a80b706ca06240228627120e0b6434f86a902bd021e211841f0afa003c00d80a70306001422380870d3e06a41778f9d027a21fc6bb40878306006c012c005088e0c5c7c782b71f49008e007841f000a008c26e84d51c11008e04380db0306108c0118005004a057a06dc423004600140c18087004a003c20f823b01b61aa41df40db8306107c002865121924f4a043c02303060014007869f03521b3c34e84a509d901be39f87390d7a0a5418b4023800a060c00d800f004612a439c8731083e382423084dd11a5008e39f87390d021af4477869f052a134a007c00527564efc0118837164a19fc0ea801b0306108c20f816d0a32144c00787330e76526430a8e150d0a01bc0c283cb0352009417586c928b206aa037cd451c11003e01185130a32006c0c1816d001e01bc3b5808728b2008c0ea80050a324eac9df8837164a006c0c180db1b6e133c1ee8d0303520a9a06dc005083e3822043c023000a4eac9df883726f6107c08e8e0880df003c01180a7084614aca828023000a144c9d593bf106e2c9400d841f0f9a0f64704400f80460014289851927564efc41b8b25014e19fc00d818302da13d4276800f0a5601bc35f87910f9a14141ec86cb03522bec6e682ea80df008c053842303120a0a007c023000a146427680a726f602d49d593bf106e19fc211872f00de003c4ff8189041e)) (q (ReplayFast.packedGroup 6 0x149c225824f021e14942fa871704062c340c28147176d080e087818f8eb2010a0c2cb7929ee2c3432387b1172a1e2c184909f21ba16240d281f708f5059638b86ff14c205943af839e82cb1bfc3af852b0e2e063c33a8185116e19bc07e825502ca09c428d87170cee084c37f875f11de298445b8f2f0cee146c68e8203088e116c5be8ed4840707cc73a418f84e21bfc3af852b0d3a1a244778a61116e1c4c127851b0cba2c8c10692b30bbe2da47978203033a063c5fe875908b614d442e826d1d363a6473e82790c322e7418d83fa84db043c1368d6e84e3146c33b807e84a304bc29b424f84e219dc127866f0cea146c3af8abb176209ec1a48357069a2cfc5d0828102cb22dc295816504a20612140cbcb12fa25ec0ac81730a4a149c2258b75179a04bc789427b8cee093c5d88159179609ec89f8bcc84f719bc33a801084e319dc5e58677049e2ec428d8abb0dc62e841a68159227e092c5e6424f803e047a065c51b03a60e3c216824f0196177c55a88530a222afa065c51b085a0e3c12785df04e2032c13642799d2a2694430884b094211ac2888ba481971d741bf812d021e1f9405f80cb02ea448a138c0c51d2a0542127c8bd05da19bc33a86770a361d741c7875f0d3a093c29581730a4a37e40ce826d03e6010a127c9a510c6406c45e82ed0a360e3c12780c502ba28fc10189c320aa04ec054833c849f1d7474a8151049e29a2136ca3f25aa29a2008c013002103961aa80e484d712541604269845e2a0a132c0130c590986117908884af004c317425380260eda125c0132a5d082e0098a3c83b3076410542378656092a041c56b010504a603582c8812309dc0484121825208da06fc12101be53120d0c385058a0b1c0d0424f821e010a120c45b2b1609020abc157189d093609c8459177105fe0bf805c817f294c0cb80be848f547c5aa8dda845f004c211821c83e70ce40c881691af2120c298875d10c610b445e81f3203605dc72d88568457002c4e8422796022c4c55089ef161908960098a3d076e13ea0d4c0130351087e1c280af090d00a62fb9064802300444234007800e00a2073c00701cd07d600381f4816f001c05b421d800e0e8a08fc007023d08660038522842b001c53f4213800e0bea107c007118900fe003803e8417001c1c5402f800e00ba044c00701110826003884482b7001c0ad4205800e21ea0ffc007128907ce003856683df001c123414d800e05320f4c007127903ce00380f283cf001c37941df800e2e1a0edc0071f95035600380d483b3001c71441d5800e25220e5c0070a1106ee0038eea80b3004402c41b9800e2b120d7c007165d06b600381ba835300444bf419d800e353a0c9c0072329064600389de831f00441b4418d802236ba0c4c011086d06160088d76830700446ba41738022348a0b6c00720a105ae0088d5a82cf001c4674161800e119a0aec00703b505660038a1a82a3001c50a413d800e289a09cc007142d04d60038a12824f001c50e4119800e2882081c00713e5040600389fa81ff001c4fe40ef800e2822071c007142103760038a3081b3001c50c40c9800e288a062c00713ed02ee0038a38814f001c51b4095800e287a008c007002101d6946878525b901ce009811880e3004c93b4005800a11da02ac05500bb0014903404d81b62c3a01ec61702ce01fc170401f807a007c3b08717073d00f60099503007a004c78b8e85201216041b194a6807b004c00f816d002200f428d8e850c0a180c339807f2892300a01ec01f02da004400986c512fd009e0348026803f004c7d7801f0a2e322a00fc0db083e004c01e82991aca3c5c74294a701b61bc43ec8415003e54d400986171e9a3dec7b18f050b6a0e9a00fc51b0026145c27a8d9d00b6007c5748817166100f60098c4d1f5e036c029841f0a2e322c27a80ef2a6a29ba014c703005100c618580131fba00c409d86a90616535c69082eb09ea12c46db84a71bb500c6018830b060e004c0b68609043a1be2018c3070616036c223801302da146c31787491b720bb43818653147624c43d68027020100a63298a3b12621eb41dd8027a7ba218c80d84c0804b433418880528047004c937401f861a014c11e401b8c8219141fd4007803600160148007001a00041188005003e109c011919d2392100c0128b1b0a3a12947d0402399da008a012c029000e0014a47926100020034a57804d003e109c04a868712c608c48ce91c908062c6c751851d020612ec7d0401f883200040148007001a52bc00f868704f60014262823100e2523c930802319da056405d87d323920b2c3058ea318aa040c2568bd6803f00a4003804d00460014127801f04e233b2003c001042e009401482630192001c212821f004e38d475689bd08323ca2013c007084a001c7d480290046098c00280271d7a389c75f803d10ea208ca938db708524ca4018403da0be00c620c8eb4804f009410f802904f60d240008217014e008c13180c9004e00c47248f8328024bec30e87c103ca303443b86ad0b5e1744273816a8063009c012821f000e000410b80290046098c06486b303de1f043df88770ee600c472389bd08323d9a018c61d253d009e012821f000e000410b802904c6032472289bd08323d92003cfa90052000410b80250046098c0028b6b1f423c246db8911233a) (q (ReplayFast.packedGroup 6 0x4241a940bf827200d45dc800d177a1d34431925f176d027604e8bae816716843a980b31112227442440b38f2a1e9c4e1819b2309027601a8bb9022e168409c8a6b17f631ec0358b7317163b6c4374035806a29ac046c13900d62edc04693910271023609c87550e9e045c0068bbc810f04e45358087011a2ef404e93dd001a045a04ec457027102360f88138810f021c0048ab71482462c5de813910c6406c0678b3b0c2e25b44b885ff173a09247408baf08a242c2043c009027202c401ac093175d002655b8a411772002401a8197010e030a01ac7590272116c8c44009977204e405f8009003a2dca004cbb90272116c5208035177a47cc00480b31739021e431901b177204e422d8d7901a602740bb8b3b0a2e02441bb80868013218c80d885d106621a41c0815501860a145dc87590272116c5358d79092a448c24685010f622ecc09f8b8b1606504406880cf0402045c54e8177239200241508baf294602344d340c397721d6409c845b14d62dcc0579215027e14dc10f8868817f145c6bc40b396760246124822f04fd021e5208bb714d604e44b8896d177a0434083806d173a14d401a8b3b045e04bc8f68b7280db14d442f888f0f5221743ff886908b61d3c1c0958d24d6055481a86d92106026437d863f0eee087c043848c806b2edc5358139177a02743a785cc801b146c28b807f008a01b4288800d00221d7c0df88c909163bc2006c75f006a003400885110a36145c03f804500da06fc464848b083e0f4c7f68214810f02b404b406d808a01b428d851702d2381a036c04500d6387c020834908ae10b40358011008a06a403682ed0d9d01b6797830b01f62ee2022c04106921d7c28d804500da02cc0438ab7085a2b02043c75f0166004428d8a4100820d240438119176e02748cb881307220bb47e78d1c810f14c477d88630272406c04e9093189d01b6036830d006b004401a406d803e06ec0208363008a146c1a48087158204645d38b0d038602740aa806d2276034a043c51b00820d2404380c9018a054407f87590b4a071c0aa85371f32217443187250a221ffc4418329012a51ec1379172810f146c020834903a2021c55a8aa1158601b4a1685a510c64d7c80d88830e4a034ca3d826f10d5021e0e880410692024404e853110c6406c069806d0a222c2a022c51b00820d243af8087008a2d140778aa910762ba405981c7085a2cec00f8363168e2ce4a1687590b4a0fcc0d1815510c22174431954501124d7c1e28b3d0faa1ffc80d88830e4a2abc19480d328f607dc06140458ebe0114059c447037634b40ff4045816601142888bd8808b02cc586804106ce2e9c1b68bb7069202fc3838044817f0464036885510b2406c40389cb10ae41d45e091db16f101160598b0d00820db408c806d06ce2e9c5db851b158229041a491b907ee011440287ff0f26202c4e580d7230e2f04054872117c10116020836701662e9c8dc83f70a362b040aa8b0d06da2edc08c8a4106921d7c83a823f017e2f044e580450f1902fe5868bb702320a7c0168b79139a117c5f040b380820db428d8a4106ce0d2437880b31f7206e45ce853102aa217c022c7a902f6145c02240b386920dc456580c4810f02cc05f808700821d7c383871114b61a7411a80cb1dde082446a8f088197296c45b8388817f021c2ac851b0082145c0dd940f005a058420f8613086607cc23a408780820d9c2ac851b045e00443af85e90642021c06d830b0a2e107c0ae84ed0afa08a40b584d70b6d02ce28d804106922d140778457016610b459d40b3955201041a4801f06c62d1c59c875902aa230428b9448812302740ab4059821e43d2022c169085a35e2020c011040e0244059830d0022003461d851b0a2e06ec020841f083209cc141826680830044059800d18761b8c28d8091061a253466b91250a2e1d7c70e830b0dba13b40ae8041029a1c6c739816f1bb50106186830b001a072c0b6849100b20534020828316460112059c011045e14ea048c51b002208bc61d824b0a2e02cc03f8001045e00bc6ec8dd71bd2379c6cf80911b2102ce20f821c802319bc33a8011017e02cc37f87170ebe107c0b081830a5623bc34e80de817f02cc38b824f0cee146c03f8e6b1f0e00b403f8e6b0322116c68f40b38cde19d40b285270a4a05cc2fa851b016628fc0818a7714ca29b40e180af08a629d43ac935f003a0fa47ef40b38cde19d40b285270a4a05cc28d80b3018a2b0c5588ab908a62b0428d80c511fa23e438b824f003a0cac11b81e71552032c2ac8ab6816719bc33a81650a4e14940b985f50e7e093c32e810f038202fc06480d901c60e14059844b023214c43ac886110ba3f7c427884b10a20f1425084690a220254a55844d024a13a409340bf8382093c087866f0cea0594293852502e6112c05f8be116f614c41c280af10be218c3d4901b07b62d1c07e85591772035406b8eff0eba05d40a1902881fb2d2458740bf8cea19bc0b281730a4e112c0e0824f021e146c33b807f0a4a1c5c0a38185061a156473480bf17822de45a28351013a2e9c69c80fd0f1502fe0e0810f0a621d642398869017e050c04e8175043e2cd20c2c44b021e063c5e08b7929ee2da407e878b138503f684f8833109a214485d8ceb047e0f149a5834101fa2f6498e844d17a5051e33a866f02e6) (ReplayFast.packedGroup 6 0x1c0d640c9800e23c2061c0071da902fe0038f968177001c4b340b5800e2b0a050c007172d027e0038ba88127001c5bd408d800e2f0a03ec007019101ce0038a7680ab001c5f04053800e02ea023c00717d100fe003898e807b001c4c94039800e306a018c0071881008e0038c42802f001c0b04015800e00fa009c007035a089a005c00703750016002800b1bce3afc7bd8001042e004c24a84bf07f23d42009cf7f0016379c0028f7b00aa3d7407883e11ea1002e0098f5100163dfa009c3ef1efd00167bf8013000a2d9a009c0051efe379c005c41f07e200b2002cf7b0002085c73c8f7f1d7e00e400288210f8e216a002c005083e002a002cf7f005a002c00283e51eb9002e0038f511cf23dfc1f788091bce125424c83eb07c23dd40168f5d258a1a9c0b040078062004c0038001002e002c16d82dd062e0c9c6db82468027001c00b801327ae00bc003800b000200dc23687690046378c6ed88912129004e0038015001618242ae8ed708da04740094031800e00040058313036200c2009c0130141005e06d8017008e107c119401f827a0464062908302a1005e01e80170016001c189801500260c5c00f837b10e22ba42ce8acf248500f600b80150016001c00983170ed215741b0825710e2529c2a04017808e098c00580070626005400980170aba09941cc835f04fe21c412d92db148e04ec27980b4802f0c5c9f5815e802b005400580070026185c06d8581050621c422f811701e62bd4577875510764e4200ac0db08be36dc20f80071391002e00a855d0eca34f40058309000e089412b820b007a180c0c681308017011c0298015003e1d94003855d00164b646948257041601cc03e81a506be180c0c484ed03563eec4f080f68017005c3b280150aba001c049880d1a7a011c02980130c2e02fc4d481d5001636d40468c5316a620ec4d8809e8017001c0238395002a007c3b289d1097a002c6198210817f011c7c74093808e024c119405380a61d9469e8cb5017e08cc00980730456200205fc7651a7a36da00bcf15002b1d9412b80070002001c00980bf0c12005c3b28093078e376c4868b3304ea36dc5748233002a0c3a05fc0db002e21c46db8638802f1d9469e40158026001c9a68801026e005400b83ac816b004c30b8de31ec63dec7218ebb005626c42b78069184902b61a480b4813f0404577816315cd02360098f8880e302b406b4047800e0002018c02f006d009653d813d00d22c4a003c071000e08f4129809e800f023403882530aba008c06d800700a608c484681232392146427a802507861054289848f0195001e03882532316157406d84470026014c1768047000e00c42c0404780e2004c2ae918b008d02360468053047a02360388253011a027ea3a855d0621023603886091832076a038c0bf002601c40468de702420e1a046c0c3017e027c03882170c2e023406783e91eaa26c475940cf9bba26c46d840c380e202fc6c883e9024238ea04fc0db0826036c20a80712a86004c05f807116ce2ccc10b8617013e125406183ef201a36c2061c2171e8e26c41e3409f81b6033c06180d1013e0bb41258447163e13d43be820b28760f6496f87711d51034603880db019e030c17684470a36007c76b85170c0e385483580f914bd033e0388dda818701c411e408d824201c606d841f00a60bb40b680710186036c22380bf042e004c22f808d1dae0994003858120123c6c10c825d07c23c2c2a592e1273a3d7c6d68d3e811b036c22f816d00e2030c10b80130c2e181469a890d296a242c0468d3f181a13d42d98495201a3bf2038c0db017e085c00986170d5a01c43038d35121a242c0f28d3e8187004c061828300e2099476b80db00a605b40e5821904620eb420f85151e9a296424a8681224d032e05f82170026185c9a78ed11ca6336c4d88fdb07c23f1a061c0c30026036c69a802300a63f140b681cb06160eb48b693df09e6076ca8d40c3802609fc1418603018605b40ed94c30d0652ec199815d0dd1030e06d873304960e2469a86030c0e02fc10b80130c2e24344858d3f03ca05b435684648127107c06d403184a61574049837d0062009205fc013017e391430b82171efe3d942d88c0d1d7902fe20a80da816b01044da409d800200da046d51b273a550a026cf2503ea00de0268df1006e107c6f5404d888e039c6fb8df50c3a08f47c7804c806f00dc1178df6806f0ee401b83b91b2636cc119821b25f61ef41f693d3104605842148431265237ba01bcd930b8a36cc5828deb006e37d47c793950f7a208c9e983ed222236dc99a8dee80c717f4057838503a250b4730832b0446320c120885d10d2018c033909f217616242d98085010e022e04580350c45021e280848d0f9602d43e84035815e05540a9828a801329ac0468035049a027401a8bb9010e166c2d2813914d601ac01a8bb9001a2ef43a686ad12da2edc02185cd1cc2002401980ad015605c405f8bb103f6143c0ec40bf82722edc01a806b17723984057874d24be21843fa80ab015a010c2e68033036e05040e4896d12e204240fe877b0fde1ff418180bf1676172c5d587df001e1ca49c682d2817f098c3ba4087827229ac0358035177200345de874d12da25c405f8827110649c45788b73176e010c2e68e610c420fd40438037015a02ac2e481710eea)))) (q (q (ReplayFast.packedGroup 6 0x24c5888f2d01a1001e006804d001200640798053008e01cc03c807d03a20acc003403d807e00f403e835f06d6027c02880b480ab08bc141404d80e6003473380f7117a1d741c7807d05da030c05c8093007702bc2e0402781ee074405f80268037010c5344015801a170453d400d80be006c176800d002a2f0400d8055023229d401d804d022e12248bf8bfb16f1013602a801b05da34945f2874d01062b04026811924b601e43b381a706be2e9c36c815501162e540118b791d0208fc23888050f5e01745e580210662030406f843e8117015408c917f2afe346c5bc82a103ee17f47ea926a807729d400d82ed161a393c7448a7500362c34727805317ca150c34f8767023201a40418ac1009a00545e082ed00162e9c62486d902aa00ec0578b790c263a04abf800101ea0cec6cf850b02d100ee01d87b08107307c00d404d8232072453a403b898e1e2a00ac429002900de2c48049010a00ac045401b806e006c00040378076006c02a8b0d0b4a379200dc05f0076006c02a800b023200dc004875b132a26048bd8bc1032e066c0578b790122472401c8edb174e07dc0e7823f172a0d241684037803601540058119061a29d40598116801b003453a401b803600dc01dc11900d629d200dc08f0036064c10c8a750fd6003200dc08f010601840268e691e5e00ec00d408f822e01540058119016629d2041c08f092a020a047c49529a5020e53a81bd24a6003200dc04517ca01840268055130e262c08c822f179613ac5e98a75000238b409682170f3e21341dc8e0f0e9a0fe41de8cdd1d8e3b246558819078a166c30c85c70a7e006c266405f80322d12006c119001201543ad800d17d62e52006c00900be00340188b78801b046402a800b00121d5c08b800d00d607242fe88571cc61e2c80d81f7213e20449f590bb230608fc1a48ecd0fc2146491984ed218d017e08c8b0d1d8601a404e405d86321bc45608c4900b7055438f405386da0102025c49500fe1ab413581912ac2347c35a849500fe1bc4025404f94d2043c55a404b822e1684078826b008d008e2fe80af070a068402f4019845e014c011811d0b02016c00c9005009e26fc05d8023000a014c78580fd01ae029c0008145149d0066802804f137e160405d900901aa023c0548f1b18ee00142b683a9014a098c24a889f1032208440e8823107e1e7443e805d1e1622fc05e859d2676097c80380b70b561294025827501d23de46518ea11d72078431e952101da413400c8cf509f214fc37a87e3038204b434785850a3d017625d80a4809f036405d8023000a014c02784950d020332027d351014a402c002826300a6160480480d50526069c0da844500ba02f417680bb1e3631dc011889f1032208441f87c7009e401434084a9020101760738b62809f035402780bb1e3631dc804823f000a4b5c7138ca30106017478540d581763c6c804823f000a03640008217023e401407c82ed01aa037405e8f0b1b5a389c651808281f326fc07c8819107e001401180d90002048406b811f200a085c05d8f1b014a12ec2528f0b0f421e3a07cc12101763c6c63b889f0009035e02980a701f2172c61a82f905fe2fdc607917f01ad048608f900501b2160405d849502fe03f208fc0530046047634084b90149040642d8eb9282e4a6a06ec05b0b01036652780bb023a3c6a06ad0090b02014c131859d26d60dec15a81d705ad016ea0780a4804702ec00292471e36008c1f78a4e8047402405280230d8a016c4ea86c1223e004413180011f520dec19683352afe23bc148838880b7008c00880a50d8a098c2c09009137e30549b588ef00b608f411a816d28e1016e1e482910265008e02980bb00461d9c002826300b60f7c2c090051e3626fc88f821906f63c2c2ce88bf0179016e002802304c6033449a80fb00b6060428c850b01b20326186823a804722cc2c086ad000a098c1be80c90046172c06a404b8176040420b8e491c46390c71c83491c4e03742528e4101da18f4713856d0b8a413c1fc863b0fc6012c40c881d042e20fc43e80010cfa54845278c870b9601a47f340dd8b8a014c07c80a707f2172c10b80dd000201a45274101a81e390a066c5c51e36033424a85c50202047c1078a4e823f171408ec3ef26a10406721827719163cf2066c0cd0b8a03f6785849d1e3503362e29004817b3aac13a8e328177107c07e40b7862a38f2053ca950b9603e2052c22f2485014e28b80a50e2e014a052c0fd045e001428d8263014a029c13b80b70a2e107c03f953503d22aec34a8158814f390c052c0450179014e1178005008213d41e040399d020052018cedb0029008e011851b0279008e28d8031002a10a4117800500a6029c01180cd017600e402185c10b9a00cc05580a4814f014c08b8759036e0bb4929822f000a0054214851b006201ac3ac85cd1cc202ac0218033001202960168171085a399c13b80a503da10543c1882326523ad2029c51b17c900c6029845708b200c2029c05308aa029a07ec00b0059032e58180cb02362a82003c00701f902de00380b6819b001c06640fb800e047a07cc007179903de0038b0e81e7001c5a340f1800e4e22073c0070689022600380888173001c05c40df800e082206dc00702b50366003820481af001c0ef40d5800e3c9a068c0071801033e00385a68197) (ReplayFast.packedGroup 6 0x103442e909f045e0dac8ea81d701fe040c86a88ed039a0bb4183813d1c2604d2014c007002200343ac800b003200a407780c506d607ac081807908760bb409a802f27b100a600385fd001a1d6400581d10a6a33ec00e90fb10ba4d7c8eb8061213e158c2c481f7005200dc0648aa0806f0dac03c802e8053001c2fe909f0b12012485d85b303c61ffc015801900361d9c0068759155224dc5a58ae9061a3ddc01b8ccd09c60d240bc401b8082014c1b78aa88023001c0058019001a071ca16885d213e00a408b801b050a17f401d803f008a0044029854701de16240fc830d00a100fe0068029022e006c01d80070bfa071c005942d10ba427c0b88759007e016c00e858921f601840fb804f162601e45b0823a809f006c006800700b6007401481c70eb2002ca1690fb0bfa218c44181dd07de00fc08b803b0032013c1a4835500f22c02027c01d038e50b4431901b0576026c44187592506217484f90bb0b6602140f190fb0bfa21844258171009e043c523807916c2011a02dc03f001a071c003800b285a217c3d48171092a016c09e403f801a00a408b801b0076001c00c803f01de0d7c03c810300b3276407f403f8632003400d80070bfa071c005942d10c6220c80d885d213e21844258759003242ec05782bb003a4a0c0ee81e3219e02142d9802b10e60fbc43a85c1007e013c08588e70515013e460849f075e00d201fc1c702ee210c251403b801a071c003800b285a05c400c8009085a046c1a48041035e268c4cf812f13c9006e00681c7000e002ca168869102a006c01d9087001100ee00d803b003203bc014811702e2125400680070eb20b9452b830d029e01a4574403b8076006c0148117001a071c003800b285a218c80d885d0ffe1d641178053162200fc184830d000a013c087814f2226052c01283551711013e00681c7001629ec534810311ce238c5338a4702aa0d54934847113de00f4151809b012d00fe0b884950052045c01d807f1622014c00d800d038e001c005942d10be1ea44ea8e690692013c2498058807700a408b800d038e001c005942d10be1ea424a8019166a038c029803b16fd006e176803f00a2006c0048029022e00340e38007001650b4434881502e2017489f91f50e8211cc1788061004a51cc5cd405d801247d409e401b85da01440148117001a071c003800b285a217c3d48171092a017458889d50692016400d805b82a206444d64059975a016453d401b80b645fc014811705da01744ea8349162200340e38007001650b442e87ff0eb2006c0ca8a6714d229b41c181550db249a42fd825880370174588800d000e002c0b887591d0208fc841804f0035016e014811705da01744ea83491622016c000852880b700340e38007001650b442f87a9148e016c580405d85da01741a4801901de00340ca8a5680bb00a44ea811680a300a408b800d038e001c005942d10ba214400c80410ebe011400885110b0e0144029836316862d0445c8b3880a300a408b8041069200340e38007001650b4434881522ee002201fc029022e00340e38007001650b4434881500322cd401f805300820024025c34922ed00fe0718019166a00a408b800d038e001c005942d10be1ea424a8b7f2ad6002401dc03b15fa00fc0348a64807f001c00680e308e6299201ec06500e100ee0b8807906be120c4d68b70805300340e38007001650b44348815009600248bb8349007600a401f803d05da1ab442e909f045e09f411f8b5b0bfa480c144404b807600a401f803d05da00340e38007001650b442e909f02e23494028804700962dfa023c5fd003a08b42c4403b805200fc01e82ed007600340e38007001650b442f888f00ba0024692804680bb00ec003803f005200f40188135001a1ab4117913f1d2a031c1a491ec80a3001c692804b0279011e8bf8b11173603945c44029807a1ab401480ff1c9e040a014c00d000e002c02680470052167c33386b4809b16642fc915e808f00340e38007001650b401e803f008e245c489885f111e05c400c80e501962c041af8b11025e2bf2014c00d038e001c005942d007a011c48b89130d5a006401480cf0d6900a632f86b3197a00a48af4047801a1ab44318883000e002c00c8e4f0b46067c3fb86b50bf217dc332865f0cce239c4719064807f00f401d800d038e001c005942d10c6220c00c80ef126e24cc59b803f15d2168c0cf87f70d6a17e42fb86651fc500fe00c86ad004e45fc9e1403d801a001c0e38974807700340e38007001650b4430889702e21d6401d803f009a00f405182ed008d0136003800d038e002ca168861112e05c424a8691057a1ab403f81b106261ae473485a3102d011e003800b001a3494926804b14f500fe00681c7000e002ca168861112e00f400680070eb20064a118a56807b1684003403b801a00241798c92804f001c00c85a10111001e005801901e600340268009000e0db401e8046800f0134004800d00fa0064079822f000e045c3aa802704fa01cc11f93dd10ba00fc0fb803b016a435428d82ed0252011a01dc07d03a200ec0498b1122fe472404f80a1011a0e040aa812b010100ee01d807c807f4f7442e909f00fa50c4050917f012602bc1434027801a001c08b807d004e01ca003c04d001201f400c80f300f2014c07b807300d200046eb8007015e)) (q (ReplayFast.packedGroup 6 0x1fdc3948a7b11ce29a40138519147d0096010800d000e000c58380fb022e0c04537402380420034003853510d2205400780231a4a002489f8995069201042364023801e0034003853510d220541768995132e0022010c0310037000c00d8b8f0042145c5cd4021801a001c29a801b12ca21a440a885f111e1ea442e828503a2003c3ac800b14ce008408b894100122c445c486d90cc6008c5598027206a5634841868d0d162c72011c0030a322e3a010c00d000e14d400d802110d220540118ab30c1a0024007806f12be2e22011c00d000e14d400d802112ca258442f87a903a2003cab58009162201e45c48349135a041c015402190d22054431901b001a0744007800700162bfc533830100d21ec41cb8117216202a40048b8d16223cb43098b892062563c559401b801a001c005801b001244fc45e834905e20bcc08b80410692003c117827d049234ca00dc00f00360084011805306263492011c00d000e14d4431901b03a2008c5e380250a71008e003800f16222eb4006853510ba214402b83f72372100c5ef4021801e006c3d98b11001a001c29a885d10a2218c0e88021156a008c55c805707ee100c8dc8abe8047406c0f385388043006c0078b11001a001c29a88632036217442882850006002c0108b0100462e7c05887b114d1008e02b83f70806464c5d240218a6a217c44787a910ba1ffc0e887590db240d4ac689ad210649ac1aa904b218a026c07590e9054a1f743ed879b10fa044c3358011802250c200dc00d000e14d443087f50046003c0e8885d10be1ea4447801b0052045c00180fb061a496c0d3876700420cc4777800b01be00b2015c53510be1ea40e8806d021a26b2014c00f00160034348943111ce09a4003800b0d5a003c5888e37050a00341178e5d004e540c69d40278ffe1d6481a86d924d6563427183552106198c862863f01c1006e011800d000e14d442e801b07ce045a00dc3830016003434894310035008e0fb83e703ee0e0c00680070a6a217414280030016045c34880110037003c8e48b1100060034003875914d229bc53685fb09c60fec53d86db0a1a29ca008c691070614d442f888f10c2225c3fa87a310ba1d6417c82cf284e444c03b94230c7e03ac033859f272e1f443e7879b10fa1fb408a866d05520f3cac6400f803203bc52b806b0032001c00680ef14ae003c08b830115d20044004800b003a01ec8bf8b34801f006452b800d01de001c29a88632036004400487590016003c554801b069201e441d80d302ee010a00dc02300322d2c00d800f15521ab452b800d01de001c49989370006009c5a180030032142c59f40278b8e172429a885f111e1ea442e88511066546464086d72a16464c01981070132431467a863d1116208c41f853f0eda4c9c23c83cd19d5008e00c80030a2e2cfa00dc22f0009003e00880090ece006452b800d01de001c29a8863203607440018b3f0eb2002c0b881d700362d2c92d8ae91076034c011800f0cba24d4aa788ff274a2d02011c01901de295c003800b001a14d4431901b0f6202ac5a58861104a000c2e483530b4a0fd2008c007003203bc52b800d0eb2009c006801914ae0e3c00380ef00160b340088029166a22f4a0d869f05da4ee40d2913f015a146c0cc834903150046006800b00320e3c52e88bc8007001c00c800d004603bc29a8869102a00ac001847d0011000e00c802300562ba400680ef000e000c08b830114ad000e001802b002200640118aa9001a001c3ac800b0fd610ec52b883b05da4f6459b40038032008c006800701de14d442f888f00222aa43ac83490a360d845a58b390db21bf42e38019004600ac574800d000e03bc29a8863203621843d181d1000600440058a5710761ec4069886b0336091401981488057006401180ef00222aa424a8007001a00ac1a4913f00120dbc3068361169604448f88b38805700640018023166a0044554800d0056002430690b522fe045c5a581b3166d00ae00680070032008c077853510d220540018b3500222aa43ac838f227e265417693c1022e01040cc8a5728361a7c9dc81a50316009e082804280470034003800b004600240e9942d10d22054025805480470034003801104d2031429a88632036074447e88f9092a002c00c807f147e008c55081e7000200f43d880d30e8e02ac7d181090ee9008e134801100062ac45888ab50032008c08b801b158e1b640068a3f000e031429a8861109e1e8c0e8807922fe0c341a48ab3225a04ac32e84e10936090c2908abc804700340088269147e001c062853510c2225c0018ab100160c04550917f156639746c182f9116207dc563865d04c21d8a001c0070bfa0044005800d045e009c00481d3117a10b47cc942d0692217484f80290006031401191c10511008e006800903a6001c2fe81f7044203fc011802b26ba045a015c34905da067423d81ef030d008e1768238800750b442e909f10ca21a42fe91d71f321d6467d801d21f642ec2c4802b1eee0c7418f821f0006008c0a186b1060a1fec3e54029801a001c005800903a650b442e909f117a0bb400c80ef008e2972013c2850052045c0138007001600a408b800d0a5e218c441840d10ba427c008822f005e031455090bb047e011c13e82ed06920db463c8ac6805f001c0058029022e003429788631106) (q (ReplayFast.packedGroup 5 0xc0ac851900221ab4003822f000a000409e85c90026003c001800b0032003406281c724f2046c42e885f00121ffc3d4888f13aa0d241af8151003e1b6493589ad218a00cc03a40118002001c1178005001a045c00880c5002e00761428007000204f42e4801302ce003c005800d018a071c93c811b009a217442f80090ffe1ea44478b1102a2007c93580270c862c7200dc0030002145c0ac401584d2003a009c015071e004c000800b001a006c45e90c905fa00c407f401b8002003400880c5000e004c08b8017838e315c07140158012000400a813d132e003a00ac00d00020044062800f001608bc4f794fd02a1004e00680010022031400780070016004c09e89ef02a2040c00a800916220d7c03c805901c50056005811b0019004e0008011018a000c0ac800f0016003402980410a1a00241a48095038a3202008c001000614640ac400180020d2400840018002005a008c055001d0006007801306da000400880af000e00343ac800b0029004e0078011000e0034117802080230004009800f000e00345bf8053022e29941808afd11f60042000c01b001a074400387590016006411780050b8e00041c285fd015e008c0129279190633ec00e885d10d243ec04d8099213e245c48980350b12021c523402380460002012c0070002006c00681d10eb255145504023801e001c006822f06d6008613e823f217611bc3f340018026000c5ba80010a322ac2000c01b0016003493c88632036004c57e8007001600b41178005001a0744001800114ca01a462d90b1082a107c6ee82bf1bb1006e009800f001a001c3ac800b0036045c796807906920d7c010895912ba29945588b7102aa00ac08388c08043006c08b830d001a008c003401b800e002c006802527ba217c44787a910ba427c010800f21aa004c0e8822f0036011c4ae8029004e53f45b84029801a0744003872926b900960108013000e003453280238a6a217484f80468043001c00683070042299c34887b5000e004c53285fd11c6239c00681d1001e1d64005801909c629a41af82508043001c5fd80118026000c003800b001a00445b7401b8026001c005800d11fa23e40318ab0802f0024003913f0019004e117800f001a001c0098009227e0d2429a8869102a008401191ed0012001c6e383971a65004e011801b0016009400987670d3e55fc1848d1b005a1b445f980170072036c309833a802700940078b11004600840148a470a322c4c5808913122e0034003853510be1ea40e880131542026c4d68355020e01b2014c117004a003c5888023001a001c29a88631106217c44787a910ba0a140e8800b0602) (ReplayFast.packedGroup 2 0x1b045e001400080070016003409e800305da003c06292790236218442e88630012225c4418011022e0074071838502fa103407f8307026a1a441e790248023000409e800b001a003c062927910c21e8c08d800900060c3418480ff026a3f0c081400f80060bb4005800d002a22f400440038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32714 : (runProg 6 (evenMask 217) (s32714,get4 s32714 0) p32714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h110 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,Z4777,Z948,Z948⟩,⟨(R Z1896 u38 38),Z5660,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6837,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z4987 u76 76) u112 112),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2112,(R (R Z6084 u44 44) u70 70),Z2112,Z2112⟩,⟨(R Z3014 u90 90),(R Z7123 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,(R (R Z5223 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u110 Z2327 110),(R (R (R Z6382 u24 24) u44 44) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3210,(R (R Z7403 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4400 u26 26) u90 90),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5456,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6668,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,(R (R (R Z7565 u24 24) u88 88) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R (R (R Z4822 u26 26) u90 90) u112 112),Z979,Z979⟩,⟨(R u102 Z1962 102),(R Z5824 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2882 u24 24),(R Z6881 u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1235,(R (R Z5059 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6172 u82 82),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3056 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4210,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1464,Z5261,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4418 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R (R Z5525 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u36 Z2664 36),Z6738,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3433,Z7691,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z4910 u76 76),Z1025,Z1025⟩,⟨Z2027,(R Z5870 u112 112),Z2027,Z2027⟩,⟨(R u49 Z2926 49),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3974 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1345,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1345,Z1345⟩,⟨Z2178,(R (R Z6215 u44 44) u82 82),Z2178,Z2178⟩,⟨Z3109,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z568,Z4268,Z568,Z568⟩,⟨Z1495,(R (R Z5334 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6559 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4530,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1757 102),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2744 113),Z6767,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,(R Z7736 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1075,(R Z4950 u76 76),Z1075,Z1075⟩,⟨(R u102 Z2060 102),Z6023,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2971,Z7058,Z2971,Z2971⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4060 u76 76),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1387,(R Z5183 u112 112),Z1387,Z1387⟩,⟨Z2236,(R (R Z6350 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4369 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,Z5396,Z1529,Z1529⟩,⟨Z2541,Z6608,Z2541,Z2541⟩,⟨(R u127 Z3292 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4710 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1821 36),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2790,(R (R Z6800 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3536,(R (R Z7788 u44 44) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,(R (R Z4785 u26 26) u90 90),Z952,Z952⟩,⟨(R u102 Z1906 102),Z5729,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2841 127),(R Z6843 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3832,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1151 u24 24),(R Z5006 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2125,(R Z6103 u82 82),Z2125,Z2125⟩,⟨Z3018,(R Z7132 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z463,Z4170,Z463,Z463⟩,⟨Z1427,(R (R Z5229 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2347,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2347,Z2347⟩,⟨(R u110 Z3215 110),(R (R Z7409 u24 24) u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u110 Z716 110),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5509 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6703 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,Z7643,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z986,(R Z4855 u112 112),Z986,Z986⟩,⟨Z1977,(R Z5839 u112 112),Z1977,Z1977⟩,⟨Z2888,(R (R Z6910 u70 70) u82 82),Z2888,Z2888⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R Z1260 u26 26),(R (R Z5074 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2165,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2165,Z2165⟩,⟨(R u127 Z3063 127),(R Z7195 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4242,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,(R Z5288 u112 112),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6523 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4426,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5529 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R Z6745 u116 116),Z2669,Z2669⟩,⟨Z3452,Z7696,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1051,(R Z4924 u76 76),Z1051,Z1051⟩,⟨(R u36 Z2035 36),Z5960,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨Z2182,(R Z6232 u82 82),Z2182,Z2182⟩,⟨(R Z3118 u116 116),(R Z7236 u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z587 u44 44),Z4292,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1500,(R (R Z5338 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R (R Z7524 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z763 15),(R Z4634 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1773 36),(R (R Z5566 u26 26) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2764,Z6783,Z2764,Z2764⟩,⟨Z3498,(R Z7749 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨Z1083,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1083,Z1083⟩,⟨Z2083,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R (R Z7083 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1392,(R (R Z5194 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2241,(R (R Z6363 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4374 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R Z5413 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6623,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4720 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),(R (R Z5585 u26 26) u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2794,(R (R Z6805 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3543,(R Z7818 u44 44),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R (R Z4799 u26 26) u90 90),Z966,Z966⟩,⟨Z1923,Z5740,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6849,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,(R (R Z5032 u76 76) u112 112),Z1168,Z1168⟩,⟨Z2134,Z6132,Z2134,Z2134⟩,⟨(R u63 Z3025 63),(R Z7153 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4192,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5233 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z6398 u24 24) u88 88),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u110 Z3219 110),Z7444,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4410 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1627 u24 24),(R (R Z5515 u26 26) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7653,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z4888,Z1004,Z1004⟩,⟨Z2004,(R Z5849 u112 112),Z2004,Z2004⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R (R Z6932 u24 24) u70 70) u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R (R Z5088 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u110 Z2169 110),(R Z6195 u82 82),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3080,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),Z4256,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,Z5297,Z1480,Z1480⟩,⟨(R (R Z2476 u44 44) u46 46),Z6539,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3249 127),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4470,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5535 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,Z7705,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1058,(R (R Z4933 u76 76) u112 112),Z1058,Z1058⟩,⟨Z2039,(R (R Z5974 u24 24) u88 88),Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R (R Z6998 u70 70) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z375,(R (R Z3996 u26 26) u90 90),Z375,Z375⟩,⟨Z1366,Z5140,Z1366,Z1366⟩,⟨(R Z2214 u44 44),Z6256,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3122 u116 116),(R (R Z7252 u44 44) u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z618,(R Z4300 u112 112),Z618,Z618⟩,⟨Z1508,Z5350,Z1508,Z1508⟩,⟨(R u113 Z2533 113),(R Z6584 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4646,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R (R Z5571 u26 26) u90 90),Z1808,Z1808⟩,⟨(R Z2777 u38 38),(R Z6790 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3505,(R (R Z7760 u44 44) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z173,Z3774,Z173,Z173⟩,⟨Z1093,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1093,Z1093⟩,⟨Z2090,(R Z6067 u70 70),Z2090,Z2090⟩,⟨Z2994,(R (R Z7088 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z434 65),(R Z4112 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5201,Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6370 u24 24) u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3177,(R Z7357 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z671,(R (R Z4379 u26 26) u90 90),Z671,Z671⟩,⟨Z1546,(R (R Z5419 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u49 Z2549 49),(R Z6635 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R (R Z7551 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z887,(R Z4734 u76 76),Z887,Z887⟩,⟨(R u36 Z1837 36),(R Z5604 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2799 102),Z6822,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3561,(R Z7835 u44 44),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R (R Z4818 u26 26) u90 90),Z972,Z972⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5750,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2860,(R Z6866 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨(R Z1177 u88 88),(R (R Z5051 u76 76) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z6144,Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R (R Z7164 u44 44) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4200 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6416,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u110 Z3223 110),(R (R Z7490 u24 24) u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4414 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1644,(R (R Z5519 u26 26) u90 90),Z1644,Z1644⟩,⟨Z2652,(R Z6722 u70 70),Z2652,Z2652⟩,⟨Z3417,(R Z7670 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4902,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2016,(R Z5863 u112 112),Z2016,Z2016⟩,⟨Z2912,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R (R Z5107 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2174 110),(R Z6203 u82 82),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R Z3096 u44 44),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4260 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5328 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6547,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4500 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R (R Z5539 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7722,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1070,(R Z4939 u76 76),Z1070,Z1070⟩,⟨(R u36 Z2049 36),Z5999,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),(R Z7020 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4034 u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1371,(R Z5168 u112 112),Z1371,Z1371⟩,⟨Z2223,(R (R Z6294 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u63 Z3128 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4313 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1515,(R Z5369 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2537 113),Z6600,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7534 u24 24) u44 44) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4680 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5577 u26 26) u90 90) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2782 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3521,(R Z7767 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3816,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1111,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1111,Z1111⟩,⟨Z2107,(R Z6076 u70 70),Z2107,Z2107⟩,⟨Z3005,(R (R Z7093 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4133 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z5206,Z1404,Z1404⟩,⟨Z2312,(R (R Z6375 u24 24) u88 88),Z2312,Z2312⟩,⟨(R Z3198 u46 46),(R (R Z7399 u24 24) u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4392 u26 26) u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1550,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1550,Z1550⟩,⟨(R u113 Z2573 113),Z6652,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z922,(R Z4764 u112 112),Z922,Z922⟩,⟨Z1891,(R Z5647 u112 112),Z1891,Z1891⟩,⟨(R u63 Z2811 63),Z6829,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,(R Z4780 u112 112),Z949,Z949⟩,⟨(R u102 Z1899 102),Z5662,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6839,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z4988 u76 76),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2113,(R (R Z6091 u70 70) u116 116),Z2113,Z2113⟩,⟨(R Z3015 u90 90),Z7127,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,⟨(R Z1416 u26 26),(R (R Z5224 u26 26) u90 90),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u110 Z2328 110),(R (R (R Z6383 u24 24) u44 44) u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u110 Z3211 110),(R (R Z7404 u24 24) u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4402 u26 26) u90 90),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5461,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z6679 u44 44) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R (R Z7566 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z4823 u26 26) u90 90),Z980,Z980⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z5828 u112 112),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R Z2883 u24 24),(R (R (R Z6887 u24 24) u70 70) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z271 u38 38),Z3873,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1247,Z5062,Z1247,Z1247⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z6177 u24 24) u82 82) u88 88),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3057 127),(R Z7176 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4224,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1466,(R Z5264 u112 112),Z1466,Z1466⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6460,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4419 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R (R Z5526 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2665,Z6739,Z2665,Z2665⟩,⟨Z3434,(R Z7692 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z4917 u76 76) u112 112),Z1038,Z1038⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨(R u49 Z2927 49),(R (R (R (R Z6954 u24 24) u44 44) u70 70) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3976 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1349,(R (R Z5112 u26 26) u90 90),Z1349,Z1349⟩,⟨(R u110 Z2179 110),(R (R Z6216 u44 44) u82 82),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3110,(R Z7228 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z573,Z4270,Z573,Z573⟩,⟨Z1496,(R (R Z5335 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4534,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u100 100),(R (R Z5563 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6776 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,(R Z7738 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3761,Z146,Z146⟩,⟨Z1076,(R Z4951 u76 76),Z1076,Z1076⟩,⟨Z2066,(R Z6031 u70 70),Z2066,Z2066⟩,⟨Z2976,Z7062,Z2976,Z2976⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z4065 u26 26) u76 76) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1388,(R Z5187 u112 112),Z1388,Z1388⟩,⟨Z2237,(R (R Z6354 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u127 Z3154 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4370 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,Z5405,Z1530,Z1530⟩,⟨(R u49 Z2542 49),(R Z6611 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7541 u24 24) u44 44) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4712 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1822 36),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2791 102),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3538,(R Z7789 u44 44),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z953,Z4788,Z953,Z953⟩,⟨(R u102 Z1907 102),Z5731,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2846 127),(R Z6845 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3842,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R (R Z5008 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2130,(R Z6104 u82 82),Z2130,Z2130⟩,⟨(R u63 Z3019 63),(R Z7134 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z466,(R Z4174 u112 112),Z466,Z466⟩,⟨Z1429,(R (R Z5230 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z6394 u24 24) u88 88),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3216,(R (R Z7410 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5510 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6712,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,Z7645,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R Z4879 u112 112),Z990,Z990⟩,⟨Z1978,(R Z5843 u112 112),Z1978,Z1978⟩,⟨Z2899,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z302 15),Z3877,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1273,Z5080,Z1273,Z1273⟩,⟨Z2166,(R Z6185 u82 82),Z2166,Z2166⟩,⟨Z3068,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),Z4244,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1473,Z5289,Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6527,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4454 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5530 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6747,Z2700,Z2700⟩,⟨Z3454,(R Z7700 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1052,(R Z4926 u76 76),Z1052,Z1052⟩,⟨(R u36 Z2036 36),(R Z5963 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),(R Z6985 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z3986,Z354,Z354⟩,⟨Z1361,(R Z5134 u112 112),Z1361,Z1361⟩,⟨Z2189,(R (R Z6238 u24 24) u88 88),Z2189,Z2189⟩,⟨(R Z3119 u116 116),(R Z7241 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z588 u44 44),Z4294,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1502,(R (R Z5339 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u113 Z2530 113),Z6575,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4636 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1774 36),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2768,Z6784,Z2768,Z2768⟩,⟨Z3500,(R Z7751 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3765,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1084,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1084,Z1084⟩,⟨Z2084,(R Z6059 u70 70),Z2084,Z2084⟩,⟨(R Z2989 u26 26),(R (R Z7084 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4078 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z5195,Z1393,Z1393⟩,⟨Z2271,(R (R Z6364 u24 24) u88 88),Z2271,Z2271⟩,⟨(R u127 Z3165 127),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4376 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1540,(R Z5414 u112 112),Z1540,Z1540⟩,⟨(R u49 Z2546 49),Z6628,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u112 112),(R (R (R Z7547 u24 24) u44 44) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1830 36),(R (R Z5586 u26 26) u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u102 Z2795 102),Z6819,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3553,(R (R Z7824 u44 44) u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R (R Z4813 u26 26) u90 90),Z967,Z967⟩,⟨(R u102 Z1951 102),(R Z5747 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2852 127),(R Z6851 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1171,(R Z5037 u76 76),Z1171,Z1171⟩,⟨Z2135,Z6136,Z2135,Z2135⟩,⟨(R u63 Z3031 63),(R Z7155 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4197 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5234 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z6399 u24 24) u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u110 Z3220 110),(R Z7450 u116 116),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4411 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,(R (R Z5516 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z6719 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z7655 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4894 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2009,Z5851,Z2009,Z2009⟩,⟨(R Z2909 u88 88),(R (R (R Z6946 u24 24) u70 70) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R (R Z5102 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,(R Z6196 u82 82),Z2170,Z2170⟩,⟨Z3086,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4257 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R Z5307 u112 112),Z1481,Z1481⟩,⟨(R (R Z2477 u44 44) u46 46),Z6540,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3250 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4482,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5536 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6752 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,(R Z7713 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R Z4935 u76 76),Z1063,Z1063⟩,⟨Z2040,(R (R Z5976 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R (R Z7004 u44 44) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4002,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1367,(R Z5144 u112 112),Z1367,Z1367⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨(R Z3123 u116 116),(R (R Z7254 u82 82) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z619 15),Z4302,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,(R Z5359 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2534 113),(R Z6591 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4658 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1809,Z1809⟩,⟨(R Z2778 u38 38),Z6791,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3506,(R Z7761 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z179,Z3794,Z179,Z179⟩,⟨Z1094,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1094,Z1094⟩,⟨Z2095,(R Z6068 u70 70),Z2095,Z2095⟩,⟨Z2997,(R (R Z7089 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z437 65),(R Z4118 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,Z5202,Z1401,Z1401⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6371 u24 24) u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3182,Z7361,Z3182,Z3182⟩⟩,⟨⟨Z676,(R (R Z4380 u26 26) u90 90),Z676,Z676⟩,⟨(R Z1547 u90 90),(R (R Z5420 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2550 49),(R Z6636 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R (R (R Z7554 u24 24) u88 88) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5605,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2801,(R Z6824 u44 44),Z2801,Z2801⟩,⟨Z3572,(R Z7836 u44 44),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z4819 u26 26) u90 90),Z973,Z973⟩,⟨(R u102 Z1956 102),Z5751,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2870,Z6873,Z2870,Z2870⟩⟩,⟨⟨Z258,Z3863,Z258,Z258⟩,⟨(R Z1179 u88 88),(R (R Z5052 u76 76) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R Z6159 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z7165 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4204,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1454,(R Z5243 u112 112),Z1454,Z1454⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6423,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3225,(R (R Z7491 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4415 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1645,(R (R Z5520 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u36 Z2653 36),(R (R Z6728 u70 70) u116 116),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3418,(R (R Z7679 u44 44) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4904 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2022,(R Z5864 u112 112),Z2022,Z2022⟩,⟨(R u49 Z2914 49),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R (R Z5108 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u110 Z2175 110),(R Z6207 u82 82),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3100,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z557 79),Z4262,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z5329 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6548,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z7515 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4504,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1726 36),(R (R Z5540 u26 26) u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2732 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,(R (R Z7724 u44 44) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1071,(R Z4941 u76 76),Z1071,Z1071⟩,⟨Z2050,Z6004,Z2050,Z2050⟩,⟨Z2961,(R (R (R Z7028 u44 44) u70 70) u116 116),Z2961,Z2961⟩⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,⟨Z1375,(R Z5174 u112 112),Z1375,Z1375⟩,⟨Z2224,(R (R Z6296 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u63 Z3140 63),(R (R Z7273 u44 44) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4314 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z5370,Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z6603,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7536 u24 24) u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4694 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1815 u100 100),(R (R Z5578 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2783,(R (R Z6797 u24 24) u88 88),Z2783,Z2783⟩,⟨Z3522,(R Z7771 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3817,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z4978 u26 26) u76 76) u90 90),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2108,(R Z6079 u70 70),Z2108,Z2108⟩,⟨Z3008,(R (R Z7094 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4134 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5207,Z1411,Z1411⟩,⟨(R Z2318 u46 46),(R (R Z6376 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3200 u46 46),(R (R Z7400 u24 24) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4393 u26 26) u90 90),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1551 u90 90),(R (R Z5428 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2575 113),(R Z6655 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R (R (R Z7559 u24 24) u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z937,Z4768,Z937,Z937⟩,⟨(R Z1892 u38 38),(R Z5648 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),Z6830,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,Z4781,Z950,Z950⟩,⟨(R u102 Z1900 102),(R Z5689 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2837 127),Z6841,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z4989 u76 76),Z1129,Z1129⟩,⟨Z2119,(R Z6095 u70 70),Z2119,Z2119⟩,⟨(R Z3016 u90 90),Z7128,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨(R Z1418 u26 26),(R (R Z5227 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2338,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2338,Z2338⟩,⟨Z3212,(R (R (R Z7406 u24 24) u44 44) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z709,(R (R Z4404 u26 26) u90 90),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5484 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6683 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3375,(R Z7592 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,(R (R Z4824 u26 26) u90 90),Z984,Z984⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z5832 u112 112),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R Z2884 u24 24),(R Z6891 u70 70),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3874,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1248,Z5066,Z1248,Z1248⟩,⟨(R u110 Z2163 110),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u127 Z3061 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R Z4238 u112 112),Z512,Z512⟩,⟨Z1468,Z5266,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6483 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4420 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),(R (R Z5527 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2666 36),Z6741,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3437,(R Z7694 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3704,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1046,(R Z4921 u76 76),Z1046,Z1046⟩,⟨Z2029,(R Z5955 u70 70),Z2029,Z2029⟩,⟨(R u49 Z2929 49),(R (R (R (R Z6956 u24 24) u70 70) u88 88) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3978,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1350,(R (R Z5113 u26 26) u90 90),Z1350,Z1350⟩,⟨(R u110 Z2180 110),(R (R Z6223 u82 82) u116 116),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3113,(R Z7229 u82 82),Z3113,Z3113⟩⟩,⟨⟨Z579,Z4282,Z579,Z579⟩,⟨Z1497,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6564,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4538 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z5564 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2753,(R (R Z6779 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3495,Z7739,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z147,Z3762,Z147,Z147⟩,⟨Z1081,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1081,Z1081⟩,⟨(R u102 Z2072 102),(R (R Z6035 u70 70) u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2977,Z7067,Z2977,Z2977⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R (R Z4066 u26 26) u76 76) u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1389,(R Z5189 u112 112),Z1389,Z1389⟩,⟨Z2238,(R (R Z6359 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4371 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1534,Z5409,Z1534,Z1534⟩,⟨(R u49 Z2543 49),(R Z6612 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4716 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1824 36),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2792,(R (R (R Z6803 u24 24) u88 88) u116 116),Z2792,Z2792⟩,⟨Z3540,(R Z7794 u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,(R Z4795 u112 112),Z964,Z964⟩,⟨Z1911,(R Z5734 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6846,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3845,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R Z5009 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2131,(R (R Z6114 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u63 Z3023 63),(R Z7140 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z470,Z4186,Z470,Z470⟩,⟨Z1438,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1438,Z1438⟩,⟨(R u110 Z2380 110),(R (R Z6395 u24 24) u88 88),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u110 Z3217 110),Z7437,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5513 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,(R Z7647 u44 44),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z991 u24 24),Z4880,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2001,(R Z5847 u112 112),Z2001,Z2001⟩,⟨(R Z2906 u116 116),(R (R Z6915 u70 70) u82 82),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3878,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1274,(R Z5084 u112 112),Z1274,Z1274⟩,⟨(R u110 Z2167 110),(R Z6186 u82 82),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3071,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),Z4247,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,(R Z5294 u112 112),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6535,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4456 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5531 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6748 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3455,(R Z7702 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1053,(R Z4929 u76 76),Z1053,Z1053⟩,⟨(R u36 Z2037 36),(R Z5964 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),(R Z6992 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,(R (R Z3994 u26 26) u90 90),Z366,Z366⟩,⟨Z1362,Z5135,Z1362,Z1362⟩,⟨(R Z2211 u44 44),Z6244,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3120,(R (R Z7243 u44 44) u82 82),Z3120,Z3120⟩⟩,⟨⟨(R Z590 u44 44),Z4296,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,Z5341,Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6576,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7526 u24 24) u44 44) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4638,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1785,(R (R Z5569 u26 26) u90 90),Z1785,Z1785⟩,⟨(R Z2774 u38 38),Z6786,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3501,(R Z7754 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3769,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1085,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1085,Z1085⟩,⟨Z2086,(R Z6063 u70 70),Z2086,Z2086⟩,⟨(R Z2990 u26 26),(R (R Z7085 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4106 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z5197,Z1394,Z1394⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6366 u24 24) u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7340 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4377 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1541,Z5415,Z1541,Z1541⟩,⟨(R u49 Z2547 49),Z6631,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R (R (R Z7549 u24 24) u88 88) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z885 u26 26),Z4726,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1831 36),Z5587,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u102 Z2796 102),Z6820,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3559,(R Z7825 u44 44),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z4814 u26 26) u90 90),Z969,Z969⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5748 u112 112),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2855,(R Z6853 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1174,(R Z5041 u76 76),Z1174,Z1174⟩,⟨Z2136,Z6139,Z2136,Z2136⟩,⟨(R u63 Z3036 63),(R Z7158 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4198 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1445 u76 76),Z5236,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u110 Z2384 110),Z6411,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3221,(R Z7458 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4412 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5517 u26 26) u90 90) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6720 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,(R Z7657 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4898 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2010,Z5852,Z2010,Z2010⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R (R Z6947 u24 24) u70 70) u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R (R Z5103 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,(R Z6199 u82 82),Z2171,Z2171⟩,⟨(R Z3092 u44 44),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4258 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R (R Z5313 u26 26) u90 90),Z1482,Z1482⟩,⟨(R Z2478 u46 46),Z6543,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3251 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4484,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5537 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6754 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,Z7716,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R Z4936 u76 76),Z1064,Z1064⟩,⟨(R u36 Z2047 36),Z5992,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2955 113),(R (R Z7006 u70 70) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4006,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨Z2218,(R Z6276 u44 44),Z2218,Z2218⟩,⟨Z3124,(R Z7255 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4310,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5360,Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6595,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),(R (R Z7531 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4660 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),(R (R Z5574 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2779 u38 38),(R (R Z6794 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3510,(R Z7762 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3810,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1095,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z1095,Z1095⟩,⟨Z2096,(R Z6071 u70 70),Z2096,Z2096⟩,⟨Z3002,(R (R (R Z7090 u24 24) u44 44) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R Z5204 u112 112),Z1402,Z1402⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z6372 u24 24) u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3188,(R Z7378 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z679,(R (R Z4389 u26 26) u90 90),Z679,Z679⟩,⟨(R Z1548 u90 90),(R (R Z5424 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2551 49),(R Z6643 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,(R (R Z7555 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4747 u76 76) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5606,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2806,(R Z6826 u116 116),Z2806,Z2806⟩,⟨Z3575,(R Z7841 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R (R Z4820 u26 26) u90 90),Z974,Z974⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5819 u112 112),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2871,(R (R Z6875 u44 44) u116 116),Z2871,Z2871⟩⟩,⟨⟨Z261,Z3864,Z261,Z261⟩,⟨(R Z1180 u88 88),(R Z5054 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,Z6163,Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R Z7166 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4206,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1455,Z5245,Z1455,Z1455⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z6431 u44 44),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u63 Z3232 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4416 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),(R (R Z5521 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2657 36),(R Z6729 u70 70),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3420,Z7688,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4905 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2024,(R Z5865 u112 112),Z2024,Z2024⟩,⟨(R u49 Z2920 49),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R (R Z5109 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2176,(R Z6211 u82 82),Z2176,Z2176⟩,⟨Z3101,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z562 u76 76),Z4264,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,(R (R Z5332 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u49 Z2518 49),(R Z6551 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7517 u24 24) u44 44) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4510,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),(R (R Z5541 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6762 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R Z7726 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1072,(R Z4944 u76 76),Z1072,Z1072⟩,⟨(R Z2054 u38 38),(R Z6012 u44 44),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2965,(R (R Z7034 u70 70) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z397,Z4046,Z397,Z397⟩,⟨Z1376,Z5177,Z1376,Z1376⟩,⟨Z2229,Z6312,Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z7276 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4315 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,Z5371,Z1520,Z1520⟩,⟨(R u113 Z2539 113),Z6604,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3274 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z811,(R Z4696 u112 112),Z811,Z811⟩,⟨Z1817,(R (R Z5579 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u102 Z2787 102),(R (R Z6798 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3524,(R Z7777 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3823,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4980 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2109,(R Z6080 u70 70),Z2109,Z2109⟩,⟨Z3012,(R Z7102 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4135 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R (R Z5208 u26 26) u90 90),Z1412,Z1412⟩,⟨(R Z2319 u46 46),(R (R Z6378 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3201 u46 46),(R (R Z7401 u24 24) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4395 u26 26) u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1552 u90 90),(R (R Z5429 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6663 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3326,(R (R (R Z7560 u24 24) u44 44) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z940,(R (R Z4770 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1893 u38 38),Z5650,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6834 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4782,Z951,Z951⟩,⟨(R u102 Z1901 102),(R Z5728 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2840 127),Z6842,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R Z5004 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2122,(R Z6100 u70 70),Z2122,Z2122⟩,⟨(R Z3017 u90 90),Z7130,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,⟨Z1425,(R (R Z5228 u26 26) u90 90),Z1425,Z1425⟩,⟨Z2340,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2340,Z2340⟩,⟨(R u110 Z3213 110),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4405 u26 26) u90 90) u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5493,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6684 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,(R Z7638 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R (R Z4825 u26 26) u90 90),Z985,Z985⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5838,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R Z2885 u24 24),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z273 u38 38),Z3875,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1259 u26 26),Z5072,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2164,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2164,Z2164⟩,⟨(R u127 Z3062 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4240 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,Z5267,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6503,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4422,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1659,Z1659⟩,⟨(R u36 Z2667 36),Z6742,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3439,Z7695,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z88,Z88⟩,⟨Z1048,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1048,Z1048⟩,⟨Z2030,Z5959,Z2030,Z2030⟩,⟨(R u49 Z2932 49),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3982,Z349,Z349⟩,⟨Z1351,(R (R Z5114 u26 26) u90 90),Z1351,Z1351⟩,⟨(R u110 Z2181 110),(R Z6227 u82 82),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3116,(R (R Z7235 u82 82) u116 116),Z3116,Z3116⟩⟩,⟨⟨Z586,Z4284,Z586,Z586⟩,⟨Z1499,(R (R Z5337 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z6568,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4550,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1770 36),(R (R Z5565 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2755,Z6782,Z2755,Z2755⟩,⟨Z3496,(R Z7743 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3763,Z152,Z152⟩,⟨Z1082,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1082,Z1082⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R (R Z6046 u24 24) u70 70) u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2979,(R (R Z7068 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z406,(R (R (R Z4067 u26 26) u76 76) u90 90),Z406,Z406⟩,⟨Z1390,Z5193,Z1390,Z1390⟩,⟨Z2240,(R (R Z6362 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4372 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1535,(R Z5412 u112 112),Z1535,Z1535⟩,⟨(R u49 Z2544 49),(R Z6619 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4718 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1825 36),(R (R Z5584 u26 26) u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u102 Z2793 102),(R (R Z6804 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3542,(R (R Z7809 u44 44) u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,Z4798,Z965,Z965⟩,⟨Z1913,Z5737,Z1913,Z1913⟩,⟨(R u127 Z2849 127),Z6847,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5010 u76 76),Z1167,Z1167⟩,⟨Z2133,(R (R Z6116 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u63 Z3024 63),(R Z7142 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z472,Z4190,Z472,Z472⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5232 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u110 Z2381 110),(R (R Z6396 u24 24) u88 88),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3218,Z7442,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4409 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,(R (R Z5514 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z6716 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,(R Z7649 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z993 u24 24),(R Z4885 u112 112),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2002,(R Z5848 u112 112),Z2002,Z2002⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z6918 u24 24) u70 70) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,Z5085,Z1277,Z1277⟩,⟨(R u110 Z2168 110),(R Z6191 u82 82),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3075,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z524 15),Z4250,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1479,Z5295,Z1479,Z1479⟩,⟨(R (R Z2475 u44 44) u46 46),Z6536,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3248 127),(R (R (R Z7507 u24 24) u44 44) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4458,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5534 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6749 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3456,Z7703,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1057,(R Z4930 u76 76),Z1057,Z1057⟩,⟨Z2038,Z5968,Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R (R Z6996 u44 44) u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z3995 u26 26) u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨(R Z2212 u44 44),Z6248,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3121 u116 116),(R Z7248 u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4298 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,(R Z5348 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6580,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7528 u24 24) u88 88) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1791,(R (R Z5570 u26 26) u90 90),Z1791,Z1791⟩,⟨(R Z2776 u38 38),(R Z6788 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3503,(R Z7756 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3773,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1086,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1086,Z1086⟩,⟨Z2089,(R Z6064 u70 70),Z2089,Z2089⟩,⟨Z2992,(R (R Z7086 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4108 u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1399,Z5200,Z1399,Z1399⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6368 u24 24) u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3175,Z7356,Z3175,Z3175⟩⟩,⟨⟨Z669,(R (R Z4378 u26 26) u90 90),Z669,Z669⟩,⟨Z1542,(R (R Z5418 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u49 Z2548 49),Z6632,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R (R Z7550 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z886 u26 26),(R Z4733 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1834 36),Z5601,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2798 102),Z6821,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3560,(R Z7826 u44 44),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z4815 u26 26) u90 90),Z970,Z970⟩,⟨(R u102 Z1953 102),(R Z5749 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2859,Z6854,Z2859,Z2859⟩⟩,⟨⟨(R Z244 u70 70),Z3860,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1176 u88 88),(R (R Z5047 u76 76) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z6143,Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R Z7160 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,(R (R Z4199 u26 26) u90 90),Z492,Z492⟩,⟨(R (R Z1446 u76 76) u90 90),Z5239,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6412,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u110 Z3222 110),(R Z7469 u44 44),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4413 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),(R (R Z5518 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2645 u116 116),(R Z6721 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3412,(R Z7668 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4900 u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2015,(R Z5853 u112 112),Z2015,Z2015⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R (R Z6948 u24 24) u70 70) u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R (R Z5104 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u110 Z2173 110),(R Z6200 u82 82),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R Z3094 u44 44),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4259 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,(R (R Z5327 u26 26) u90 90),Z1483,Z1483⟩,⟨(R Z2479 u44 44),Z6544,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4498 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6755 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3463,Z7717,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1069,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1069,Z1069⟩,⟨(R u36 Z2048 36),Z5996,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2956 113),(R (R Z7017 u44 44) u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4018,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1370,Z5147,Z1370,Z1370⟩,⟨Z2219,Z6292,Z2219,Z2219⟩,⟨(R u63 Z3127 63),(R (R Z7260 u44 44) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4312,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,Z5365,Z1514,Z1514⟩,⟨(R u113 Z2536 113),Z6596,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4678 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),(R (R Z5575 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2781,(R (R Z6795 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3517,(R Z7766 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3813,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1096,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1096,Z1096⟩,⟨Z2104,(R Z6075 u70 70),Z2104,Z2104⟩,⟨Z3003,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z5205,Z1403,Z1403⟩,⟨Z2295,(R (R Z6374 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3195,Z7387,Z3195,Z3195⟩⟩,⟨⟨Z688,(R (R Z4390 u26 26) u90 90),Z688,Z688⟩,⟨(R Z1549 u90 90),(R (R Z5426 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),Z6647,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,(R (R Z7556 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z917,(R (R Z4754 u26 26) u90 90),Z917,Z917⟩,⟨Z1871,Z5637,Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6827,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,(R (R Z7846 u44 44) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,(R (R Z4821 u26 26) u90 90),Z978,Z978⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5820,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2880,(R Z6876 u44 44),Z2880,Z2880⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨Z1181,Z5057,Z1181,Z1181⟩,⟨(R (R Z2158 u44 44) u46 46),Z6164,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3051 127),(R Z7171 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4208,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1456,Z5260,Z1456,Z1456⟩,⟨Z2401,(R Z6439 u116 116),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4417 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1654 u88 88),(R (R Z5524 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2658,(R (R Z6734 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3432,Z7690,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1023,Z1023⟩,⟨Z2025,(R Z5869 u112 112),Z2025,Z2025⟩,⟨(R u49 Z2921 49),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3907,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,(R (R Z5110 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2177,(R Z6212 u82 82),Z2177,Z2177⟩,⟨Z3107,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3107,Z3107⟩⟩,⟨⟨Z567,Z4266,Z567,Z567⟩,⟨Z1494,(R (R Z5333 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R Z6552 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7519 u24 24) u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4522,Z758,Z758⟩,⟨(R u102 Z1755 102),(R (R Z5559 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2739 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3489,Z7734,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1074,(R (R Z4948 u76 76) u112 112),Z1074,Z1074⟩,⟨(R u102 Z2059 102),(R Z6019 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2968,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4056 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1381,(R Z5179 u112 112),Z1381,Z1381⟩,⟨Z2230,Z6344,Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4316 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1528,(R Z5393 u112 112),Z1528,Z1528⟩,⟨(R u113 Z2540 113),Z6607,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4706,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1819 36),(R (R Z5580 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u102 Z2789 102),(R (R Z6799 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3525,(R Z7779 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3826,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z4984 u76 76),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2110,(R (R Z6083 u44 44) u70 70),Z2110,Z2110⟩,⟨(R Z3013 u90 90),Z7121,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4136 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5222 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u110 Z2326 110),(R (R Z6380 u24 24) u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u110 Z3209 110),(R (R Z7402 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z703,(R (R Z4396 u26 26) u90 90),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5430 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6667,Z2594,Z2594⟩,⟨Z3327,(R (R (R Z7564 u24 24) u88 88) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z941,Z4776,Z941,Z941⟩,⟨(R Z1894 u38 38),(R Z5659 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6836 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32714 ok32714)
