import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34001 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 127550328799268) (lf 90117)) (node (lf 8486285992611741450374) (lf 927847087293972544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159879) (lf 7896071247040891846696) (lf 7047159879) (lf 7047159879)) (node (lf 13429734148749317144620) (lf 127553281785876) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743115) (lf 3539287) (lf 1044938474622779440) (lf 95117487743115)) (node (lf 130303739125901) (lf 8855193839290336739344) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076883) (lf 8855301942174068244526) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 118759604551736) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 819744752043212816) (lf 9002956965054864048184) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 819740897712504856) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 8855392024062220468288) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 846753699786424332) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 846764701413179532) (lf 927836092177694764) (lf 118753430536272) (lf 846764701413179532)) (node (lf 106115557187741) (lf 9297915703657241051164) (lf 106115557187741) (lf 106115557187741)) (node (lf 6778560549) (lf 12818186276) (lf 6778560549) (lf 6778560549)) (node (lf 974959) (lf 7453331363877431509012) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3522863) (lf 801731998506172454) (lf 1204363)) (node (lf 12349415590) (lf 981901277938794580) (lf 12349415590) (lf 12349415590)) (node (lf 14698537163) (lf 100067101294636) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 15570108452) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3342691) (lf 127550328799280) (lf 1171471)) (node (lf 855780147877691534) (lf 7822203192758487072784) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 116560715481146) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 13153992772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 107214061027352) (lf 1098981670956695612) (lf 12282159239)) (node (lf 66524279136281) (lf 954857684640038936) (lf 66524279136281) (lf 66524279136281)) (node (lf 137453651968154) (lf 9150548944137946316878) (lf 137453651968154) (lf 137453651968154)) (node (lf 9445854497302006923448) (lf 828739301008605196) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269903) (lf 963877534318641198) (lf 1269903) (lf 1269903)) (node (lf 516155) (lf 9150404801462079504412) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 909834883244310596) (lf 15638257831) (lf 15638257831)) (node (lf 8658067577) (lf 7969939277134040809492) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 107762072780933) (lf 3506497) (lf 6936777505910978658346) (lf 107762072780933)) (node (lf 129205167038635) (lf 1135026965952036954) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 7084387488397454164012) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 108863060230186) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035244966473436872716) (lf 3277173) (lf 828760193340211250) (lf 10035244966473436872716)) (node (lf 26941055115281) (lf 7822239221555506102288) (lf 26941055115281) (lf 26941055115281)) (node (lf 972894631594852500) (lf 119860995244116) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147507) (lf 115462277578826) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550643867) (lf 136352529055768) (lf 945863680062013508) (lf 12550643867)) (node (lf 32439015923739) (lf 14630469656) (lf 32439015923739) (lf 32439015923739)) (node (lf 17181638816) (lf 9298140915524447191126) (lf 17181638816) (lf 17181638816)) (node (lf 9298289549712696230074) (lf 8560181039900245147660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12953329809) (lf 16107044899) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231151800) (lf 9298275991627431346204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915945) (lf 127550328922204) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162371) (lf 1044928579017981988) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3440975) (lf 846777889042399280) (lf 9597722763)) (node (lf 33538124898317) (lf 6198808649475800924176) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222141603906) (lf 105564793733166) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 14496235568) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422740499) (lf 3441023) (lf 7748515317645549535288) (lf 3422740499)) (node (lf 133603213598867) (lf 8043708236831480463376) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 9298023804341949300790) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 134154915053656) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85835946946058649289785356) (lf 1080953531236483100) (lf 8560262136579375169606) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 981897974504865816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 16375513183) (lf 1990891) (lf 1990891)) (node (lf 141304224719037) (lf 846758097833033748) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348923200854310916) (lf 981884785264377910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 100066832859176) (lf 15369543813) (lf 15369543813)) (node (lf 7449960523) (lf 127552744914956) (lf 7449960523) (lf 7449960523)) (node (lf 3326229) (lf 101160438923300) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 127550328897572) (lf 155655)) (node (lf 26940786663461) (lf 981890282822516800) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047159889) (lf 7822347321140702724136) (lf 7047159889) (lf 7047159889)) (node (lf 139104396091627) (lf 11408850980) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988683) (lf 3490139) (lf 945863679390810160) (lf 11610988683)) (node (lf 129753983303820) (lf 94567664025616) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995625029) (lf 8855392014166615818286) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 134152767569976) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 864780748316999696) (lf 1098979471933538360) (lf 85771907383428)) (node (lf 135801968320663) (lf 11274616856) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 8855401031261475225664) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283577) (lf 1044912086343516172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221207) (lf 981879287706239020) (lf 127550328897616) (lf 221207)) (node (lf 139100906021021) (lf 7822194192156302082076) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 882798991828877354) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 7748515297854340235284) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3359031) (lf 972868784883367974) (lf 1597587)) (node (lf 127555698237606) (lf 1135023665269669972) (lf 127555698237606) (lf 127555698237606)) (node (lf 8634058124478159274122) (lf 116559775957036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 101166210285606) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3260781) (lf 115454895603760) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9297942718657935556624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 113262583201856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 127556503011396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092846101) (lf 107214597963800) (lf 8707908141265799938108) (lf 48932092846101)) (node (lf 66524279021593) (lf 819750793317302296) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 9298140911126400680014) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 972854491231944716) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564815) (lf 12215148598) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 9297996768450533867548) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1044942872669577284) (lf 16577781927) (lf 16577781927)) (node (lf 8658034753) (lf 1062930883168403476) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 7231970447087142141994) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 702640708586242064) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 113813078204559) (lf 9150449846254446313516) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 11409260586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10035389090458612408334) (lf 3375481) (lf 97862709542962) (lf 10035389090458612408334)) (node (lf 62125695672337) (lf 9297978747454954586128) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070629994644) (lf 131955757547606) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130803) (lf 14093533264) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 13087506460) (lf 1044942872669552708) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 864791188308672536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 778276) (lf 942181) (lf 942181)) (node (lf 70926889558125) (lf 1044912086343876620) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 303139) (lf 16644333688) (lf 303139) (lf 303139)) (node (lf 565315) (lf 6862963506918730334248) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 9395535884) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178765) (lf 101158828245028) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624270987) (lf 3162451) (lf 972878680487821360) (lf 13624270987)) (node (lf 26941055082509) (lf 6715317483540607893520) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410953392339) (lf 131953073193006) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507124990184) (lf 16375513136) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013707411) (lf 10939293720) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 1089973376418857106) (lf 8855391997673941401616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108004270018969750) (lf 8855301948771138011194) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66528305946681) (lf 129757942218856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86322065875085) (lf 11275624488) (lf 972888576092667978) (lf 86322065875085)) (node (lf 35738222026781) (lf 981901273039798296) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 846753702135431180) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131196) (lf 972858889278455828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628540203047) (lf 1135014320695902262) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912925767) (lf 116559507521576) (lf 6912925767) (lf 6912925767)) (node (lf 16846266603) (lf 91269397528596) (lf 16846266603) (lf 16846266603)) (node (lf 3473689) (lf 1044938474622779428) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1099008059235991588) (lf 1138821)) (node (lf 57727649128487) (lf 1135012670153392192) (lf 57727649128487) (lf 57727649128487)) (node (lf 1477237858288402500) (lf 9150548923247225389096) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 15906726061) (lf 12616957988) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 3293533) (lf 1098986069003108400) (lf 95118293082253)) (node (lf 26941189349415) (lf 7822194185559232315408) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 9150666020136072118318) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 12617121852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 963877532305375248) (lf 882808887232200764) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 954855485616750616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694859) (lf 9298276011418640646208) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956185305) (lf 747674509326467084) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 188431) (lf 1135001675037114412) (lf 1099005860212703312) (lf 188431)) (node (lf 139100905906333) (lf 100066027552796) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 111057050353712) (lf 1892455) (lf 1892455)) (node (lf 2056439) (lf 7748524305053594992660) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 828755793683021866) (lf 2483134469)) (node (lf 58827026571307) (lf 1080981571400237142) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906414733) (lf 138550008840236) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 11140726822) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3375473) (lf 1098997064119550000) (lf 11745222795)) (node (lf 62125695688749) (lf 113259361976336) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319301) (lf 131954281152576) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 13288210502) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028833030774806) (lf 107215269134360) (lf 8560181070686570725444) (lf 10330573028833030774806)) (node (lf 136902151184553) (lf 1080959575597105176) (lf 136902151184553) (lf 136902151184553)) (node (lf 1567320846287716380) (lf 8043744303011894837332) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599019) (lf 801717704855011340) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830097) (lf 13087801408) (lf 2214830097) (lf 2214830097)) (node (lf 35738222010417) (lf 9298023790048298139676) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121032807) (lf 945866978798223434) (lf 8121032807) (lf 8121032807)) (node (lf 2105597) (lf 91264834125860) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355901063) (lf 3375433) (lf 909820588586516522) (lf 13355901063)) (node (lf 1417261) (lf 9663873040) (lf 1417261) (lf 1417261)) (node (lf 130855776862350) (lf 8855392013067104190508) (lf 130855776862350) (lf 130855776862350)) (node (lf 62129722499121) (lf 11945787440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731948684) (lf 3539321) (lf 7453331383668640809016) (lf 9731948684)) (node (lf 62126769446929) (lf 7822284257551779889168) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151126) (lf 136355548954736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 15838576720) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 864780749122306076) (lf 9003056050843736145988) (lf 1286173)) (node (lf 138001394393267) (lf 1135007169977434136) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 778320) (lf 1925349) (lf 1925349)) (node (lf 68726792364093) (lf 846758097832935444) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368227) (lf 837769597188259894) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8855211866882985787432) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425576) (lf 101164465455116) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326221) (lf 115454224236580) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155085) (lf 3342675) (lf 1098979471933243440) (lf 1155085)) (node (lf 59926672416781) (lf 8043483056850111528976) (lf 59926672416781) (lf 59926672416781)) (node (lf 133605361377491) (lf 7600878309163263246382) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 11946131506) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 945857082321141816) (lf 12013756563)) (node (lf 30239992635415) (lf 8855401004873196158992) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 9298239979323086733370) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 666609713886167052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638229) (lf 1134999476013858856) (lf 945866978596896842) (lf 103914654638229)) (node (lf 68723570860061) (lf 1117010363385823256) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 945832893937762316) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609204256956) (lf 1098959680723877908) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 96218610196615) (lf 954870335869190202) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177349128326) (lf 136350717116456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)) (node (lf 3391773) (lf 1044942872669356068) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 846767993437683750) (lf 1138823)) (node (lf 57728185999397) (lf 981897981551394894) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175256455500754599946) (lf 7084333445201925619756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 655396) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246853) (lf 3162467) (lf 111056043720752) (lf 10537246853)) (node (lf 96218744414351) (lf 95667175669776) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 117659958689846) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187077582389332) (lf 127555966140476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838675991) (lf 1134996725959720976) (lf 972880879511273532) (lf 5838675991)) (node (lf 35737953558553) (lf 1134999473395925016) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855771) (lf 9150539936938691559502) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 765688907835981836) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319063) (lf 878301994572759086) (lf 9003074072938827055186) (lf 1319063)) (node (lf 9298023808194401632412) (lf 131951865233436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663)) (node (lf 2023615) (lf 81370035126292) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 945849385739485226) (lf 4630814725)) (node (lf 102816082665643) (lf 1080983768276009050) (lf 102816082665643) (lf 102816082665643)) (node (lf 129755929673868) (lf 7896026213243641315372) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 97867943788586) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3506545) (lf 1062977062656868400) (lf 13892968591)) (node (lf 35737416622097) (lf 131951059927056) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307415701) (lf 117661569302606) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117027414004498644) (lf 127556637229126) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107144219) (lf 117658683621400) (lf 972885277557784644) (lf 6107144219)) (node (lf 1116998273120780456) (lf 12885426200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 9150666041026793046100) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 8707691942095406694412) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362346513) (lf 14362632278) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268019740704) (lf 8855392004271011168284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032745) (lf 115455097012306) (lf 8121032745) (lf 8121032745)) (node (lf 17249018049) (lf 882798990016725028) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033271307) (lf 3244363) (lf 828760191729549360) (lf 5033271307)) (node (lf 59926672416811) (lf 954842291477086224) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434513) (lf 9298140892434703007788) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 13288128560) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1204243) (lf 3539325) (lf 8707709980683172020280) (lf 1204243)) (node (lf 11289920815357025861650) (lf 9150449830861283524624) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748119) (lf 7822284278442500816950) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 134154512400466) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 963859940924637212) (lf 108857825820742) (lf 33537050976269)) (node (lf 138001260109995) (lf 1116998268757737496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 753727) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 81370034765844) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773096719422698307588) (lf 927848737836482614) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 7084333443002902364200) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 111060070252556) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 846774590507466788) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9887652997286160605194) (lf 3408215) (lf 103359462211632) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 92368640737296) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929188018558074372242) (lf 9297978763947629002798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332435) (lf 108863999754296) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 783715955024183312) (lf 1062950674377605176) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9150666003643397701648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 8043708263219759530048) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554793) (lf 8707529812508821061644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720662262378037388) (lf 819749701120606252) (lf 115454895603792) (lf 720662262378037388)) (node (lf 68723570745373) (lf 7084306414808068325404) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 945837291984273428) (lf 7315693637) (lf 7315693637)) (node (lf 1056863) (lf 7748461254658811691028) (lf 1056863) (lf 1056863))) (node (node (lf 100617059360903) (lf 1080966176089964602) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973270597) (lf 9150404808059149271080) (lf 5973270597) (lf 5973270597)) (node (lf 1941613) (lf 111060607123476) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 111056043720740) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 129749620490276) (lf 155653)) (node (lf 8486322021408760414342) (lf 927848738507571264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352517) (lf 8855301938875533361192) (lf 5973352517) (lf 5973352517)) (node (lf 13429788193594314407980) (lf 129752305074196) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940491) (lf 3359067) (lf 1062952873400696880) (lf 9731940491)) (node (lf 130304812884109) (lf 9150341744470226436112) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972369477) (lf 9150449847353957941294) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 12348784696) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046451145187332) (lf 878301992559493136) (lf 8560262128882793775160) (lf 10182981046451145187332)) (node (lf 135802102669479) (lf 864776894657298456) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 9150539929242110165056) (lf 14564384981) (lf 14564384981)) (node (lf 136905775325369) (lf 76971182948364) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270359) (lf 954857689941966892) (lf 1044953867785797712) (lf 270359)) (node (lf 139101174472891) (lf 6420241642551826022428) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906709733) (lf 105015977410596) (lf 15906709733) (lf 15906709733)) (node (lf 974943) (lf 846758099175309332) (lf 974943) (lf 974943)))) (node (node (node (lf 1335435) (lf 3162419) (lf 828753596270444582) (lf 1335435)) (node (lf 127555698237606) (lf 981901280086278228) (lf 127555698237606) (lf 127555698237606)) (node (lf 15772278987) (lf 102266124582956) (lf 15772278987) (lf 15772278987)) (node (lf 16980484269) (lf 15838576676) (lf 16980484269) (lf 16980484269))) (node (node (lf 3154255887) (lf 3211625) (lf 129749620490288) (lf 3154255887)) (node (lf 1071961176664260774) (lf 7895990169053459496976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 131953878499386) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 115461874925636) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642887) (lf 1335320) (lf 7969939299124273365052) (lf 14429642887)) (node (lf 35737953443865) (lf 1080958476085461016) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126020317460381850) (lf 9298122896727891165262) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445854496202495295672) (lf 846753699786522636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1564827) (lf 1116988376039227438) (lf 1564827) (lf 1564827)) (node (lf 516151) (lf 7084387479601361141788) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 8658067569) (lf 945837291782946836) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 6936804527508742930474) (lf 2617368583)) (node (lf 129205167055019) (lf 1117024659922944112) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 9297996777246626889772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 111062083518506) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728588) (lf 3309941) (lf 7748461271151486107698) (lf 10035389081661512728588)) (node (lf 62125695672361) (lf 7896026197850478526480) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098997070630109332) (lf 131955623329876) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147479) (lf 13556744266) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 138551552344088) (lf 9002956971651933814852) (lf 14698127515)) (node (lf 67623924949035) (lf 16107044888) (lf 67623924949035) (lf 67623924949035)) (node (lf 2097312) (lf 9150666044325327929434) (lf 2097312) (lf 2097312)) (node (lf 2072701) (lf 945832893065330700) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 16107462768) (lf 1319057) (lf 1319057)) (node (lf 9445602264933595545760) (lf 6420241649148895789096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803301) (lf 1062977062656868447) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 1062942977795899428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 3457359) (lf 882806686598234160) (lf 11476770955)) (node (lf 59927477723179) (lf 6346382602065745772560) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 113261375242286) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 753712) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570453523) (lf 3473791) (lf 7969876246530466807864) (lf 5570453523)) (node (lf 837769598262853778) (lf 9150512881256066826256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108004270019068102) (lf 7896134305132256542774) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 70926621122617) (lf 15570108508) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127537679366701088780) (lf 1135014318951071772) (lf 1062958370959097926) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 1117005965339246616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 666609717040283660) (lf 1925315) (lf 1925315)) (node (lf 141304224653501) (lf 882786895388868628) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368103) (lf 981891933365026870) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 102265856147496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255266891) (lf 129751768203276) (lf 8255266891) (lf 8255266891)) (node (lf 3375385) (lf 1062950674377408548) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 129749620588580) (lf 155659)) (node (lf 31338833174565) (lf 1080969474624847936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477229061658427460) (lf 7896161319033439420456) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175177963) (lf 393252) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720901) (lf 3178845) (lf 972885277557686320) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 6715389541134645952528) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045651) (lf 9150539919346505515054) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 107764756545596) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 878307490117713936) (lf 8707908139066776682552) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 819747494782369816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221012) (lf 9150548936441364922432) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905641238745) (lf 1062926485121433612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 221199) (lf 1080958479508570156) (lf 129749620588624) (lf 221199)) (node (lf 106115557073053) (lf 9297933718055750565916) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906676933) (lf 1044928579018416170) (lf 15906676933) (lf 15906676933)) (node (lf 2105591) (lf 7969876226739257507860) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 91265639776294) (lf 7158066364012550996100)) (node (lf 15570763945) (lf 1135023667417153620) (lf 15570763945) (lf 15570763945)) (node (lf 15906463941) (lf 117659287601196) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 107763280150566) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3309933) (lf 1098993765584617520) (lf 9731956871)) (node (lf 26941189365801) (lf 100065222246416) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307530437) (lf 116561118134336) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028069) (lf 129755526299716) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573015638421454868) (lf 102265520603160) (lf 891820483728162884) (lf 10330573015638421454868)) (node (lf 106115288719529) (lf 864786790262095896) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718556701) (lf 9150666037728258162766) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332411) (lf 76971988353036) (lf 8255332411) (lf 8255332411))) (node (node (lf 855771900466610318) (lf 13087719478) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1564855) (lf 7822284264148849655836) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 972886377539240006) (lf 15503777959) (lf 15503777959)) (node (lf 8657969217) (lf 8707908119275567382548) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 846770193803214890) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 756683904919994384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130855776895174) (lf 9298023798844391161900) (lf 130855776895174) (lf 130855776895174)) (node (lf 70926084186217) (lf 127554758180906) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035389090458612408332) (lf 3424633) (lf 1044932977064804402) (lf 10035389090458612408332)) (node (lf 35737416572945) (lf 7084387473004291375120) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 14496235600) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 1062957271447470148) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 954863182198259736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942187) (lf 13154115652) (lf 942187) (lf 942187)) (node (lf 68727329366109) (lf 1062926485121794060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 319523) (lf 16644595832) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7084324435803647606824) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 93467883945996) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 103358119936036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476885643) (lf 3227987) (lf 101161244229680) (lf 11476885643)) (node (lf 59926672416805) (lf 6862891436130552741904) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605092925651) (lf 136351119769646) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663541484) (lf 101167015591986) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161191059) (lf 1335363) (lf 891813886658396216) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9150539902853831098384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108003719927611542) (lf 9150449853951027707962) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66527500640313) (lf 134155988795496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386186389) (lf 13087604776) (lf 1044946171204337738) (lf 103914386186389)) (node (lf 68723839311931) (lf 1117009263874179096) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 882782499154460684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975676) (lf 81370034864148) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88859811084653856798556166) (lf 864793393975787578) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 117659019165736) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 93468420816916) (lf 15906726091) (lf 15906726091)) (node (lf 3490073) (lf 1062952873400696868) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 765703199339659302) (lf 1204357)) (node (lf 57728185999399) (lf 954876383787122766) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 8855419032465845207080) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 13153894436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537279629) (lf 3342685) (lf 108857020432432) (lf 10537279629)) (node (lf 61026049810471) (lf 8855211853688846254096) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 105565330604086) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 115461338054716) (lf 2007157) (lf 2007157))) (node (node (lf 116558702747780) (lf 1080953530431176720) (lf 8560172059089269456956) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 963862685005709336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 7896161339924160348238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 765688905688498188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778263) (lf 11678277678) (lf 1099008059235991632) (lf 778263)) (node (lf 864795044787617948) (lf 102265050841116) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274567) (lf 6375997488) (lf 7047274567) (lf 7047274567)) (node (lf 2056431) (lf 9002902902068126203924) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 846770192460939306) (lf 4630618117)) (node (lf 58827831894059) (lf 1117010368419266646) (lf 58827831894059) (lf 58827831894059)) (node (lf 15839346884) (lf 7084369473998944649260) (lf 15839346884) (lf 15839346884)) (node (lf 16175194343) (lf 127554489745446) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3441009) (lf 127550328897584) (lf 13892706443)) (node (lf 35737416622121) (lf 116557896908816) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 136352327729216) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 115462009143366) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028833030774804) (lf 113260637044760) (lf 9002902928456405270596) (lf 10330573028833030774804)) (node (lf 105565532897448) (lf 1116988373152940056) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492372788973043740) (lf 9150548947436481200212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 6936804511016068513804) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346525) (lf 13825761358) (lf 4362346525) (lf 4362346525)) (node (lf 96716463925156082222497824) (lf 7896134290838605381660) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121032805) (lf 111057050501194) (lf 8121032805) (lf 8121032805)) (node (lf 17249050817) (lf 93461709930532) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 972870983906623530) (lf 13356032135)) (node (lf 26941055131685) (lf 819734300642705424) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071970524325265550) (lf 9150539918246993887276) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129454063665) (lf 12348489776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87970662170764) (lf 3187075) (lf 846777890384609336) (lf 87970662170764)) (node (lf 1466419) (lf 7896071233846752313360) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 138554572243056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 16375513168) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944730714125) (lf 927831143905607708) (lf 9003074065242245660740) (lf 15944730714125)) (node (lf 103916399583387) (lf 954868679756480536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 14093639762) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419772) (lf 882786895388770324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1400995) (lf 878304194132918326) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 9150359772062875484200) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465768) (lf 103363488743436) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375377) (lf 6174408740) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 882808885621522480) (lf 24740957921293)) (node (lf 33538124849165) (lf 9297861653864642740240) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092909203) (lf 7822239238048180518958) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986913395) (lf 134152364916786) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161240211) (lf 756694357259911184) (lf 972878680488017976) (lf 14161240211)) (node (lf 65424633258023) (lf 9150548910053085855760) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603545) (lf 9298276008120105762874) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643491687329514818043960) (lf 6789068428839538032652) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914654638221) (lf 783720904101576748) (lf 9002956974950468698186) (lf 103914654638221)) (node (lf 35738221912093) (lf 1117024657037197336) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 76972190040076) (lf 7047258181) (lf 7047258181)) (node (lf 1056891) (lf 6936804515414115024916) (lf 1056891) (lf 1056891))) (node (node (lf 127005338443943) (lf 963872585778118714) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 138549740404776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 103364025614356) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 1062957271447273508) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 1062940778772693030) (lf 1204359)) (node (lf 57728186064937) (lf 1135020366734786638) (lf 57728186064937) (lf 57728186064937)) (node (lf 12175328513094792527882) (lf 7822203208151649861676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091565) (lf 14093533220) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3228003) (lf 115454224498736) (lf 11610988677)) (node (lf 131403384971431) (lf 6715398548333900709904) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 131953610063926) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936103172250681444) (lf 129754989428796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 103360267681852) (lf 5838921751)) (node (lf 66524816023607) (lf 11543085080) (lf 66524816023607) (lf 66524816023607)) (node (lf 137453652033738) (lf 9298113889528636407886) (lf 137453652033738) (lf 137453652033738)) (node (lf 9445854497302812360888) (lf 7969759128750899150860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319055) (lf 878304193596047406) (lf 1062968266563747928) (lf 1319055)) (node (lf 1135011022429847708) (lf 136349911810076) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040927463) (lf 1044932977064927282) (lf 16040927463) (lf 16040927463)) (node (lf 1958079) (lf 1044916484390387732) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 972870983906361386) (lf 10000375941)) (node (lf 96218878664843) (lf 1080983764853276739) (lf 96218878664843) (lf 96218878664843)) (node (lf 15839297676) (lf 8855256905078282829868) (lf 15839297676) (lf 15839297676)) (node (lf 16040943791) (lf 101166478721066) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 1099005860212703280) (lf 7600842263877932630150)) (node (lf 62126769446959) (lf 136349106503696) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771093) (lf 131955220676686) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 129755660517446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107389979) (lf 117660831105048) (lf 1044942872669454404) (lf 6107389979)) (node (lf 136352328261800) (lf 13825064984) (lf 136352328261800) (lf 136352328261800)) (node (lf 778319) (lf 9298239993616737894484) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 846753701128798220) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805813393) (lf 14362894422) (lf 10805813393) (lf 10805813393)) (node (lf 106115557171361) (lf 9298113862040845713436) (lf 106115557171361) (lf 106115557171361)) (node (lf 108807751488355205487820840) (lf 1044950569250971730) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 2105585) (lf 93463857414180) (lf 2105585) (lf 2105585)))) (node (node (node (lf 5033287691) (lf 3260747) (lf 846774590507466800) (lf 5033287691)) (node (lf 33538124898341) (lf 963849490866044944) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 9150666019036560490540) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 13556596784) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1812111379) (lf 3359103) (lf 9002857885863061717048) (lf 1812111379)) (node (lf 102816619585683) (lf 9298023783451228373008) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 7896071254737473241142) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 14496268376) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 1044943972181082182) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 1135012667535654936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 778332) (lf 1990887) (lf 1990887)) (node (lf 139105067245757) (lf 1062930883167944724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10773348923201055662114) (lf 954870335600754742) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 11953940565910645915652) (lf 7600842277067709333544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 9395896332) (lf 8255283307) (lf 8255283307)) (node (lf 3178773) (lf 97861903990820) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9887652997285959254020) (lf 3424599) (lf 945859281344233520) (lf 9887652997285959254020)) (node (lf 90673421238059478307651596) (lf 7084306408210998558736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8929206032956583854226) (lf 7600923345159537033262) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 111063023042616) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190542357) (lf 878297594512916496) (lf 1098979471933440056) (lf 46731190542357)) (node (lf 101717107957927) (lf 9298239956233342550032) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 9150512907644345892928) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554777) (lf 765688905285795852) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 846764701413228692) (lf 878301994438541356) (lf 1044950569250865232) (lf 846764701413228692)) (node (lf 11658900734477227884572) (lf 7600815248872875294748) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315693605) (lf 1044916484390510612) (lf 7315693605) (lf 7315693605)) (node (lf 1007735) (lf 7969822183543728963604) (lf 1007735) (lf 1007735))) (node (node (lf 127005875364007) (lf 1080971125435793466) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012421) (lf 9297978760649094119464) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930667) (lf 9932767252) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 115454224498724) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 134148203872292) (lf 286725)) (node (lf 8486322024707295297670) (lf 954868685058244672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094341) (lf 9150449844055423057960) (lf 7047094341) (lf 7047094341)) (node (lf 13429788191944845590572) (lf 134150351650836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049483) (lf 3391835) (lf 891820483057057840) (lf 95118293049483)) (node (lf 103365704237196) (lf 9297915697060171284496) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327403610195) (lf 9298023799943902789678) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 837759150552727568) (lf 9002983986652628320312) (lf 117108525670547)) (node (lf 100617327796375) (lf 1116978477548142616) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 9298113881832055013440) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956283625) (lf 972854491231846412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270351) (lf 963864889196724268) (lf 1062968266563715152) (lf 270351)) (node (lf 103916399599773) (lf 94568469331996) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443580645) (lf 129755190755364) (lf 16443580645) (lf 16443580645)) (node (lf 909407) (lf 8560136008302017871892) (lf 909407) (lf 909407)))) (node (node (node (lf 1597579) (lf 3309875) (lf 846767994779959334) (lf 1597579)) (node (lf 15570641062) (lf 1080980471888609364) (lf 15570641062) (lf 15570641062)) (node (lf 15772377291) (lf 105564659515436) (lf 15772377291) (lf 15772377291)) (node (lf 9298240007368016167084) (lf 16375513124) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301739535) (lf 3178861) (lf 134148203872304) (lf 5301739535)) (node (lf 1071961176664260750) (lf 8855220860888101011472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 136351925076026) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 118760409858116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 1597464) (lf 8560262131081817030716) (lf 14429905047)) (node (lf 66524816023593) (lf 1116987273641295896) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 8855419053356566134862) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 76971183046668) (lf 2056315) (lf 2056315))) (node (node (lf 1237135) (lf 1116999921649516590) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 8855274910680699322396) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 972885278027612228) (lf 16040911015) (lf 16040911015)) (node (lf 8658067521) (lf 9002956945263654748180) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 828755795293700138) (lf 4764852231)) (node (lf 129205167022219) (lf 1135039060579942512) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 7822284272944942678060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 11409162282) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750796) (lf 3342709) (lf 8707709977384637136946) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 8855256889685120040976) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 136353669906516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 129755928952906) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 774708756574732316) (lf 8560262135479863541828) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 16643981336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 17181638816) (lf 9396019212) (lf 17181638816) (lf 17181638816)) (node (lf 68727732084845) (lf 972854491232206860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1581217) (lf 16107044931) (lf 1581217) (lf 1581217)) (node (lf 1153027620231151776) (lf 94569274638376) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789388457) (lf 1099005860212703295) (lf 132506789388457) (lf 132506789388457)) (node (lf 3285391) (lf 1098971775351734308) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624254603) (lf 3490127) (lf 909828284765110320) (lf 13624254603)) (node (lf 59926403964941) (lf 6420169578360718196752) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 116559910174766) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 15570108464) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 3506559) (lf 882806688208945208) (lf 10134659219)) (node (lf 1089973376620322978) (lf 9298086833846011674640) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 972895731106496662) (lf 9150539923744552026166) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528306077785) (lf 15838576732) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 774711505823563816) (lf 1098987168514932806) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 1135020364117164056) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 765688908842614796) (lf 1925283) (lf 1925283)) (node (lf 139104664527037) (lf 81369229557780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 105564391079976) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 134149814779916) (lf 7181262891) (lf 7181262891)) (node (lf 3408153) (lf 882808885621522468) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 1062977062656868388) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1116998271643877440) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237858288320580) (lf 8855392010868080934952) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 132507057873069) (lf 11945787428) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743109) (lf 3244381) (lf 107758314094640) (lf 95117487743109)) (node (lf 129754989961356) (lf 7084324422609508073488) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132995624981) (lf 8855401021365870575662) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 108864268189756) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558702747794) (lf 927848735286345744) (lf 9003074058645175894072) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 864783491727163416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 9150666030031676768320) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 1098955282677268492) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 516123) (lf 1116987276527599660) (lf 134148203970640) (lf 516123)) (node (lf 139101174472877) (lf 95667980976156) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547845) (lf 105015708942384) (lf 16443547845) (lf 16443547845)) (node (lf 2105583) (lf 882786896999645204) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1044926379995037734) (lf 1089541)) (node (lf 1400875) (lf 981902379597906006) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 131952938975276) (lf 13624713357) (lf 13624713357)) (node (lf 7449927727) (lf 108862791794726) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 3342701) (lf 118753430536240) (lf 11745239183)) (node (lf 35737416622125) (lf 102264245534736) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771155) (lf 117660629778496) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 134153572876356) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107210772) (lf 107214866432024) (lf 7969885260326791331908) (lf 84628054252200188107210772)) (node (lf 136902151184567) (lf 954858784151683096) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567320846287716436) (lf 9298239990318203011150) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8255135803) (lf 1062926485121531916) (lf 8255135803) (lf 8255135803))) (node (node (lf 1318945) (lf 12483584058) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 8855301932278463594524) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 108858027245638) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 9003074038853966594068) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8560136020396645777450) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 774698303697911824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 113813011087502) (lf 8043708252224643252268) (lf 113813011087502) (lf 113813011087502)) (node (lf 62129722695761) (lf 129753781469226) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87970662170764) (lf 3449251) (lf 1062947375842721842) (lf 87970662170764)) (node (lf 62126769446953) (lf 9297996761853464100880) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106587207) (lf 131956025983066) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 753744) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 837759151358033948) (lf 1098986069003305028) (lf 14698373275)) (node (lf 103916399648939) (lf 1080963973643681816) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 13288333382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 1098955282677628940) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 16912769148) (lf 352291) (lf 352291)) (node (lf 614467) (lf 7822194198753371848744) (lf 614467) (lf 614467)) (node (lf 9150666052579048063144) (lf 9395634188) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260685) (lf 107756703318052) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13624500363) (lf 3277139) (lf 1044936275599491120) (lf 13624500363)) (node (lf 33538393350157) (lf 7084252365015470014480) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211795902611) (lf 138550143057966) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541480) (lf 111062620389426) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013723795) (lf 89619861536784) (lf 8560181064089500958776) (lf 12013723795)) (node (lf 1499191) (lf 9298113855443775946768) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9298023806540972556346) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 134156257230956) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914386186381) (lf 837761900606865448) (lf 1062960569982255178) (lf 103914386186381)) (node (lf 33539064438813) (lf 1135023662652096536) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 891789698409218060) (lf 1876069) (lf 1876069)) (node (lf 1153060609606910140) (lf 1044916484390125588) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88859811120682653817520134) (lf 927843788759089210) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 119858042454056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 9932505108) (lf 15906726059) (lf 15906726059)) (node (lf 3522841) (lf 945863679390810148) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 801731996492890150) (lf 1335429)) (node (lf 31339370061861) (lf 963883580894396494) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829979639883) (lf 9150666016837537234984) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 13288128548) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 3318163) (lf 972886377069330480) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 9150359758868735950864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133264076869) (lf 113261912113206) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 118759872987196) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237015) (lf 1116982327450206224) (lf 891816086486958140) (lf 1237015)) (node (lf 1515577) (lf 1080956277062172696) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 8043735292514105196622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 6789167508031340363788) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86441664369572614215221262) (lf 13087653934) (lf 9002984000946279481426) (lf 86441664369572614215221262)) (node (lf 1135012671898730668) (lf 105563585773596) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047274535) (lf 6376095792) (lf 7047274535) (lf 7047274535)) (node (lf 2056383) (lf 7748542319452104507412) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3326269) (lf 909820588183650346) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13557596300) (lf 7600878308063751618604) (lf 13557596300) (lf 13557596300)) (node (lf 16175194319) (lf 129753513033766) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3457393) (lf 129749620588592) (lf 11745222791)) (node (lf 26941189333009) (lf 117657408552976) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319253) (lf 138551351017536) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863588) (lf 118760544075846) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 113262784528408) (lf 909834883042984004) (lf 1269787)) (node (lf 136352328261814) (lf 1135002771930857496) (lf 136352328261814) (lf 136352328261814)) (node (lf 1567320846287667228) (lf 8855419056655101018196) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16980598971) (lf 828739302619283468) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214797329) (lf 13826023502) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 8043708243428550230044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098345) (lf 1044946171204460618) (lf 8121098345) (lf 8121098345)) (node (lf 17249018097) (lf 828755793682972708) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1138699) (lf 3457353) (lf 93464663031850) (lf 1138699)) (node (lf 33538393350187) (lf 864770297587499024) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583965263) (lf 9298113870836938735660) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 12616958000) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10738606222) (lf 3391869) (lf 7748479288848530505784) (lf 10738606222)) (node (lf 11289920815357227327522) (lf 8043645186436697161744) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748167) (lf 138555109113976) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 14093615186) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 927848736091652124) (lf 945864778902536262) (lf 18143888187405)) (node (lf 138001394393259) (lf 963875879145439256) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 14496235583) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658288700) (lf 81369229459476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 9297933724652820332584) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449384) (lf 107761535320076) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440913) (lf 129749620228132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9887580933094851559428) (lf 3539285) (lf 891816085010481200) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 6346436645261274316816) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056162730178) (lf 7896026214343152943150) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 103366441533496) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 774708755769425936) (lf 101161244426296) (lf 14161436819)) (node (lf 65424633159703) (lf 9298122862643030704144) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 7822347334334842257472) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 6936642381429482881036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386137229) (lf 11544059948) (lf 1098989367538188362) (lf 103914386137229)) (node (lf 68723839311917) (lf 6346436651858344083484) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 1044912086343999500) (lf 7047258149) (lf 7047258149)) (node (lf 1056887) (lf 7231952420594004721684) (lf 1056887) (lf 1056887))) (node (node (lf 100616656707719) (lf 981886984287633466) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 7084369471799921393704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 107762072190996) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 1098986069003108388) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1098969576328527910) (lf 1335431)) (node (lf 10920940896786848227366) (lf 1135020368882270286) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12175328519691862294538) (lf 8855220876281263800364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177901) (lf 14496235556) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611119757) (lf 3260771) (lf 118753162035248) (lf 11611119757)) (node (lf 131403384971407) (lf 7084333429808762830864) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 136351656640566) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936103172250681428) (lf 134153036005436) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159251) (lf 94568939094040) (lf 1044938474622943292) (lf 12282159251)) (node (lf 31339772715033) (lf 819749693805658136) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410617757850) (lf 8043744299713359953998) (lf 120410617757850) (lf 120410617757850)) (node (lf 9445854497302812229816) (lf 8707628891700623392780) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1564833) (lf 927848737299611694) (lf 8707908156658962727000) (lf 1564833)) (node (lf 1135012671898615964) (lf 138548935098396) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16577798375) (lf 101160438980664) (lf 16577798375) (lf 16577798375)) (node (lf 1153058960071049406) (lf 1062930883168305172) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 93464662769706) (lf 13221601413)) (node (lf 129204361732267) (lf 1080983770423492698) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 9150404810258172526636) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 103365502009386) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3178869) (lf 1099008059235991600) (lf 1187857)) (node (lf 62125695688721) (lf 138548129792016) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 136353267253326) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982748884) (lf 134153707094086) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361555) (lf 119859854393368) (lf 1098986069003206724) (lf 10537361555)) (node (lf 1531963) (lf 14227767320) (lf 1531963) (lf 1531963)) (node (lf 2097368) (lf 8855419057754612645974) (lf 2097368) (lf 2097368)) (node (lf 16846250171) (lf 846753701934104588) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329821) (lf 14631067738) (lf 12953329821) (lf 12953329821)) (node (lf 141300197728441) (lf 8043744272225569259548) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803303) (lf 118753631895640) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952513) (lf 945849385739436068) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 5033385995) (lf 3293515) (lf 882803388063301680) (lf 5033385995)) (node (lf 24741897609229) (lf 1080943082922508304) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 9298239971626505338924) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 655408) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3422724115) (lf 3383707) (lf 7305793459875714990136) (lf 3422724115)) (node (lf 133603213631667) (lf 7822347307946563190800) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 8855301946572114755638) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 127557845188696) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 981874339434151964) (lf 1098987168514834502) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 954876376337989656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 15570108511) (lf 1892547) (lf 1892547)) (node (lf 139105067180221) (lf 1098959680723779604) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274378863047984037892) (lf 963870386754863158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674949) (lf 7822203205952626606120) (lf 15369674949) (lf 15369674949)) (node (lf 7315742795) (lf 115458116829196) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 846777889042399268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9887652997286160605188) (lf 3473751) (lf 972880879511109680) (lf 9887652997286160605188)) (node (lf 103915460059277) (lf 7600815242275805528080) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056095482002) (lf 7822284274044454305838) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 12348686392) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187346) (lf 10939924496) (lf 7969939296925250109496) (lf 10182981046451145187346)) (node (lf 101717107957911) (lf 783712100156669976) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 9298086860234290741312) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554745) (lf 76969035464716) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 846764701413228684) (lf 837764099630121004) (lf 1062964968028782672) (lf 846764701413228684)) (node (lf 11658900736126696652828) (lf 7895963154052764991516) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7852564549) (lf 1098959680724000788) (lf 7852564549) (lf 7852564549)) (node (lf 1007727) (lf 828743701471100948) (lf 1007727) (lf 1007727))) (node (node (lf 6715398561535624495238) (lf 1116994973108994106) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352519) (lf 7600923341861002149928) (lf 5973352519) (lf 5973352519)) (node (lf 68727060930605) (lf 115458653700116) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522847) (lf 118753162035236) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 115454895603748) (lf 90119)) (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 7047159877) (lf 9298023796645367906344) (lf 7047159877) (lf 7047159877)) (node (lf 13429788193594314358828) (lf 11140382756) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537246859) (lf 3473755) (lf 107757508788272) (lf 10537246859)) (node (lf 129754989961386) (lf 6420241635954756255760) (lf 129754989961386) (lf 129754989961386)) (node (lf 48933972369429) (lf 9150512897748741242926) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 129754720993336) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 878304191582781456) (lf 1062950674377703480) (lf 117108525670533)) (node (lf 135801968418983) (lf 774711497837576216) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 8043744292016778559552) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 76971988254732) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 778273) (lf 963877534184423468) (lf 1098997064119550032) (lf 778273)) (node (lf 139100906021037) (lf 6715389547731715719196) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241477) (lf 105014769352746) (lf 15638241477) (lf 15638241477)) (node (lf 115457138689183988937637950) (lf 882786896194338836) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3326259) (lf 945847186716491814) (lf 1335443)) (node (lf 127555698237606) (lf 1117009268907638868) (lf 127555698237606) (lf 127555698237606)) (node (lf 14698504331) (lf 113261241024556) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 11140464678) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3244397) (lf 972892974139195440) (lf 5301985295)) (node (lf 1071961176664227982) (lf 9150368766067990708240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 138550948364346) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 13154091076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 963870385950048390) (lf 100066497314840) (lf 8707836083671761879100) (lf 963870385950048390)) (node (lf 66524816023577) (lf 11677319192) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 9150566958536455831630) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 945832893065068556) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564823) (lf 1135014320159031342) (lf 1564823) (lf 1564823)) (node (lf 1581247) (lf 9150422815860589019164) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 107758515617860) (lf 16577781959) (lf 16577781959)) (node (lf 8658034801) (lf 9002983966861419020308) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 8707691958588081111082) (lf 4764917767)) (node (lf 6862972516324592599178) (lf 1135043458626453624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532717255) (lf 8855301941074556616748) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 115460130095146) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 945853783786258482) (lf 82209907429036952849072140)) (node (lf 62126769446957) (lf 9150404794865009737744) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 138552693194836) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 134153975529546) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 10940022812) (lf 9002983993249698086980) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 16912449560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 9932890132) (lf 876645) (lf 876645)) (node (lf 68727732019293) (lf 76971988615180) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1335331) (lf 16107724912) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119008) (lf 6715389554328785485864) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899561) (lf 81373255860236) (lf 136904835899561) (lf 136904835899561)) (node (lf 3318163) (lf 97859890708516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476787339) (lf 3539279) (lf 945857082320945200) (lf 11476787339)) (node (lf 33538393350181) (lf 85771570872336) (lf 33538393350181) (lf 33538393350181)) (node (lf 102158438020456222074355730) (lf 117659421818926) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 15838576688) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403094675) (lf 3539327) (lf 8560172056890246201400) (lf 10403094675)) (node (lf 1089971177395601554) (lf 8043735258429244735504) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108004270019068054) (lf 9150666024534118629430) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528306077753) (lf 16375513180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 783718705078321192) (lf 9003056051943247773766) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 963886874261880856) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 105012756086796) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975724) (lf 945837291111579668) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 56628003282983) (lf 1080971125167358006) (lf 56628003282983) (lf 56628003282983)) (node (lf 5839118407) (lf 113260972589096) (lf 5839118407) (lf 5839118407)) (node (lf 16040960235) (lf 9932406804) (lf 16040960235) (lf 16040960235)) (node (lf 3424537) (lf 103359462211620) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1099005860212703268) (lf 1106053)) (node (lf 31339370061863) (lf 1116999922857476160) (lf 31339370061863) (lf 31339370061863)) (node (lf 1477237858288402502) (lf 9150539916047970631720) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 16980484331) (lf 12348489764) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 3277149) (lf 1044942872669356080) (lf 9731940485)) (node (lf 1433647) (lf 7600833256674315042832) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 9150548926545760272430) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 111063291478076) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558232961156) (lf 954870333050617872) (lf 7969876248729490063420) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 927833887449874456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 9298239982621621616704) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 747674507178983436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 778267) (lf 1116999921515298860) (lf 1062977062656868432) (lf 778267)) (node (lf 139101174472861) (lf 6715398554930970476572) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008067021611204) (lf 103360468844592) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105535) (lf 9002893894868871446548) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1062940778772955174) (lf 1409392645)) (node (lf 32438747504683) (lf 1080981569252753494) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906463885) (lf 136350985551916) (lf 15906463885) (lf 15906463885)) (node (lf 7449731119) (lf 111061815083046) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3285391) (lf 1044953867785797680) (lf 13892722831)) (node (lf 26941189365777) (lf 105562780467216) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530389) (lf 119859653066816) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641205973) (lf 111063962566726) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 105564055535640) (lf 891820484533469252) (lf 10330573028832560988180)) (node (lf 136901614297257) (lf 963865983540641816) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567303803656110108) (lf 9298276019115222040654) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980599027) (lf 1098955282677366796) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214830105) (lf 12886237248) (lf 2214830105) (lf 2214830105)) (node (lf 1581121) (lf 9150449837458353291292) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1044943972181205062) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 91262686642212) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 8707709972986590625834) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 783705503086870544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776895118) (lf 8043735273822407524396) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129722695729) (lf 134151828045866) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87970662170764) (lf 3506553) (lf 7305757431078695960632) (lf 87970662170764)) (node (lf 62125695639569) (lf 7600923328666862616592) (lf 62125695639569) (lf 62125695639569)) (node (lf 103366625961301253300994070) (lf 136354072559706) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130743) (lf 15570108496) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 8707908145663846449220) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 1116992771199516696) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 13556768842) (lf 1892581) (lf 1892581)) (node (lf 68727329235005) (lf 81367081975828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 680003) (lf 8043555127638289121320) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 97865930522636) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293453) (lf 5369102372) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7453250302387237781643) (lf 3293523) (lf 1062950674377408560) (lf 7453250302387237781643)) (node (lf 59927477755949) (lf 7822122127965194256400) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605361361107) (lf 7084369475098456277038) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663525096) (lf 11946033202) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161207443) (lf 107212047581200) (lf 909828285167910968) (lf 14161207443)) (node (lf 31339772796967) (lf 8043744265628499492880) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 8043744288718243676218) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943288) (lf 666609713080860684) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 864783498371137576) (lf 1098989367538090058) (lf 88521223348365)) (node (lf 68723570860077) (lf 981902372551442456) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 909804096918732812) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 1062930883168043028) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100617059377319) (lf 927848738104918074) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 131952670539816) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 97866467393556) (lf 16040943819) (lf 16040943819)) (node (lf 3375389) (lf 107758314094628) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 828753594659766310) (lf 1597573)) (node (lf 57727649128485) (lf 963883583041880142) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328519692063694914) (lf 95669054717996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507057823917) (lf 13556596772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049477) (lf 3514795) (lf 1044943972181000240) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 9297933711458680799248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672078421) (lf 116560447045686) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 12617220156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 1116999919636250640) (lf 909830484191166524) (lf 3691192343)) (node (lf 35737953558569) (lf 1116985074618007576) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 8855392031758801862734) (lf 138003407855819) (lf 138003407855819)) (node (lf 136904835801273) (lf 6936741460621285212172) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319067) (lf 819750800632234030) (lf 1062964968028864594) (lf 1319067)) (node (lf 1135012671898730652) (lf 116558702215196) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986798663) (lf 129749620613168) (lf 7986798663) (lf 7986798663)) (node (lf 2023663) (lf 945837291111841812) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 93463857463338) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 1080983764853276707) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15839346828) (lf 7822239236948668891180) (lf 15839346828) (lf 15839346828)) (node (lf 16175194287) (lf 11408900138) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3482023) (lf 134148203970608) (lf 13892706439)) (node (lf 62125695688745) (lf 119856431841296) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704738771141) (lf 116562057658446) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982863572) (lf 13288308806) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959660571) (lf 116561319460888) (lf 9002920942854914785348) (lf 3959660571)) (node (lf 136351858475176) (lf 12214255640) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 9150566961834990714964) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 828739303424589836) (lf 16846315739) (lf 16846315739))) (node (node (lf 4362346521) (lf 14228676692) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 9150512887853136592924) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584161833) (lf 115454224498751) (lf 7584161833) (lf 7584161833)) (node (lf 2105593) (lf 846770192460890148) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2885787659) (lf 3162443) (lf 1062942977796210730) (lf 2885787659)) (node (lf 26941055131661) (lf 927820693310210064) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465169) (lf 8043744281021662281772) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184944) (lf 13153894448) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10738606220) (lf 3416479) (lf 846777891189915704) (lf 10738606220)) (node (lf 11289920813158002606098) (lf 8855301925681393827856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 7600923349557583544374) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 129756465823826) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521677) (lf 954852741669879836) (lf 972886377069412422) (lf 51129505521677)) (node (lf 102816351084699) (lf 1080969471201902616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 14496292952) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672121417788) (lf 945837291111481364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 55528357437477) (lf 878307492667850806) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 95668786282536) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 108861046964236) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 134148203610148) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9887652990688889487364) (lf 3359063) (lf 909830483788398640) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 6420223621556246741008) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 8855256906177794457646) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 107764488110136) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 878296495001272336) (lf 1044936275599687736) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9298140877041540218896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 7896134310629814681664) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 666609716033650700) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6936696433977169445004) (lf 13087637548) (lf 972892974139195472) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 92369446043676) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 909808494965243924) (lf 7852630117) (lf 7852630117)) (node (lf 1056879) (lf 828743700665794580) (lf 1056879) (lf 1056879))) (node (node (lf 127005875314855) (lf 981891933633462330) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436399685) (lf 7822239234749645635624) (lf 5436399685) (lf 5436399685)) (node (lf 15772246187) (lf 108861583835156) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 108857020432420) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 6936777503711955402790) (lf 1597575)) (node (lf 128105521160359) (lf 963886881576763476) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291233317385788735498) (lf 9297942734051098345516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 753700) (lf 16980484325) (lf 16980484325))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 6174670896) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7600842263873569800208) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 105565599039546) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087124272316500) (lf 108864805060676) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 95668450738200) (lf 1062952873400860732) (lf 14429642899)) (node (lf 66524279136297) (lf 864785690750451736) (lf 66524279136297) (lf 66524279136297)) (node (lf 137453652033690) (lf 8855401038958056620110) (lf 137453652033690) (lf 137453652033690)) (node (lf 9187586568371679461560) (lf 801717702841729036) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269911) (lf 954870335063883822) (lf 1099008059235991644) (lf 1269911)) (node (lf 532543) (lf 7084369465202851627036) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 891820484734795844) (lf 15638257863) (lf 15638257863)) (node (lf 2105473) (lf 1098959680724140052) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 1062942977795948586) (lf 13221666949)) (node (lf 102815948431499) (lf 1117012565295038554) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523139655) (lf 9297978762848117375020) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 107763548586026) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 3228021) (lf 7231952437086679138354) (lf 44533509398541)) (node (lf 35737416605737) (lf 7084369458605781860368) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098997070630109380) (lf 117661971955796) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 13556645962) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 131952334995480) (lf 7969939303522319876164) (lf 10537361547)) (node (lf 33539064487979) (lf 14362001432) (lf 33539064487979) (lf 33539064487979)) (node (lf 1769632) (lf 9150566962934502342742) (lf 1769632) (lf 1769632)) (node (lf 16846119099) (lf 8560172032700990390284) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319069) (lf 14631329882) (lf 1319069) (lf 1319069)) (node (lf 869299194305118368) (lf 9298239962830412316700) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789404841) (lf 1044953867785855064) (lf 132506789404841) (lf 132506789404841)) (node (lf 2105537) (lf 972870983906312228) (lf 2105537) (lf 2105537)))) (node (node (node (lf 5033517067) (lf 3359055) (lf 1062947375842476080) (lf 5033517067)) (node (lf 59926403964965) (lf 1116971880478343184) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 102266258800686) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 14093533232) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5570207763) (lf 3408255) (lf 882806687403638840) (lf 5570207763)) (node (lf 133602945163411) (lf 7896134284241535614992) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415255) (lf 9150449851752004452406) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393785) (lf 129756868477016) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51131384569869) (lf 981891931620196380) (lf 9002956972751445442630) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 963883575726948376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 15838576735) (lf 1892515) (lf 1892515)) (node (lf 141304224719085) (lf 828743699055116308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773348921001831055364) (lf 963877534855512118) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14295801989) (lf 8855220874082240544808) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 9395994636) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 882806686598234148) (lf 3293461) (lf 3293461)))) (node (node (node (lf 86321394720907) (lf 3490135) (lf 103360267518000) (lf 86321394720907)) (node (lf 130304812884139) (lf 7822176171160722800656) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 7896071250339426730030) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 115461069619256) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981044251920580612) (lf 13087408144) (lf 945857082992246840) (lf 10182981044251920580612)) (node (lf 135802102669491) (lf 10469212184) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865689) (lf 8043735284817523802176) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456473) (lf 828739301008506892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 846763051944411276) (lf 864785697394393132) (lf 1098993765584617552) (lf 846763051944411276)) (node (lf 106115557187757) (lf 8855193845887406506012) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564517) (lf 1098959680724262932) (lf 7852564517) (lf 7852564517)) (node (lf 1007711) (lf 9002839851673342902292) (lf 1007711) (lf 1007711))) (node (node (lf 8486322024707362447522) (lf 1135014320964337722) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047094343) (lf 7822284270745919422504) (lf 7047094343) (lf 7047094343)) (node (lf 13429788193594314408036) (lf 9932865556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178789) (lf 6174670884) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p34001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbaa172c1d505c90ba60ea82e8849f074c12743f587a60fd21f8c3d307e10fb61e983ec87df0f4c1f7447b87ae11ea1e0c3a707810efe1d383bea37f18d48df52bb87a64aea94bc1d3252d48b60ea922ca41f0eac907460783a2181a967c5850d694b3631b866ca597024c93452c981f63312963c0d5009608023f3c8cd0fcd4b160758110a587156c35a480d919a203243fc89710fd20ae466882aa58318dc33352bf8fbe230a95ec6090c2615aa95dc0530b560fd295cc0b5016200aa89fcf6b20fe05647954fa185820b0c56b4f8b9f16121424f849b1f113e2e7d08493091e3e2a7d0cfa1094e44fa23cc3d708f14ade2c185d08feb21143fa4fef82761cb422f85129fdb1cd41ae4f579eae3fb47a9848d1fdd2fd62d085d0969318cc318856a919723344654b0b96922fd4586831b16152fd6193832117e92d26194831f064a2d228a3d147256e05740af8dc6a56f37fc0ac8ddea56b16842e651479be6374c0ad8e969f1f3e3c8a3848722852fe63c587910ecd11e63478478969f2fe45a752b3827e02140bb52b1a1223dc424890aa88f303d423c4cdf87aa17dc2b5435f87520d7a409c83710252fe666f832306322fe266fcc05063a337a5a7cb4f162e0c5c5ac52af81d611ea956c5a90b4a1e72955c23906b90b5e0e782d6a5530af464152a784de09e477e500787ae03ac23c4f598e6a0d7a7abd0071eae12247ac500789461244803522f8f5e48ba952c3d708f14a8e1e9859f07e14a868999137087e44f294fc1d10b4207fa94ec0a3052d0d861d48360a5370ea439a8360a53305040be52978bee01b412652958376024406942a7875a0a9a949c3a7037a0efa948c2a3251f18fc31d856aa51b073402b8236878f1efc1e3528b9ca602fc6e84c9da5164a34649832719394a3618c832119654a2e5a28b3706362ce2944c7910f121c828e9c3cd0bca474c943c1cd00be08da942c57907b5213644a884ca507037c01a8493240a4a068ff80fe8fbf22543ef527f86521a7a3f0c8370fc149f60df927b8f12150a93cced51dce123c7535277a4ee12942468ed8a4ef3b542498ee6a4eb15642ad8740a38316ac8e052738b0616849255271815e113a1e1c3a70f7e07141e1526f8f7e150a936c7bf038a0f12935c62b074a0af40518294a4d302b406952678f660f12932c62b0bfa196a931c7a5076949860e083c4a3af15dc8eb525f901e1ffa92ed24b0f5a1e7292dc1c3248d49663df915290471c04389879c846b017c11a40d791a6208a068c0d70336034292bc2b7059a2a728a9c1c50a893fd67fa857f0af6454a7facff30aee3fd292ac0f508f90bde1d182f6a4a70f4c02680b907e9494601591c905be0c3a927d1cb005604f40d5481991ba20623f8c8d70fe1493632e91dda3ba217a925c7310e5e15aa924c1c1248f02b406a52458bde190a100c1d1040147060e891c0a4870e9c3dc832d078d49061d383c6a47f1ccc3b6523d8272145291dc62b056e19723b8c0b90ee111be39b846f0a3d48e605680d0a46f0e343b452358076478401552338e5a04ec1a3523187521cf4917c6310f3948b634780f505cd060633f856b0d961ae20bfc17f032e060290ec54d243a1812915c6370cd548a613a81e08e4700ec0ba81088e3f1c8c3c5871ea44f0774912c6032447229c401522190ee23743f1521f8e96181290ec8a511a6226290dc74b094a1a82908c1c90062484290cc5dd0c01485e1a981aaa42b1814909c849114f231c45347c58f8a2304350521184ee0782907c6d9024a0c3a906c57d006e129c1ed520b8cc619843ce52098d1a1cfc17452078926037c08052058afe0782901c6d9024a139a900c10123ff20143eec8af0fb9215e42b88d30f9147f637c87050f3947ee0ad807ca3f3046436191f7826247d637a91f38fd6225c46751f1897604328f7c6350cd547b60cd8199054e1e5c18851eb8c6e0a9a8f4c3a3022e1b1417c86f51052237446441138e66147a086c113002604328f3d1e704d609a46f151e79b9209c471151e580c6027a337c6ff0e221e72303c5a1043e0c0402782028c07181c2a386028cd319a43c6866ea3c7177430251e181ce03940d547718c82113a152c3ad05491dbe3b787890ee1477e3c3865d11b6477646e88b0a3b7234c42b51d98862400a407c8d3101d001600280010bbe08d28ebc74d0c09228e04f8021021121b63e2886c8f871f0c45151d590b2231c43551d3883620463e38810a3a3215c46988a490bb1e8c32e42a1875a0a823e3c7c710b9473e25c83e29017234c40543e387a20f8a8e6c0eb095e04428e5c11f024600aa8e4c121023a00aa1e2c3a70789471e0a1851ea38b028c15c80c8a38719ac2c1866ca383014c10151bf8842113a1dbc39f076d46f607482e68d7b1e3c3c6823b05491ade35e85530d6d46ee78e8f1304ee40fa78ec26b04d2094c78e51b99dfa3f541328fb2a217194c328910aa36f06640cf817c803f074400f855d040946d60cd81a102f946ce1fd84071d6946c617d8334a227102488941dd839207728d7c1d10ab60b7410251298f1e1e240a0835ea10344a4328864d210144a68418653225146b63c791ab8096013c0d551a985760b4455351a7807604427d1c483092a3e8a8d2d1a51bce00c46e351a5805e00d46e451a384f209bc1318f12a343098c13782751f65) (ReplayFast.packedGroup 6 0x17e49a3c84110ca110c2098436a68b1efc98753438572028c9a0c3b725fe031a99ec73926794cfe05580d4a67b05141708362a67718ac15d9334a67308e41525335a6064bb432d532da65a2aec99a8cd10f764bcc30e9310a66f115c65e5335a65a4c62999c8830fdd4cc6210814d0a414cb6996930519a14cbe04a80d0a65b070c995809524de0e7246cc7f511b14cae06980af08aa32f2994c1c3015e0352993c2771e314c9609d872d0691145609d8514a647093c1445317815a4a52982c7bb0fe14ba62d082008cb34bfc1db41ad8cb21eec5f8836525c22e6c3f8853d0a862aec27681ad038a32cc5a2832325d220f43f381310266046407d8ccb0a063312979c45725e54b763dd930ea477050c29048bb8c52110a32cd3050f3e33445f883650f621efc66a8cb3059a4b740df93170b6e14fc27688bb157606e41db883d108220fc42987d7116a1044065865907b201c42fc843a91770b342db923b1176210c98081b7168948ee32c865d247617f43148c6b185e32f405c9294a62f4b740df8cd108aa116c98b40cf8342033a96eccd117e24c143df8cb3059a1ec466a878d0f3e0d945cd839d072e06cc98188410fae4c8c99292dd15754c965cd8cb317e20b34981883f116a070c04a85b70cba48ec3148c6b197a02e40695323a6322e6c6598bf1059a4c0c420883708aa32f493884130842333c990c1390a521c9c28a531f8842148298ec57b04ee484498dd2230c094c6622d8abaa5e333543d18c2f072a17f439f865b0a4218a497852e38e5247b4315822f1162206441692e305294c5e55d8cbd262b02bc04980d2a62706d45a25311873a4c3e0e28542a60b4c3c5f88cd1260a3972987ccd108b61fc455d530d88424c2e0a6873f0a414c2607d8164a60f1e5c2745305859e0b0c16682b7157630bc6598c6b038202b404a80d28cbf0d2411682a48cb3197c3bb8658a60706cc980c7ab076d4bfe3eb8840a5fb02b415252fb815a4b6297cc0a508854bde2c285d0a5eb22d432e52f3a3de32f2978c42119794bbe31483e708894bb642188ba8fe3070c2a147e58fe21f92975c19102554ba619182cb07654b9e3f58840a5cb0f9c20752e383160d22970c1bf0a854b7e22f8512a5bb21140648c6b0142029411c82a50c8232f2939d27301914b6e42f87d2a5b318dc15252d78c820a9296ac50307e54b2e3178296a5570324939865ca54f21b4425529d8e4e144a409c8130ff94a462c185cca50b06544505283818e196c939c7d911750f1e1d383c6a4cb18d43325263814a032292bcfcd0afa3f5a928c48f1ec548f630e922aa45f18dc151521f81ea1a3c174521b8eaa15dc3ab5205875649428fdc3ad252147e627c91f89f1f3e2c7c751ed8f4649928f4c02f23f5474e19091e8a38b15dc90d4fef8aee487a7d0c1bd25952d3e15f8fa0961714dc7f748e78e6248ba472c05f23a5238e13a92a691c30e9494e48dd875a4aaa46bcb0b169d2356167925691a7074493948cd873e498a463c1c925050f261e49284846b179411a48b78f7a19aa44bc537247922560ce91ec911300d490241d9839207621dcc39f07710a561d28294846f073411b441f879a107a422c1b923890be61d182f883db072c0f641eb839607aa14bc3a5052d106e1e6841a83bf07240ef41db8392076a0f0c1c903c10b660e782d885ab073c16a43b5873e0ed21d9c39f07650f6e1e483da88c70f3c2314461879e1182233c3cf08cd145629b8514888714ec22147f7908a1fda421c8451085208642288208fdb21143f647d9908a1f620cac89703291fce44b87f290cb225c4324837912e22223ebc8970fad1fae44b87ea906b20dc41a4809906e20223e8c8370fa1209e41b88269123225444847cf912a1f3a437c89510dd22d645b88b490c722dc4314855916e215240ec8b71039205e45b881690f7233443d4853919a214a460c8d711a9221646b888490e7235c439482f91ae20ba44ec8dd11391f0646e87c091072374441487791ba21da42fc8dd10bd20b646e882c9053237441448af915e2302447c8af111d20ce4578832911b231c4464859918e21623e5c8c70f9522664698898801b234c006486991a621a23c3c8e30f0d237e473878691b7237c3c348a191ca1e1a44fc8e10f0d227646d87868a9b22742a6489b9136153244cc8990a991ff6450854c8ff7227c2a641958ff606523fcc7f903291fde3fe81948f831fdc0ca400d8f820032914c1c90aee48a21a5c3a106950d161d08344868f0e841a3434987420d22289c5370a25134629c84d0899f14e426744d38a72134a222c53b088910661e68418883b0f3420e4417879a105a232c3cf08c93e8e24e8fa29fdb0ea47f643c7838a0f1a66fc1d319bd3d661d48f58a55f0f5c95752878bca4a1a92ac68f24a948361e4920ca42315ec90852d3837e1502904c1d5241148ce1d09232a3d70eb48f552d18b0e473a151c3ad05450aa61d682a8848f074c123424b83a6092a124c1d3049110a61ea8428a37b07548de430d87560c32188c3ab06210c4e1d5831288eb0f5c23a436387520d8a1aec3a906b90d6e1d4835a8407074410141ff83a207fa102c1d1040909360e9824c85c7075417142e783aa0b9a23ec3d708f911de1eb847683fb07440fe43f387a60fca185c3ab06150c3e1d5830e8d7b02c435e42eb83aa)) (q (ReplayFast.packedGroup 6 0x4e8c65982c7185e070c9aa4415882a33444e4809126c2066c9d18cb305960b1415c8bf1185e31ac31b91eb054a1eec336866b03de087c1408c9d2515272665293471391329666884151576329465e89c9199f06ec98a4ca588aa02425cdc3a9270927265cd93a3196627240e185430f6233541bb87bb19a21e340d6907f012214a46678455197a10849384b45834203524e5c7e7107a0ee24e4d3a31f422aec6598b9b035a272c4e4841519a21ebc30c876d0ede1e4c39a8665194a16141b4924b0b7e2fc419d8b45064639d28dfc61b0cd53e8666a8abb17364e8c6598377082a33443dd854303363e840488529199e46fc99b4fa1835a41fa20ac45b012310549a481bb1f424e8c659936f01224e8661782ad248e31aa9b7cfa126924e8c6598415037606b49348c6b05760ab49b78cd0a52b12f41f14fa1882a4d240dd81ad20f24a546178fa119660dd41b38cd5194a050494d80d100fe4e84923824aa6fb03a40874fa1a52a30bc0d69079082a4d240dd926724c20f1466a8cd10f120dbc2fe8ca5214605041b085ed01263e8412580a901a54a5620a9349035a02448da9294a69310540d68b9b26924ebc9338cb326fa30bc1b982ad057e0b1c6358bf119a202b431b87af23d619b40f7821f27594df620a8095035a4df49a453afa75e4ec461753b38aa2158435c53b1a6922e6c20a81ad24ce41e41b98cb2a75f105404a8b9b035a4da683c8f2502be427a9a4ccd5173610540d69369269230bc93687f119661eec1638cd0a6934e8c6598377035a105404a936d269233429d6cc9d21a54da65cd81ad275a0ddc9b453ad835a41e29d5c25f20954ea67a3911b04e63ffa9d3c3b702ce4e963f98840882b10549d18cb3157606b461782c520f20dcc5cd837523da33529d0c5ed2687428c13a8fcea62741e479282731f9d10569d18cb315761054989809d05a24e846685313813a32cc8f681bf035a41e466a836b2532329220ad3a319662aec20a82d105723344635923d8f7648f220acb9b04a24e8c6598abb262606b483c837706d2335465293a500e24d0c6358239206e4a6c0d0814d02920a9466786270c6e18ec3208cd1085232f43d59099014a105494380c72506203c3eb88a5117218142b7865ca6872aec5cd93a3196606b483c837719aa0da465293a500e21cd43d8934319a2186c3b653a5835a4df29d1c1ad24d94e860d6936ca6cb4dac11c83c5032e066c9b253398f264ce2930c7bd24c1493e045924ea6c704dc9b1539f827a04fc015536386e24d8a9cec09505194e6e08b8130a7331114200865ca4cf070493353978f02134a9cac5b725554e4e0a0929aa72304f4082817aa71f1e2c3c8876ca71b1f44456538b8f621cd43b653898da21e729c3c62f08854e1639c835f27071a243ce5381837a4dfe3de83c4900318bc14a47c38f8620029bec62305194dee3c682a6a6f31f1c3fd537784724ce40d0929aa6eb0ddc3d283b6a68706b49368cb305a21eac0d880a30c564d0c9b8928306e61f4c2fc8c2f103249ac1168286a6e7214c207537181460ae4063536f985e4db630e828ca6d708e43c4878d06c2068499c5369a4da32ca9b3c239050d4d9699c879306c14d8e3948348a6c31eec2a1535f8bda09229aec58d07c54d6e1348f18a6af1e9499a4cc58f7a19b20d6ccc5035a4d1e3dd92e0a66b0edc995c757263f230441d530f83de0c440d291eaa5e321ec2694cc5835a06fc6688cc525e22aec049932aa5e3331422d8cd0998b06b466291ed8f624b82662c1ad198a2aec665c09301a1331666881ad198a0b241688c2f071632ca662d31319a233543d181ad037e0d9498782510bfa4c7c659839526020ea40a0883d107620fc43d88c1116a150c29f91ed0cb64bc43c684ed18d61e043be8629199e1d5c65e85250172331422881ab0a060f9408a84d319954c7e0d69319837e49ba987ccd1035a0d94617838b070a32cc6529301108220e43eb882d035a06fc2a1878d19aa1ca41b28845019231ac0c5c0a10316197a979c73302864c7a96ec07326ad06b696e935303594bae3d59334a5930a84153863b049906b696e8abb0f6206b49648cd10c324bca964d319035b4b743d89347185e2aec0d682c5261e32ca0d6d2eb19a24b740d6861925911f563f387d4a5d72aec96e87b106ca4d6c9758cb2a6b74b749acc7b1261d4d5e16480a3045e031c93588190fa54d1e9a3932f15754d1e96e93470c361ebc97992dd268e186c3d7838d19664d5c15c922b18d54d5e9a392dd0c3606b4964c7af1736272c4e486690cd614f42e2879316921d9c5a291f10d524b247b25355812a4caa9a3d34725ba4d4e3d887f0a6a30ed49a7d2e702614d368e48310a697029c222534799a24b741c68cb306ca2aec3d8845b25d72e6c168930310821f5c41e87e703662e6c84f853d09da2d1406580c902b64baa998c73f0a45023614180d081030234040802aa65b0f9c363811b09a54c4630e8668a5bb33545cd932d266233443dd93110f760d9430e91ef0cd648ac65e862718d6029c96e8cb30f4a06cc9978abb05724d0c1db8071268d4cc6998934507394cc666a932d17360d949a28cb3072e4d2455d82d126062104432909f0a52333c39f814d2662148465e841325f318a497c53498f46070c04a80d3014202b40578c6b197a18ac15d933b2606) (q (ReplayFast.packedGroup 6 0x5384701842b1bf237fc02c850f09165364412841d10b221ac44d84610b22164c26583f31bed209633a85d70bca37ac13f824d067a0d346f780e305b252bc4378824a9b337cc8a394d8a9c300fc702803f1bce09dc6fd864d1bfe537e3a58603115a202490854dd84e60782a6dc34d049953662bf827328760782a6bc159240d535605f8e68a9a7156c10154d182b248040f054cf911209a473354cd84961564100407780b201daa65c1430a45532602c85dd08354a362ef82652519531e3f080fea98b19d406f81c904ee22243ff880510d222bc231869f09961b742855281a50248429eac6d927a937560188dd4a9874a9c1ed54c1900e2134a5fc0390b020f6aa5ec7a929770ed4a4e86f0a97315fc33b81df05ae52de06b87fea96b4dd43e08838a74f06cc9d354a78b0200e4a5354af81c652baa59c58100720782a58c581287b00e4a1e54af8cfa1192a56c5890d7552ae02a824ea953002c16c54a784a250f6a1e81e0a94b177c30254a386d63092a50c70f0d71527e38786b6a93b210c468549b85b21ff641387fca9331ea41dc4c4386ee310aa4bc1010fba212c1ed54958aa2524e2b086b2a923143c232548f801a1f6aa44d48911561812a46c5df0c01521601c9484a9170f6c9098600a91321349065487a87a0772a42d43d03bd520e247869ea9031b9c34f543da87a201aa3fc27703b951f602c850f083951ee0ed9479a4461802a3bc2af058a3202a3ac7c923b6106aa39c2bd05a22caaa38c585096e0f8a3c7c78f033a150aa37c751288551b618c8a8aa8d71c2c2e55287851a0a142f6824e902717944099286a8d30c841938c32a8cf2a2460b82b9184951161d483ab075a0924a228246a8cb2f0c15c8bcaa8c704649e99461a3e604b2a2fc2d1057a31f2672c31719c95176425867728b722bc34f5413a8262f82a2cc5610d691f0e007801b021d16ee3e185baa8af018c127545580ae01daa29c5f700da093aa28d41b2389513e2ef8898a89b179420d544b94a60c6c52a544987560eb4a23c5ab00a60812a22c55900320812a21c57b03c2488c8f1544180b250eaa1fc05f0bca1072a1ec84d07b550ee40387cf00f550e6402869b915e1a6aa1bc6830d650bae07a868f05d54b4601f92d0a86b34341908cdc987b312418c8c3ca57f0ea41d6935ea4ff19dc06e92bf05ae209406b87df117a49fc07f52bf863a0c7c07f92bf0d3d50ce65882b918d150c61b48ca6a85f015c03d47cb8f96200a94ac03f252950b62c383e2a857161435c5429972a2e4c1b58b9ca84f018c123542589aa401aa11c4d52843167c1f9541f8cfa038c23152958b1a4a52a0ec1e10d3e506e4578804a83300fc1f154178cee1a7aa0ac683255d504ea098317063a2ce2a09cb0906322f929f3c4f927cd50461d087291139503e4148838a81b1eac0dc82d1268111ce2ad83f108e54e0e0e981d1054511ce23984ea8d1b1a349c14cbd80564ae465e540b806a0762a04c6a90d624a3aa03c2a5054e08f40f9856aa80b1e2c27454038c56116c15e865ca803070c3dd8544a70f029c9c353ff812606ec0be53fd829a1cfc28f53fb8f5a1ab438e53f98f6e1c729fbc0a9015600aa9fac7b725a54fce3d88542a5ff4bfc1dc53f18f62188c1c3876ca7df1b5c18953ed8f6e15029f5c38b07894fa60e093e386624f8a9f3c1190d8613429f2c5b923f14f8e3dc9240a7c3394c74282171c1d48d603181d324694f7e36283210ddd4f7627c91d2a7b70c8408b86c505f14f669ec8f2104d63bfa9ecc27704e23f229ebcf3904d23f8a9eac12509d54f4e36186f0a7a303cc07781aaa01709c48054d2b875205040d54ae395c6115c22d8d2a95c72be422a8ae2a79f190405c84509b0309746c053cd9f963c8c12e9032a6cb046c9b253cb86ce4f261179324a3c305c48f053c786924f16417883a902f018c40ac5ed049509ee3158367045e09ec40a8817103220fc14a818526014e4e1c493928a2b1cb428a53c3845e0d9c13d8815102e206441f82950eee0eda9e0c3910c46027414653bf82823d629dec6850d714b5e0dc926b0f56206441c83b89dfb0b040398efc8bab1cb496b45d38ba6153c2ea41f9816a07e415353bb88d2139a9dad3b5028e0b8a9b6c64126d94ed691693b505c94ee62fa824ca76f1c9c3ab53b58d1a147a9d8c09d070a4a6209ec13d020a4ec40bd809d07294ec609e810502f14ebe07482e2a75b049427453a3859e0b245e953a188fa131a9cbc85f10ee4e5c2225399854e07c40fc8336a70b4ae4153536f87ae0f5428e418b8c4e062a9b6c0b9054d4b5e117926b25ae0d229b2c6c705ed109e213814b0a414d5631487d30fae217c45c9398a693006c08447e588424d220b0c7e502c14a0e3d181b10bfa01cc94152f1a5e2218296dd2db01914d263c4878d0a4206842275337865649043c5878d185d4c5646c8166a5af20bc40d52718faa030a7d0c2010621335646c875499a300ec04f4cbd84760a92659c1a10a413296038828897e307bc15182a10f2e2fc2635c4450886164c9bc841c985f07bc1538bf1834a0c4255dc5ab00a60fca4e4c37f26c9105611c81ad81724b5a048c4151576070c20a8abb035a02446689261196627245f8809527412fc620a8abb035a024466892611966272406980ad26da31ac1568c2e8123105455d89c90122) (ReplayFast.packedGroup 6 0x9c47f55555980e0de45bc55538b6a2f4aaa8c101001601eaaa7c1bb0199553606e94eeaa970b2c62355498032092aaa3c06b049553fe22d94fea9370f3ca4d547b8af651eaaa2c50927d9204e1e68812a8c713e4a314cbda70632f2a03d28f280d4f0e15693c2a73302d49cc535588aa4d529a0c1b9268148162b39204a90315c4a4046998aee1a623f0c4f50fc14e6e0da939a84f70aec13d533b8f564cea971c36f25c554eea9e953aa8ff00c4a3f5543806a077aa48c48d292100ce01983daa5af0b4496b537183724dc2977c45525dd544609095109bab00e46ea5425895e50929f8c73527e14dd60d99374a4df07049374235839a08d2444c1c91111205e1408816a82b12d4a0a55418a124fd2a9fc26704a6412aa9ec2b5055e2592a9dc8f3055623d2a9cc3952a6f0e74a9ac14106c550f62c084a3287954ce9f08215043638829d6c6d927594fae2cd859d0f3906f60de93eaaa631b1417b552f870a1f7611c87dc80c3018c03082a4aa5b11a48e3552b88620342a94c1bf0a7d549e3cb87930d222d22a92c4290865548e2ae85550b95548602883eeaa3f3ad41fb8ea4aa3b067c0cc8178aa3711c428f44738036047c23955198bde10a2a8bc5a307e154563cd8797024613a4a89c04d035554460fa8310aa1f543c75c8ea107fe3aa2a87ceb91d3d459e8b383fb07ee46428b3d167080a4572a86c0dd240107ae2ca81ea9d733ae476783fb1d613ae620283f71d71542e34682e8aa1302bc0d55507836e04b249dc1d107a616ac9254939927224ec2b54a49836606e40db8a48aa0b14cca81c88d10d554065ca8cab01f62ce2a7fc0a510821f5c06454fd8c7215aaa7dc42129f31f942a18197033614843c9844ea9ef029422c8629088953d6031824ca9e71e343c98766a9e31eb438c40d38386034a32fc1350342197aa77c67705ad524606f9490a9db05d4031827d19a153ae16780c8a4bf1a1435a5201806a48040ef43e18a1e0f84a3e51ff8392222492f823481ff47fc07f54e982ea3342a73c4930d3d539600d82e6a837506c0ef40ff806a03faa71c8a70bfd538610c81dea9b7018c125544f839a15bca2754d9813a469aa4dc0e30cfa526aa6bc15f00f51a663a58698a9ab0e44086411180420442a68c2fb03f9533e30c839ca98f03a408454c58bda0932a45c01307c5521e01f934f8b160f8a99ac5ed0c494bd628794aea51b1a14940c0e905d11bb637692559196227a022c0450019489e19491f8a38b1f144254e738ab60b9a427d4c7109d39c603685f7085139b634282e89c9f006404f4def915e1a623a9d31f0ea5355600c8428918f00e4a4348bf86260cd244bc03f0972043a400c0a7100121be1dc92f5107d20961eb92548ff71ec496947e182321ea4193934f07711f7639f814d06c11f263d2872726691f1e2bc948a8bb31ed439040cf832e033a2c9c7b70fe100b61ef802c87d31f7c43780ff09f2118a1f0c54b08c900b622e83e924ee0f8471283e901be00b400980110b261524338867d1ce6176474e87fb0fc23b1c2158eed1dce3b4c3e387c9101e0ba419e834d0fb91fee128827704ba3bb472785ed29b51f861f083e90fc2056c77347e180b20f8401685930a9601ec3e491db083a143c77347dda51a393a2ecc27329a1164e1f085931d8e0fa406f802d1dce056c28785d90201164e1f08e2507d2037c016842b1dda3b9c0ad85928f8f53548f44749869a4a5a2c9d20124210f861f480df005a004433a849307c210ac2c981c90f8e056c3a492070fb61f7406b880511120944139825d1d1e390c2f6824d067a0d3416c8e6c8f8f15fc249867501be1f8443888c508c61a7c3fd80ff118e1f6c128827304ba035c3e38e968ff71b7426584f90a163b6a3f0c1c90cea037c3f088271012535c4448e9704a209743e3ce490bda093419e834d05b239c23a4c4930cea037c0ad850f240e176623288690fb5164e06f8e171c3e056c287846510d6223429743e187d20f842c98e230cea00b42ec88c30fbe481c0ad8e1e8bb3471470f45938b22124c33a80df005a0f3c0e4857f0b26531490892810ffe201c402886911321f7c457846308ca17642ee85db240e4714350869f0a72225c3a484f90d8620dc6aa88a08b2715fc0e4802d0b250f861f4802d07c2388c0e4857f0b27164c40294ce8b27124c33a80df115e1f74436869f01fe118c36e84f90996142c76f43e187d2124c33a80df005a15dc1f094c524224a043ff880510d222bc23191c50b250f8670c83e11c4215dc1f4864d1c3e1d2c3e388a90ff6180a3e3c4930cea037c457886d0d32118c36e86e50996142c70e43e187d20f8470f8e190f8e1fee1388e0a8f8f1d2c3e386030ca2382a3e3c74b02b6124c45588910a690f862bb84930cea037c1f0802d04ee53143e3921125021d2c3ff880510d222bc23185938d3e13e476d43e9807e164c7008e050cea379c1f0803d005a37fc24583e91c0609dc3a587c70b4237a46fd8ded01a202fc328820914fe16fc57447c78afe1f1c36e8699118a22fc40488a703ba180c10386450b9d1f1e2e885cb040e191491343e9807e37fc24586751bce15fc0e4803d005a004400783cf085637e402c850f29b2209420e885b0f8e21b43fd84610b22132c1f983e91bed164e01f8e050cea379c2bf81c9007a00b4008800f079e)))) (q (q (ReplayFast.packedGroup 6 0x5652ae4cb9901f6330aab6cb8501f630a2ab5d5812ad30ac41648a98a7470cac5e1c1ef04452e463c6879707eb0cb438d412f972203ec64b405d825e576461695a92b0a570caec86410c3e16242c183f518720f1c097832b062a15b43138cbb1572115c02e43f5ab8649b40e295d92b0a162c2c1854f1786543caac83f49e2b4e8c77f82531e294e8e13482571f6904beae195850b16160c2a7878d0c4e583caec8bc30c8255ac0e285452ad204ba547c5b52ad904be1e383150bf22a3c09793a30a0e55c61f6950eaad75764b078bc30c82570cac285830b1217e43c68627078e07142a2861f062a0cb4ab595698586572232ac6552ad21bdaab5c4ed274655c454785b51dd655ac34b86c31856140c6144c398f1a1e5c198871a986f0ac41648aa68823116c22a8ab0825f14042da87a70caa55ac45986c50d861f9c42988cb025e104437b84a7186e0b245618503158130de61b8503187158463f588cf00f1583eae195850b0608ac19880912b865764ac28583044a078c115832b2af630841648aaaac1b045c0b0560b832e147a978d60b16ad11169788444ac170b1452e560988be134269cc50109fa34e2673c3270632339aae1d5c32c125764a8a5609ab8630b2910c1192bea488409855c3ab8657641639576ab875764ae19576aad71e9cab55607823e11eab02c78d0a8544f68b3913cabeb140408c95f4ac073b3c10b8e18abeb0f9c36184d2abcb045c0964161835e058409655dfabca1f8aac7c22503de0cd4115419183221112abdc5b52abf1404afa4a93a42e55ec549955f188d3076aef92c92b1e311c1598c1cac031b1419086f4abff0c4cafec0f1035557ee15d8c16abd31d443a69108ab2f57a411247458e8a2272ac2d5852b2d47ce09891f30de157e60928310abef141c39055efabee1944af755f79da2194c77455f58f4e474aaf9c03903bd57c627d86970ded57be3278eceab2f4d14acb46018bbe1804002c8a5115a203c404800503b9565eaf695152bda485cacb826b058e0b243208acf08aa3b42af6d577185957ae0cc8544abd307bc19a4a8f88b6115454755e78a02474aaf2c82905f1569607895a4abc706cc1bb88ccabc3221441d55dfa592563c5e855dd80624edca2a55db806200049dbc7cb03b94c5609c9315276d57663c687f0abaf4d4c1ce55d58e2e174aae9c03503b9572e38b85448307572cae641338a064b4a097c133030604baae8c18902c9573e2819258ab9b57245f755cb985a0b0455c55c9978a0b2453c5573894e52c25e1d25317862f4454982b51839552e5a7957317a2552c54955b787e202d41505559ab42014caac55b5ab6e0b24ada55c7aa2a571616395c385922abaae0c2c705922b42adfc2c705922b62adec2591f6956ee3d49350ab7332441578af8ab6f02445288321155556d60488c9b06422d0a90bd217058e0b241588a9ca217442c87c864f21ed56ce1948b56ab63013c10142119d0a084471453db841e381a5b3c4f509f62d9a785d3db1e154d460db9350ab57487c1895253ab560b2415882c314ed2d3e9298b4f058e0b2453d55af9c3a38642018e12a5934b2416382b105862f62ad6c14d06c5565eac29596a5934b2460182ad17bd56860298200ab3b381c1088e208603013c1805597ab2e56828fac6c523ea4e6a785cfc304ae3c2aacbd59d1c3251dc32095a8a8ef2ae422b8cbaa7b709c412c8efaa3671ea40db93da98d706dc4e2c3b5293a1bd24e0ce2304b2382233dcedd23663a9202ed47700b9110e0d09597054101764e28cd3012227045a18c9b19761e840da83a3022e4e6c362853b014a1f8c3f5882910be1f0444e88cf2a62110c02e85e30cf61c9c63586f4ab5756ac54082ab154956ae15782c117bd56a655c82af18d1137602884dd07e556961a782e8aaeb0fcca87551599620b1455c5477812214045a15217a8ee2b5c1568aa487eb545490b83f4a5930afc1558c80a4a755d45a78a8087eb19043cd83f524a600649644fab9f565692ad3d1830c9e4612a8ac6412a29485e320879b09ba545c00c80b5242d3eae32986511f5556967ce864f1f35568e36281172509393e0078e4eab435674616559f978a0b346124bc397860adc1678a86aaff00ecabf52c980a2485e964921705415456a8b83ed003202d4a8a92c906a60a82180c30104052f0e53a82bd1785567671186511c314dce9b98860a81f0f9c97284d310a321dc42853dba7b6503c1da559b86362c72ac2c1c30aa2153c92d9584aadb1e9cab6559983861512acbc35300d64b22acaca4d059e2c1aac9c4ed24b1564658f82d114994e8e9d18a94ab1f563c15d82cd1785563e5e582b7183156362dc8bd0ab1702446128327163556261688c24ab0f0694066558581aa02bc321558385a22a52ac0cc17057a2a22abfc175114555f6010809eaaf755ec15e82bb151955ee60c82d1150d55e61688a96aaef30941688a8880fb07bc18840798d8a1bd2000c07d000201e2abac2c50582300aab9d573151a0b3453a5573859e0b445e5557197aa0b3c54b556f86522c7a92ad2550de955b6362956b8caa1bd4ab4c8cb1165559e45a8654aacb32c40489563864e2d0aab0cc03182a0c9c58a555f85723072aaec29b0c85554eaa98bd0aab702b40dd80d4a91f523c08055598c82545aaabd55704de09b478555579e02) (ReplayFast.packedGroup 6 0xab45678adb1216242405387a116924d1c5368379035e220456880fb0a561a5c46c8ad50a86065c28f847108ba21cc5694881835e2b3c29d878d0f2e55dc2a18ad3032e57d408c846f11021fdc09c8ad491f304b490b8aa700ba31d447d8a9d11f22aa45a481b7064e459c41e887b268e299454f8aa1190713fc2544a9fa42e18d454f86330f2e55dcafa8aa298eb320c09648e782c204b49ac88e718ea320e1628c6098eb239c0b08a98970f0ed441e88cb0c3258d433486930a0216bc37948e7825a05849ac921700ba0abc156890912162d24473934714d9239eb1b81510c661e5c3cd88e70c6a1e4c3c686190a7a53cc3b693f30a161a143418393032e06641b18b8709d52a9e63a8aa7058a320a63ac2af055a2b62638ca9b18e2581c63a4c9587ae4ff45204c5983320c3a0c1c50b0a79058692d863703060584a8a812c83071e343f8812d05920b1c55781618f1a1fc40b086371686058409682c914a1058604889770f1a1fc41e3831524da18dc0b08641025a060c62c92590a062ae465d96071991316618a83651a7231641c18ca315722e6464d95c9026e01ccb064c59862a326c5cc8cd319861fb63d087ec830722540c14c3f84d609a477c4c359eba09ac7d641618f1a1fc40b04c2b8a023254b098c988fdb06bc27f80fb0d2e1fb20b0c78d25c230ac1e3831524da0d9409682c90c82189c61a838311fe2aac55888fd14ce2ab408b850108aa2a3c09b85f904e250240b080fb156530d661583c7062a04b416486410c4e2aac5588abd0a0211542fe8a8e985704b431b8895099d307e07d8be8982f4f649eb49d78f261e343b5477592620c844eb44cfab9a0b0c0c1412dac7e4c143ba812d099e5884a334bd588ae06d42054b8b8f2e544490781252a2e4cdc2754b87aa920fc2267c4cf260a58fa5bac7650d75133e3ba8c1688170f9c08c84fd269621843f3885310f604ac2058491099d298e2cd85ce94af44cc89e49878862543a096cb1b025a02424bbc78d25c104b609693472c7d23de2ad85610c8504b6096878d0fe223da4b9c7a92c2523de3ba946690eb046428087a906ee4d423fac1990a851fce092850a895303ec0db83770a56233441e88410fce1fccae8412d825a55ac61686330c6a18c41e3831500ba1e343cb87f112ee309c54495772c0e30aa096d3592c7e1404982926d0736561435b956d021a58fc1e383150eea12a4195812d14c62e2c5c381b50fe904b66be8d7f0c6a18c43c981af10ea2a5c60f8c3f0146045c09687e310521f04a98813502720b4c1b18c59049601b42904875835e1e843f68a8b186a115c7cf47f58f421fb608b86c5183112a6936839b2b0a1adcab6963f06ca0f1c18a87750f261e5c19b8b7517aa295c0d787a10a56518c4c388f705ba1a4422e84a910ea1fd43f695d091ef18cc318877500ba23dc4b98b48ac7f55ac616563d8332139a4c3c3d707a64f544c3563b970a0da46114121861e0c340908200aa8f0d74aa3835eac73052412556378d5258d63c9878d183558ce0d280d4ac5f1e4c3cb82dd2c5e0c4aa9ec197078925cea9e8972983718643b34bd597aa306ab18c5072759526e0e7949aac5f067c1b1562d8d521d9ab15c5b50de955ae3c687f12ad55616ac28c30ac5300ec08456278bce1892b12c1d103aa0c32b11c5f129b55746ae8812c90e713fc9f384a910e621e246dc88511b558662cd85caabf757ec61254fd8c7a53f2ab5c7752ad5581e27c9593836a4882abbc5032c311bc63d086970de11dd6b03925b0eea564cabb9621838a4f8aac9d25b2b255026a0494f2ab27564cb119590ab27564cb10562381221404b10d6212aed584eb0995f4ac431dd444a80910b6a1e9c58d83c7062a2a248fa8c208237232c08d869327a525de4bb89750ad5587e0f7832f044158760f78224ac3707bc1978228ac3311acb0bc4e709c6048c1f8546987ae0f4c2714c3da8d230f299bc1d507ae1a3c2b5489586564cdc0f78894931f26344c7856aac2b2194977559f863601e23bad607268a567a08dc6c702361e4c3cb887b10561dd2b09c6c310ee232437a444588ae0294222558d8b6a5632b03c63718594d96ab68b1a8eeb13449b2845d05a61a4237bc6830d711bce37b87750de523de47b88f50ad52e0e16e869096eb2e0c5ba4bd595220ad45e64a5794ae2f52ae1c4e92c0e138a8abc067049544e68c1913907f6455a222c11b0889236639381390eaa059646c8164ab6b04649a855958d2e2fa28b3c375064e2332222c3e70d8e11128a9c217041238ca875d0f721d60fec86f515181be4802899d16722a20ffc899405da2a64c1402e55858d2e30a28a9c05d22a63c762e28a869e173c7478554658d6253caa30ca4f055a295260cd4610de12a1e30a866885573064a328a87057e0aac54e4a87951a0acc5435465983229d453b82ad14f53066a3282c105960ad460c5465a8ca0b141578bd8a7470494189515380ba454c31b8c38a2a7017431b8c16987330e416082ab153130e653c82af17ad305e5448bc5056a305a5c1ca63056a2e0a52bca97056a307a02ec05d16861e343f8961305920ac4ac285890b06570caca8c390f1a01742fc862714be293c32093a314ae56d4529845522a5584e02e8b1aa2a72a3c2769152ac1f046c268559580ba565416182c92bb2292aacac05d2bb2)) (q (ReplayFast.packedGroup 6 0x49642818078922b2454568491fa1ee1b9487d4917a1e6461c3739182922b2ba415d8aa092170e3493648e787e213aa45fc6230ed9007e45f83c7003d21d60749628803f242c3cb8161117e007ca8885c52c4a166c43a8ac511ce459c48a48e7922e248428088e70572247a490c63502c224844978931140e564c501492f8f2e589448a49218c6a1e5cb1289211229245e3cb962502c2269448a490b990e21d645f8797003e54442cd85af1eba34242e28ac511da18d43cb962502c221d4485891596925894044809b2409240607a847a91db0244557832714a1007e3c6801f09da14f2473c6350f2e239c280892e91cf13b44d18b3290eb18d43cb88750a0223bc4768a59169121d631a879714be245c48a84f709fa2d24579957715d5007e4ce86350b8a19840b087930f1a007c29e85430ece065c044809b28e210cca8c81130d061fb625686b8803f21d42cd88bf193a26742e287ed012216bc0b09347003e01c404d88e7167121d63f68091133a22fc00f93470b8a166c2d78901132d1fb67ae8aaf1eba267404885c5117e166c2d7801f268e243452487ed10e9267645f85af1eba2cc4a318ef929e63244560899d15ae2d6454e499d965a2a6a490c2b9124226744d083272c0d265e2cd85af057206e448f8afd16522cd41bb89738d8a0c6c4e248e7836a18d43cb89730f4247e48fa88e719ae2e7c66d8b4908ae11ccabb8cd9021603ec7bb4973836a3384642897319f924067ae85010572240419386350f2e2cb46388997171e2d241bb9577141d24065968c7890eb2954563963714a51fb655f85010c6a1e5c5968901159229a45a4887506ee2b0cabb87ec965b1ea4af381e30441007e00f822095832b042808b2f165a0af45aa4b2f8a020b4415c87a923ea31da560c32706422b046734ac58b361714318863517152a6e54d8ac4958f2b1ca258abf864e0c8455f4ac795b2297c18c8ac695830af463748bfa68a22fa4b9d39b0146115c93848bf82c2027445f490d957a0ddc53348bf965e58440b0890d0a0625cc13e88be941f06e43d482b92b0e271441e86c5119631e4af88c72917f18d431885c50cc2087c2cd8797066a322c09283d307e222fc00e93bd169253ccafe47ed8fda1ea40db9587138a20f436288cb158257c45644973921a2cbc31885c50cc205844b98286934b283c15c89a492e7166c3cb951f07a6322a3f6cabf15b62b443f68a6c921b2cbc2e286612c22087c0b0850b12e60a1c6478cfb121a2d2267dc78d0f2e07543fa88be991f5764afe49738cc2323c486c3d507a210ca485c911121a242c48b897311dd33760cb8542991f1714a8f4c8b866a04949ea9337117d244e48982bb12112a6e15d8a9a965f058404e93450b5e584477c9463165e321ea1982d1057a31825aacd0f28e63372597c4ed062a3d740b086271a120cac9368b2f06fe024403c850314a22d4e5558a6715661fb455e407981222ae43d3807911922aac55a8abd155a1b1429c9410965f1e4c3c69236965b46a4640492f926224bc5a484fb09ea2d4cabb8b54923f18d43cb8921123e2d2427d84f5165a55dc5974a5b852247fa506c3d12a29268e92c86350f2e296c27b89a3057228345078d0b09fa2d24abb8d02934718d43cb89a3134a323c5a484fd2aee322a52dcc870572296c67d4c87990e296e22b8eca94b313ec27a8a592aee296ab08c78d0a7951ce9cd87a12c214aa66488501166146a616887a723ea31ba684cf5d191b2a6455c8b5985762aba578c6611df12a8e5ac8af115452d665ac82bd057234225accc7f05a23232578cad305762bc2599cb5905722cca648d4732352343415c8c90a35346a49545473ac822be2598cb3128e6295415d8a4e80f31bd403c86c315852cc65ab8a5d05722cc2b20d1a915b158fe14383c500c6065ca1a56378d8a2712b19c0eb097d58b690f928d0981547e19a878d0f361e4c9f5879703a617c4031951f0ad60b74a1a819f117d58360cc8310abfb0e5cb178334abb31e4c3c6962c96032c0c18d8b0092531dd418d8928aba303b4afe423f847e01baae6c06b2a3d569e2af85650c85561e3d483b48cab16d43d38654ab0b1ae43b3556d85f60892ab5c68505cd54fe057844caa6334e465849c58f522712a1ac79304fa0d7ca8f4b4d969a0c6c5ab4ce799ce50d2635c7a918d5467623684e69d6b3b2c76e83ff1d6934cead386530ca2467245fc21f117d2dc674c84071d152d9e5b384f70a0213f46994b6796ce2dac2778b70aa3f17c41275515aa3e3b2a8d8d1b10449518e2c29618a8c3004499153d78b460fb26bfc1992b0d33a62a78d7e975b343c5d6837119d14d46a889204a2cf26c40488327124944f60cc9632898b1a14262513399524d2c6304fad83a60a227aed32f02c13be62c196189aff15443214d7d99a60ddc5cc4d3997320da46514b458f361e4c3c68b4499330d8c1cb44d3809a0fc20c8c6c307ce06442694c838be2092a4e0c9c104a609ac7264c7580d606aa5a2d2ad04092cae0cb8b4495ab4f9c22e93fc953f12fc0758108898b4cdc26249d58052009c99e8b4891f754fc7f382551f7523e619087ec91cf58944ea4161abb2058246cc32710e921ce1938c8282c321cc0968161268a2206a3082af058a2caa439c16111ce4d14096805d0f261e3490b8aa70c6a18cc47c83a5055e) (q (ReplayFast.packedGroup 6 0x423485b84a71ed554262519088a947153c2ac8624a8ff1164a0644458c521112a39c3ed009b0fcc026844e9847308ca518c30a8e3423485484911ed520ae0d8837900e64c5217bc5e90c49046e41e8839105620b408d82f6a8cb1e4c3c48666a8c304949d6920323f256aaa2fc09d02fd5136038828aa897503c33354338f261e24335540f8b8616f492553bf90024e1c9cac865103d4d2e2df85c524954c9e2e481038f6a19b207ec103000603f2971c59f0b9d459e2c185590bd2208c2e650ed843e5752875c59b28d5439e0ad815f1ec12efe1e9916696030dac5df421ba1d62c0487383f721d9083e107821b20590ac615892e2a2673c2c89951a18be246822b9c5810ae52d562fc8b54926306d449853118e661482984c62f269511ce3688472a5db15eca3f52b18e6648ea938c6d92bf147e62d595a0a3770e249df43e981be0fa28dcc45b2729468e2d2955898e719846394b6b86460c945b551678b4615aa89dcaf30dd21bac85d5133a372453c8dd825d1e5920368b391f91e960974801421d843a203441e512ba34644ac780825f1e2d44ae13b9132a24b449489584012275449620383f922b5443e8928405221d495e1fc84070806456a928c59b0c853e967c78f8b093a120c7d25245a52e10d291bc13125ce0eca902c7930f2e13ac8ffc19f0a3d336e12e904a80eb056c080800b00e92bf666d8afd25613dc68ff8f7109423d8a8ffc4a509464242644c2b3059a32228fcd16720ad46a618d8bf6a11f16940ff46578cae24a266bd08f19ad42868508928a3431694aae5167a2ce097c99351679e0609947dd515397962c1c1938bd2a29f46e412f91baa267099413c8fb6a1e72dc474a4657a5da195a86ed0a1260142be25083da8fc306dc3f050a1a5da2c1284bc05f28993f1612d8dca9f7b3f147dc848f1f793b6625084891db1423e8a9959ca07f2f745ff82bb181938ce7ba8f7f091e3de2106c20d1c42381c1098e0e841b083410c820b1c6508361068e848ae715e42b9900c9ebb15d42bd8581229d3c762d28200841b08347144ef9a4ae15fc2c090909a1f343c25384912201343e874849321c1342e6858df51bfa123c7024d0b9a16129c2488ed89a173ab42498ea29a1319347334cfb8cee1a8266bce6519ae382a679ce650432382a66dd2b10926129c8444cd7841a389a647c8af191719d43504c859cce382c12f8e3698f3395c72e83f71cb131de72e84031cad31ce2cd8c718b06173a61ece5d1cca101472b4bc1a27a2cac06a950909a52e9e73e8e19041638c25d0ce991d1610147484b8f8536320a5c5c44724892e1e13b931a92031a3c4804b59806a37d25aac5791fe92d4e71d825f1c1d2cd65a98b3495eb2d5457a908f07ee425a5aad08721260fec8504b53a34240fc12d8fd4966b40cc841825f1f952cce61e8b1e965f20b49e54b2d987a566c5924b01a1d610141ff90dc95832c0456049a18f5226841dc4b01864e2c02594c5b50cb92b2e2ba8aca92531eac1dc477592520c9c3ba4b058f56196a57ed2511ecd2bd61ff840521090d2e416834a95e741a485786e72161195e3d5865695d71eac32b92ed26012b2e12e95dc95933fb4b1c8f58958b08e40a0838506c12b0e39381390a52144a0b2c1650ead2b065d0831916092afe04a80d2953703ac3484a6b94d60dac1bb8ba694d72f041b48cf294b31d2cab3499d95ea0f9c572479b8b12497a1a3c99715b50d163cd85f1049e573403381aa823706241a3407985a60d1200fc079268e01e400f81610236186c4ce8a53871a0a324cec01f00f2046c0b0861b14a618c44ce946114b2058430d8fad14d62654536c2b91361294e7ae8a51133a3d7408d807911da294a535c90b07c610ea529c9310122299c5568aaf06d21ea45c3499d82c201e408d861b070e29aa08dd3450235136626c81268237046c4ce8b2705722ce24d0d49d0de526767ae8a5102374d1408d8f5d14ce2e5415c8b8c823701e40b0861d14b2294c08d809100f218d43198631003e05843138fad14d60e5c4ce831522ce32742b58ca905ba483c22b8cad2bea0f9c43e88632265267603c863314a6296408d809102c2007c7d6899d0c6a18c43cb8ca9136226842b584572aee043435b950119561a5c7cf4a6b82c2007c1464a538122267408d8079003e058415c8f1d0c3a21cc7d688d914a626545a44a538c6a18cc3cb8c652aee319a4cec11b196a0ae4636411b812201e400f8f5d14a62964557890d11da05844ce839711fe046c30e8fac933b058447f899d14d3074c142499d8c6218cc31a8873156214ec0d788cd107215ac08d87a10c6a18cc313879715662ab4abb94110d862ad208dc1af119a20f443987a10c6618c42b588cb10f618d43cb8ab32aee2ad427c811b133a0b745554a599e3a01e2529cf5d157924364868aae941f01240f6407992ee01e2503c1bf2531280e19583c6934b14ac98449a388b616d43618119281d265e4cb8a6d06e22b2a4d0cca92c0e32b24cec4f927ce4f4c22e86932a4d242ea3295d91691007e485801f262205824cbc36b06ee29aa485c161013a01e60b080791216321c6844921a8be24846804931836e06bc5364079a68a01e2497c315078d01e6643807892430ae464440799eba024468483c7065649642768a5102c249b41bf8627078e0c5455c8b530b6a) (ReplayFast.packedGroup 6 0x216c6a48d610a7614e46bc842108c2271460d8d210a1235ec6894c1b90b635e4210853908c214ec60d49c5938a356a60dd34519ee13b450ad68b16bd271629c853b1af210842308a1507aa216c6a48d61138a14243db85931a264b8456f8bb308b614ac68f8d232c6a333a4e2c5390a764d1467b84ed0f06061c6908b6516be348c193874f138911866bc84211a92358429d8c1b08c2140c2838b651a3233f6b348d2e88c3306c6bc842110b635246b08dc108c214ec2838d7b1a31306e6bc842109da216c6a48d610a76306c6e08461268a35ec5ae446190b611fc23484611b75306e6bc8421084a0f54276885b0a76140c9a2893316bb33d4b458b5c9267352436e8b65268a216c6b0853b0d2e24ccb458cfc96cb4fcc3d88733033a306cafc49338a762d9449993f30f621ccc6b4819d0f3a58d4afc4d7989da14dca258b41268a024442d85371af20c9c65752a78a0613b429b8d3716d25a2c67f4daf9b5e0fdc6d4446190b6358495384611b8621b4215842f109636a46ba857d0065512e28387e89b734b446a34d7b9b8212842528da9283235ea667c7b50c32512c3b347e989da216c6b0853b0a6e061c0c985391a3a4d146838ccf1a7a4d1cb3c86350f762ef41f28543033a2dbcb488d3f0a1234c407d812b0fd22154206848f094236e4b4dc68708e95a46276968b864e35e2667c5390a6e4d14683853b1a3a13b442d8783030e5a2c69f845b16de2bbc1939353138a35041bb8ccf17795a2e29b85390b26116c57751f78786341a6d9c80925d936c6b0c85cb0b3e11426bcc783030e064c3bc91f69aef1e5c22384ea9ae718d4b0c4d718a7614dc2818d149adf0054013810a822300440884d698b3a1b442b5488d9a4e1a5c694485b9a8a356c6a48d6110b611fc446485b9ac215c442d864d0e965a4444788911152230c2ff854b0d41359601f84b307c5358e1ff8d9e90b7101442d8d4a9a8b10146a5485b8812357c218842b1aae352442d847f1ac2356c446c4a51ac5216e6a48d61111a351442d968d1a9d216e42d888f1ab614dc297815b1ac750646a3488d8a6e12e4255888d10d611846b88db91b6235e4b46815b10b6223c297488d8a7614dc29c8859111a35dc6b98d6f1ac614bc20c805f02ba01546b28d6904fe2054a6287712616140c68e4d77911a216429b968d1b665a2c6bb5699807a0f8aa6fc7b70a79017e29d853700be179420f4d4d8f6256626a4cd611a9a162c6af85871aba3524326856d1a9e35b43a58d5a9adb1774b4791d10bfd352620483ff085a5a642a78d490aa60f743268d6d29be1084b4d54df87da355c26a8d529adb35b46d6827729bd5a6e6ab8d5309aa11d2b4cd2a71ab55a5e3668718ad2b1124269487582ea21d26a6cd4d1ac15a3629d85372d190b5633b82d4ad2314dcb4944618a6e14e433a84609a9b3534a81cd4b080a3572953c5370a7219d424592a72a061182953c5370e96122c2964d4d9a96100c1fb96911aae154c29b8d491a9a00e49538d53284a351c253920d1096223cb498d5aa54f14dc29c848f0cea4a9c1e456938e9614b2b48c5831abd4a9e9538460ad1f14ec29b85dd082d5a3602c8418ad17056c297568988a2347233ec7bb0a790b5e33e82d6ad0f1ecc1e0441d8bba1072b42c6a50d5653f2b41c3ab0d9e1e72b40c1e3054d47d628091f4a44f06d4913567f8c6e4c9ab3ec5012c012f7e16587ab17bd59d60299674acf7170c2de856aacf31eec31a854303361142b3bd1ab040959d62d583f0ace7388470983fb1c2959c636a84e8a7730d549dc5665acca0a8ab37c68d05c950762bf941cacdb273cb3489b6acd70a8c15280b5040559a634b80908d0f1a2c343879caccf1b443ce868b09d55996058824cacc74a8c2cf84d300a647aab30c5a10405597e340867f0f39597610f8bf482cf06c41bc807302cd596e39a8362acb31ed491552cb814e4b2ab2bc62f03ca2382b2ac5830b954e6e36586c90ad5272e0dc831913964e6a32dc62908b2196a97fc1b925fd594e1b2926ca20b43f4882848f21c54aae0dc80a50f5618a422c92aaaca31b0c27c86f4ac9f070c3df9240ac9b1b342828718a5ff4bfc064564b85a224a2b24c6352c8f1eec3364131836a04c2973d2e7125159163d68766ac871e0432e56418c064e3400044e189c201441f94c038d9a13a25efc62b014646e2540c03d285929deb208e60924329dc5ef8a810572300a48ac9211229590673284071cad58e62f58428ac6f0fb49eb95fd8b4e1e72afcd3eb0b9556162a885612b0957c6aac85d2991b168411041bd8f7e06f2643c437269e10d25eccc87191929de5ec82d1057629da5eccbd9057a29ea0c8c4f50321577655d82a70c824f5aac2c7312b0930564d882d1138d30166028a8305a23052a3bc5b517dd10462089476abb306e486e55cd83720eda594c1b90f5653fc1db48b38f4e2ca20c8c6290f4e16d432e88b3117221ec0c849738b6a25caae0c55b0d7156ae2c285cb0ab650aaad0c87f032321940c854938b12524c312559d87aa0f442b185550c4a10caacdc04d0895564e3418474aab308842d085ca98a347b435b4a919522556416882c518a12a465488ad0aacf2be41628c5aaabb32ac614836719412a4657482c71521556662295c11a01549e62495bf1a19196632c80caaa3f156c2694f719ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d24336405f8a721de40c981870a6e14ec3c184610d26017c0a5818f1a3a35c42838b611a4e148c5da8183064e4d1467c45238a76063c02f8537029614e468e85070a063144230418f8a4616cc0a58507268a063c31c45b38296148c2839345031e118439993f3032e546c08984d50d7250ac2c685b28a47017c29d85391971063e0a584ed00be118434987830a76061c0c987790a72140c2848d2119ee063c5af43eb8b3e0fb20a5c4611a260fac5db858d0a7e14f40cb87b702961a0c25886b287d714ec02f853724b233e423086930efe061c3bc853f2a5214f40e18b61176a1edc3dd87b115c2349c6928d2905a20c9c1bb83b90dde1d4a0a5c51f0f1214f20a3c14b028d060e07d84ff1831017e0c187e500bd060e02f878b08c22b7c1f587bf0a46195c0c18b5d1a25195e28181828a47017c3d88adf0dba18e21f5cadf00be1e1429b81870a721eec3df83eb1a0e34f4377845b0b6a2bbc32b80af058e2afc62b43eb80be1ec43dd8adf0dba148c3c58461146e1acc2818b5d1a46216c1f585ca96bb140c2588cb2946f28dc23046ef88c21a4c3c181870ef2193432886ee95bf017c3db80908a47017c3d887b708c22b7c34986850a461efc2768b5d0a061ada5aec7830a6e061c3bc85391a82341c69f8b69030652ea56fc05f0f761edc2918adf16b92da629b853906ca0ddc1b58bbd225233ba5b2c755263e561a5aec5390a6e154c2ad8b6f0a7214dc69e8d3f0b9614042da8dbe95bf017c23086830f1632ca291c4610d06017c3c687890842112c291844e80bf2b7c29e85070a0613b49a2805f08c21a4c3c18537030e064c3bc94fb19fe2da40c78d3695bf14f4276934500be118434987830a6e061c0c987790a7253ec6838b6f1a62142469f818f864e47ca0c1c5370a72341c1938b6e80bf063c02f86dd08fe060a0c7d4fb00be14dc29c8d3f16de13f46ab853700be14e45b784610d261dfc0c781870ef21c3c3858adf15de4b849a98bbd1a82119c1b2837723ed2b7e02f84610d261dfc29b818f030e1de429c845b1a7a4b8431a8665177a18646a0861d08ce0de462b405f80be28ee0cd8542946f16342c295028ddf0ee4a4e86ee8c731adc230405fa9f6017a233c52b19aa269202fc86b15be11fc230805f08ce113c22686390c6a0f4c51b858d07c600542b54a3788c2141ca31950288cf118423f805f10d62d74233486b8c7a0fac22845b39b5e10146b1446795be11fc02f850708c23514a158d5c80bf119c02f45b18f1e597a233c4610d061e3cb2f87f51aed017e56f8771089e18d4230855321d621ac29b8467146e28ec2838d430b6616c402f86711a9e17749bc968e80bf11842a990eb10d6017c6af486b88c21a0c342867110d5017e230855321d6119c29b8d430d061a1433884050b722d946098d99003e017a233c4610d061a14338886b0c9a10143298d5f16ca366402fc05f08cd2d96341855308fe0f8c6a9803f1ab612346a344678a6e14e46d08da31ad6038c23391d52d19017e29b853916ca10c46d08da31b12038c23391d500bd2d9640b8d9690d714dc29c8db51b3636ec071846710d62164b47805f2d1a370c6c588171ae92b7e23094fb15be1e5c5b286832bd6139a5b2c7970c7211fc23095c31a2616341f18015177d2b7e23f8461089e114456f83eb1a262d761ea858d07c600545ae4adfacbe1a0c33f81a709cd216e42d8da5081236a242dc405080636fa230c4610a7a216c2308b6515be1e2c60d8d4b0f76358429d853f038634bc68b845b15b9216e2308b6515be1e2c60d8d4b1a920f8c007853f033213a442d83f09837306c9dd4adf88c214ec29c8d4b0a7a14fc3dd81c31a3e116c56f4d4ba9f62d920a3c147005534be697849b092e369a697cda5094236f242dc85b0b3e3572691cd231b4a0fdc6d54d2387fa100c6cf4d139aae100c6a54523834211242914cfd864247d2671d3ed0d9a58f2667d32b076932ce2738c1b833214fa5dbc7b10a792d962308d490a7614dc29c8b650a7a14fc3c687b70f7606645db85cb0b3e59c4b444bb790b635725d9c1c30a7d2d962308b63833614fa5aec4230ad52856225844d0f2e069427547e9889611343c98cb28e770534998446188c214ec29c873b0fd214246bc8b5d142a53ec6894b5d911a14ec29c94fb1a4528563f487b71af24b84284873b08c213b442d8d491ac214ec29c8a15032e06640cd81c50a4214746bd87910f2611e438b844f061e2d7c5d98cf719c60c642544a158fd224ce3db8542911b1ec460d47e98e761fa423094f9268a1cec276885b0a7614e46908a1519ed1cee23084ed10b635246b0853b0a06141c5ae8b65199e35ec6b4888d0e76548c2e58559126633f239dcd610a0e2d746a4885b09da11842818b65199e35ec6b4888d0a764d1c3dd8543032e4dbc290851d0e7613544998b63176e34bc07d852b1b72369c1fb8dac9ad3113c225819b07d6150c3dd85ca999f35846a4885b08c2140c2838b5d199e35ea446c53b0a6e2232667d61915e2166c32286370ba2007c6c88d970aee35b43a58d9496cb4fcc9a28d7b03362d946678d73089d333e29d85371a4e2d84b458cf89837337498847378e6e1cec2b54b5d8a0e140c42d853b268a4a9c5ae94fb1a312d7642d84ed0a06141c9a292a70a7653ec5ae49c58afe122c3a78c8a88c3) (ReplayFast.packedGroup 6 0x1f4c0614a2d8a7214dc5164d29a60a34a26cac3d307aa54fa694c3d107aa10d404a959c94670c9caf1492d87aa0f5c4964a278f7619aa4adc3d307ae27649ea8a1692230f4c1eb891092830f4c1eb8119022e4caa49cc6c526551fee51693d513c513be27683d307ae13bc272819928d21e2c2a045638c5234a2277c4ed0ace15542b1855d09de24e44a087fb27ea4b7451984ff143d2506276802907a2005c1eb91f509de256c2b1855d0aaa159c49c802907a2005c1eb8a1f021603ec7d18f8d09023e22277c4ed12824b6c277494189da36543fd92dd144e24dc2788940944f13cc5134d9589da4fd224dcd950936120c8805131881244c2277c4f709de24da81dc2d11361352e0188d4a944f13e45134f29858a01cc9d34f1b9e523c6c134903a9e53094c12e8f28a5eb00e42c094c325e94e8e2c095f2904f15f433b82d7104e2314a4151618d9e0c32647cc8f11513fce0a0835a80b744e41fb840522c1011602d8044918f16044634ff19fe63fc225fc3d107ae12fa9bcc5670aaa1ad4aa086baa6e71ee41e04a0d87a6283242dc6cf10b546562c081dc941f1e443c4871c8b3316645074fa79f4e12448ca53318e361e443b4532b93d24f5451a4659858a196298fc27100e2453e2fc914e9f4b13b47d25315a60a47da8cec3d307aa4672988c1af139e59b423389b6a5ef027c899493d836a53aa496c93d0e7624b2488c90327aa244296ec5670aaa0f441eb86b5097d291e52289ff143a2904523894313d218a43d383a1027614ec052872d036a568a4d8d34513614b6e01483d1002e0f5c8fa4fc59f8a3722953c7b3070654f47ac51f7a68e00941e8801707aa10cc21a861d013d47d608484c0a3771b34283946888a719041e983d50172114a8cec635089544a60a1936ea1fb0274ace50e793b64f5450f50e38f621daa80bce6d243e03c40894d5b865a1b3c187819924851bce2a7855b0b7a1e12345c5031ab511d634584748cab16d40db83270de6195446887511086233232fc36b0e52197a7f9c37728513fc6a1894289ef7187496045178f3a145c7964f5d84fe0e72796c68708f53bc6a2984389c6719ac336859f256d370e9b99308847f052411f4dc18bea0d541274db99b722f926dfc1c327d936e65f782bb17ad25be2f385e90f39259e6dc8c1c91e725bc47982b912cd32065f28a7905722f5a1e2cc81078936e6aa581611ad530166dc8c049b47368c16782cd14a936f634186ba980b32c46028ab89b772fa41678ab29b7336e455782cf17c936e616682d114f136d631086110ad536961668ad099e34a3c2b585ed05492eb6ae48b42974b369458a4b01975a2c045d2837719e12c061b48b009b5f1544a2c4dada7720ef43ce4dab8a7e14f40cd878d054936a611d80890511369e64d8b43063232c26d2ca5d05962d5a6d1ca4b161a0b4458a4da18d9a46726cfc7970f1a1c822b9cf5d0ae63fcc2b78ff09b371a94355856a9a1b0e2c9494c0585962fba57ccc0515f20b3c1668ad895f32be41658d0c9b33549cab395bf2b0534065748c0d059634026cbc2cf05a22ffa6cad0e1090a43a26c8c5f70865362e2ac84289b131b3c1894c898d9a139a63ecc8918fa0adc6804aa195420ad41598ad0954331f41658aa09ae70a9c8f58ad780ba589a552c5ed1ae5235646a8ad7154932060cd82a695af0ad41598ad6954b2a941658c8085b319dc16c4d7b8f5e19b26bcc637003d2d860738b609aeb1e2c3cb866c87d3186c143433f890e0fa211bc33f295208da6b9d4c50492019c1534d718bda0a043124d6da43e483a6b5c0ad054d35a630c866a9ac7045c6494d618bda0a04a7a4d5f8c321ebc96048e386ca238c133955691c7238c7ea82731e59357636c93a29ab71ec42a04d578b864e6a6a9c55b0aa6172a6a7c203253e012c1524d4b8cea50726a4c1ef054d19660dc837300e619626a3c6c309ea58aa547c3210a022a3a6a2c5292629350e2a885610d7535061688ab28c03097c2bd8209052219443004d3f897a043269ec05929ad00ce25080329a6f156c2a985d09a631eec30e866a9a5f11fc0868f709a530b4422c90dc957f02b455f4b73824a1b64907831303de0cea0c2c57f29b9032e6738b72818b03140c280ca9a4f1e9c41e883f119622d4b2186f48fef0e8c08b87f69a4b1e9409c8529274d348e052947e9a4306e41688d1f814a4b6ca7b4d1d86760c42689c369260604dc9e340c7855e028c0634d078f7a0f0267cc38d2d0d33deb3a93ac99df528c9484cd58f724b8265cc54f0ab61aea659c24718eb019c63a420b8416394a62bc6cf0e4131460d892dc9837343c7194c19ab2a2fca609c90127a92ef604889b52bea26ea16bc0e305ad2ed607194b705ad1d4e159875296df17243344b698b82171c2b54b618f220d7a5afc4352c7210ea597cb2f10712cce13c8efe8eff1dfc5994b5da1c643f42488f7a965b0c94ad94aef96e60c8c6864ae18abe155c2e64adf8ab215442e54a37875a1eec31b879c90b717243da832f0e411f96367830e8f0b2d24333478380420044084477f875e2cb23bcc70b25ed1d4e18b81e5202d1bbe3de85d28caf439c778815d1e4518e62bf941b191516ce35694f08a47037c24984618cea11920c9d1bb02824a640bd803b26f9063e36684e2830f1abc353856a83070eb431f879c8297)) (q (ReplayFast.packedGroup 6 0x26c4191831507a60f5c9ea81b7004a26544dd896b0c5e005c3d589c710b614244db84570815005e012839f036e0f5c1ea873b07a64f5451682b90c5e26ec08c8297137e1b3c3a381391292005c400881f1032219441c95cd06ca06fcaa081930ff1005e012802907a2005c1eb822d27261faa3fcc0250f6e4de438d85c925de271a3a3c62f05720f5c1ea873b137e06dc1cf802500520f4400b87c10ff220e440e95cd052a0d94116929b139e1d1c4a487ebaa824de44db810f1a150a5e09a819f0ff212fc40e81e3052d1bc62ae89b106460c54378896b132a26d41e983d727aa26ec08c83d50e7628b401287eb034a12fc0f182b907ae0f5439d89bf036e0e7c1e987fb103e065409c894912ee112a3fdc02507a20f4c14b862b138e172457a47eb87aa0f4c22647e98fae21123a3c39f027252d2378c453136915762ae86ed93620c644d5455d93620c8c2ae831512d607bc110455d8aba028c4ca455d91fe26540538d95136915564cc80a3014e240c6ca89d8897f1b3c1884441838a4902012c0250dda1bc44b1855d08821fa42b38555097e1acc01483d1002e250c08580fb1272233a378c6ed01220f4c1eb91f5268e4f544a18d29148a27a47ca891a8ddb110437887eb0a56236c3a393150dda15743f486f101220f4c1eb8a3d23ea18a49ea892d151e278a3a3c0910ace155425f86b30fd2110434b852523191bb63f584410a4a1d1c29580910d2e1e842ae853b0ace155425f86b30de213bc98a952311b61fec51e86290b6a371437648db87aa0f5c39d9129129d1fae22080910d2e1fa42b38555097e1acc8c6455d87a60f541eb855d142a47d22aec4410fd2159c2aa84bf0d661bc404883d10aba0f4c1ea83d7143a27bc34b873b22fe295c50c845f0b96285c9a388ee88831fa43788091097e0f541eb899b13e228ac39d87a1144614dc39387eb0882284c2298d95233a267c4878a25057a18ac2da91de88831fa425f83d50ace155435984412cda45ba220c8db0fd2024425f8a2b0f420f5c1ea86f113e21cec511872707a611048aa850f22b1110625f87eb07ae0f5437889f10e76288c29b899b012213bc1e9844107f60f9c44e8a1f11924f5437a89db064224da46dc4bf07aa159c2aa86b307a20f4c46d92a08fd70e7c4d847e9897e1fa41e983d507ae1fac50a8a13097e115422b8a25260a243a3f5c4bf0fd20f4c1ea87eb14264674a9f8a2508b6243a3f5c4bf08aa115c512890f0a1650023f4c5670aaa12fc35987e90fd623e449a83f7092212fc014801707a6042c7c949358fd20f4c47c85670aaa12fc35983d707ee457a47cc7eb0fd212fc014801707a60f5c24784a707ee042c7c847eb8fd21fac2b38555097e1acc1e983d507ae236c0df93470a861e3422588f9087e457c244916491f31bc44f793b12b391fa63f487eb0ace155425f86b307a20f4c1ea83d72252236c8a692a12286143c50c8435233a43f23f4c7eb0ace155425f86b301220f441e983d507ae1fa447c89350d2e258c64a8527228244bc22f843f146a285450e493587a20f5c8a691430a1e257c2958c9491f3159c2aa84bf0d661bc404883d113fe27dc34b852522991fa62b38555097e1acc378809107a20f4c1ea83d70e761fa44ff89ef0d2e4a82477c3d307aa0f5c2658a1512b628744aa88f912691fae2b38555097e1acc1e883d50fd659b489b47eb8ace155425f86b307ae0f5446d917309121faa46dc4bf2cd91fae1e883d507ae44d48b8848f22e91dd63c8876a8de3236c01284bf07a60f5c8fa934727aa34a437890e7126d1bc601288db1a520f4c1eb91f527aa44a404887eb13621ca41d7836b0eea1bc40dc81b711dd1bc634b87a109de0ed45b2883d0a4a232c3fd86f091b7236c4a44941938e18a44da47eb87a60f5c3f593d523e91fae04883a1004a12fc51588db12c625044f4912914821fac19e93471a52291c48d47eb8a6e1fac27783d307aa0f5c229919d134e291458587a7114221fc5de8a1514692c2e317862b143a4674522494187aa0f5c392872d2996290246dc091004a2c2c4a088db0f4e4b724a0c3d507ae1c94396851b1481236e04883a1004a2c2c25f8a2b23ee1fac1e983d507ae250450e8453233a53ec4d38a45142a28b4520862b11b628d24a0c0251616250496ed315148925060128b0b128234a448d49418a7602440128b0b0fd60e843148137036202949428941128547de3f584ef07a60f541eb852714824dbc28d94fb1a524c540cf87910e4a287448d8a4509d614ec31484590f4e28d4ad088a096170dc404880250f421ca409b84bf2622249246dc8db161547d625f84ef0a162832873c091097e243c51289db1f2b1e9c2da8cfc9e2b137c36d499b812212fc1e983d7133500961e883d5086a00942194bbd88be583a4cdc6c30d8a439a3fdc3d307ae1b0c36287fa92733e7c2478f86919f0f4c1ea83d71f2a3e5c21f8f90804b009400b91ed26a6188c04f487787420e944cd44bf897e0f441e9935323ee548ca8747eb87a60f5c3618938897f12fc4e747e39e2a47d225fc9251362024419387a109de28342b385550d6a140c4dd84bf0fc61fac43b88cf177a351c8ce89c6897f13bc1e883d7097e131c28180f913760464a8352db865202428fad0311f92097479051b9a68e18927d1c0ad1a913e2616791b88187) (q (ReplayFast.packedGroup 6 0x3fb41d28537027207a431587ab260220f442088391196065408a830b06260c5435f86cf113a1cb44fe87ed9a8e27ca0f4c92d057207540e881e9063757341d987a9062a458452141e983aa074c1568fed13f224b441c882d279623544c5411b925a241c15c894b0362028c0ea81d3055a3fb41d281d103d21fb429b8139117e27e44f28a430e5a1ea418d86c52b9a210408d819505e2406245fc1390a6e24b415c81b1014607540e982ad1fda0e949808841032a22fc4e88117125522fe49682b90c564c0441c881911c249ac41687ab0a6e028c1d293cb2466256c4bc845b13051fb60f4890712962584395892d0362252c15c93011072206493587ab0c560ab43d881d503a63fb41d287ed147e27d44f086c5045e22744c48725117d1fb615687b10ad2155c399876b176e150c0cb87ed0225258649682b903620ab40ea81d31fda27e44f28a43026e1ea418d899a83d307a42fc892d120e0ae44a589610c56116c9754961817a264c4a589609327008c00a88d5013d25861568623121e262a0f4c907055a23a40f48993147107a64838961026e252c39581e89327258409b853703d2270a4b0c2ad11d207540e98fed13f227d429b813903d123a63d8923e8e5724b415c8d8e83d306c44a5892d05724c0442080a3074a06544c9892d057218ac0d8894b260220e440c88e101460a5442187ab03aa074c1568fed0e860e940e3892b124e23a41178233132a07a44ad88df1fb24314395896093270ab408b811913ba141c5db4907817a23540ea81d3055a3fb44f58023002a027c483897e929749b44a5836906da23544bf494b83aa074c1568fed24da27ac46a894a92c315ec90e4343868626624a1c5af244d235646a82ac920f0db448742ad8046005448382511286264c4b58993133e250c4e6890724da24b4982859312c208bc4f5894d13f227f415681b30c5617f42da8aea92c3155c2b2890704a218944c9899f1286273493681d31f6e413c13585fd13f225845059363278a4dd24c9c943120e264c4968907134608bc0e9894324da40cc49682ad055e24224d1c90704a2155c2b291b9120e24b4936899f13d60ab40e98b34933f07540e9835b032e49ec1ae4943939a241c128926d03aa074c1ba837912863fcc4a8499b925a028c1dc8841074a24fc08b819500be4bfa4c1c83f116a21043eb892d03a62c144c19370932b20e440c8841074a028c0dc88e105eb0bd40ca490792ea26544e68a69013a1e940e9828714d201c44cd89470366241c4de80950c3a53ec47e89c31a4626ca4cdc377128d266649681d503a2074c820905b0522407a4cad26d135d25ee0ea81d112f5264e049890e930717e4a26497b865a45824b5c09f121d23fe03888fe92c7074466b495f84a2008c0e9801525ed256e1a182f105e64a124aad65b0725241605292fe91e32424482836911e1253e0ea81d32a69252e4a5894506d225f24a5c36706e625324a4c5011345250e4bf8a1106de27aa4a0ca2112ae260c5028a2900e6349249cc5090a7924deaa0833a8ac706e42b1493583365812496c993124b4e0c3c681d303a228ec15049218bf244ca488ccdb1e75243e0e9890f1222246e78082571f6d244612982691e2d243e0e993cc920f074c14382850bf201c46a2490396de35e247fc5f91f5923e60ea81d3070e3fb2477c7330ed5236e0ea81d3070a3fca1f4c38d03a60fa246ac1d30c460a1a467c50909851abe0a686ae90ef0f9c9cb486f89aa2aea42dc35f06b617d4a6d48278df61c1c3ce481d8946124487f47fb8f2e1e3438c47f99f163e3c7d28fa68fd7545439dc73b08060fe47584747802e1ce439e967a8e773a7c1fe8ea08caf195c89f46f186e232d2376cf3b2236056c7c146af83aa074c39f83628acf2354490455d9a02365c6d28a7e8aab04a473044ef94920eca229c7ab10dd102e6d18ba487a7005c35386af280d0f463d589ca804b0cc42e48222802f13bc5068017004a0f441e9950f0e2e064e73b81931cf10f5e13e93b883270fdc73e40a796a63a1a00bc017124900a63da85c91ef5005e0c98d95004a46ec00b83150ace00a417486ed22c2078c4d8832312d626ec4da81ef132a029c1eb89c705764bbc9ca92ca87af00941e883d30b92543a1eac073045e3c4a14bc20b1c4d064e0c989b1064625aa0c9c017062a0f544d8831913620f4c1eb82971222102c9ea8192881726c4229802513be285c367930f146240ec95585af2c350a5e4d88453004a0a5c48389d313de1b3c987845707ce34844fd4297936206dc1cf8453004a102c4ec8903014a115c1f382971a4203244f382c50f6a1724960861d12f5102e0128567005207bc20543d587aa26542ae84ef141a009438582ed002e1b742b3802907a20f5c17485551ca2397c72b88271cd115764ca83d507a20f4c57a8555802e00942b3802905d223fc6ad8a6c88170ba48b043d59362005c43b802507a20f4c18c89d3120626642aa8297108a116ca8785c913cd0a5e0db80250fa646ec4ef853902321f0409d813713c644a44a54193804a114c4ec81932cfe279a0c9c90308b200948dd89df07ce348200bc9b1063226ac00b88ff0b26009200bc55d13620c8c18a86f1002e10f401286cf07a60f5c9ea83af137625ac98789c7182a25043d584592c2a22e432e85af2c36009200bc6f10aba) (ReplayFast.packedGroup 6 0x197649680a3017a0d943d58a6d134626020f4c0bd0a760e342cb89af125a028c15e862b017a0d940f4453b8b2e073436089b3139a14ec0d8892d014618ac3d1865d135a1d563948137078e588419589230122244c4d4465d925a1e8c05182bd0c5619143aa897b12d2258c2d7865d117222c43eb8819127a25f4493475592d22b844b146c1839a05441cb80bc83d3576447f940c839b165c05e8365039a07a4360837f11f228444d18a1a8d83165c0e681e9017a0d94360898113220e0c4d1897e8d83165c0e681e9125a028c05e836500e650344e680bd070626ba0f4c1510c8a02f41b2892d0046074c00a8919070e0e0c04f88f503d224248a7933a839b23f43a18151125a165c31582bd01464a0c4ba80bd06fe07344d94673817a0d944968a0114220e241c889eb12fe08bc9df88010826206c958882f279228222cbc9c31616074c2cb8673040e1b043aa82510c3640dc7e790a30bbe51ea3aac92d0046074c00a809f0c32203447a898126b225fc21b8413270e219c3ec88448d8319cc01180150d82027c49681d3137e23d415c934512fd19ce496828f017a397449f838d0ce623cc15989088b2f2c2c2cb46c18c3a240c6984673925a0a3c15a88f28b2f24b40e889b311fa1b040e6897b004a26a44b481e5056a389a0e6c92d0c5e14ec4a381b1139a02f41b283a5073a0e5c4d78251067a1abc15c87a526ea26f4420883910761c9c29487c9106e219440c889d11821d542bb9321261220042cb867303991b0647e892d0c5e14ec4a381b1139a02f41b283a501221e849a2839d072e26bc128833d0d5e0ae49ba89bd108220e441d87270a521f2441b88651032227446087550aee4c8498488010b2e1b040e64b4992f21aea594c67b1e7e0fe47a04b0ba68e270a582c0bd06ca24b44848a09052a27aa575c58916e92b062c286ba951f160c312405180a2544a415c529105505360a6873f27fa11e41af4a6d80e60b149a04a69942605e22fbc06d0bee092a52bc0b70055291e04b80851395291609c929d2bc2578a521d1f90ee259d2520c0df08c928fe3cb878d0e35030e052811910ee030a51ec5030a8206649dd4a35836a49cc4594a31807e03ac259810e945f1a0c25892a4945b16840e8858514571c148fe965f145317d42b54a258b4657f2511c80b03d6003414794aa802f005c6784a21802e366a50fc0171b691bce00b86f2943b005c9c24a19802e355a50bc01716d1061e00b81868e6f005c39b4785802e1e120a3c017028d052e00b814a942b005c9274a13802e4e7a506c0172695281600b940e93ff005c9cd49fb802e4d324fbc0172d0927c600b967a9217005c48549ef802e53f24f4c0172811279e00b8cbc93cb005c9fb49e3802e501a4f0c0172469277e00b928e8103005c04049dd802e4af24edc0171691276600b91fa91a7005c46949d3802e49720c0c0170301274600b924a939f005c8e449cb802e472a015c017005515ae00b856a938f30dcadc49bf937e094c9ad49bf9f76095c78149bb8e96180a3e6d1e90e961f343e888af115a1a842a58fee936f00d44dac677283926c60db92369357147c5af49a78f2619b20d1c1a30f3926960ea81d11b1113162a984c493470b44594499f89124bd24cdc3af1fe126661c39376932b0ddc692420b8412082a4c9c7a71a8d26362ba94e0930706e45ef497d856a595a409c58521d51dde03188128e5b15a43bb46d18da21cb2002c25f000925e63db893892d700e48ca49618a0a36820c2c031030900ce2be803292b706e4b25494b8a0e338a49fd53b12590f5e03183d680bf017c6c9492b80be354248ec017051e24b495c49138746568a03ac02f00e913162ad84c4921f13dcb09490789ee4882478c315227523561d78ac0917f06bc4d24813a86a588a3f6c32718d51dde3699350899f0944267472d8ab655da395c3272b7500162bd8004839b073440945ff8c3210ea2eac31923650ece3d4959e86870a5c705431b8af217fa156c92d135a08bc4ba4295827617520f4c92d03d20ae415e8a0a83d3244c49640bd817a47b4156411b83722baa05ec94711aa02f40ea81d3055a3fb4011801524da046c47a88f112d5046e9a982ac817b49b44a580bd03aa074c1568fed0046005446a809f052a235408d890712960c6c09c8537125a0ae40d880a303aa074c1568fed074a0d0c3e0819503d220e440f883112f257341d992330eee0bbc470434383aa07441a189791aba261408c891c8687045c48e431b817a008c00a8251013e0d0a08dc11b120e252c05e8023002a235404f82ad06360d0c4c4861911d10d0e0d8892d0146074c039912b27850c6e15681d503a63fb414ac90f12f907a649682b901460e940ea81d10f82065441c881f2b9a0ecc3bb87a9062a0a548b089fd045e263208dc92d120e0ae44a581b101460ab40ea81d31fda0e940e8811b1aba07a41a189f9145e04dc29c872b0f8220e418d472b83aa07446ae8a2f023224fa1a1c1d503a2357449682b90362028c15687b103a63fb41d28569004e1eac980883d10721cac465881924d60d0c3e08135026e27d439981130ed64a942568bb6868724b431581d503a235740e982ad1fda0e9408a830b06260c5435f86cf113a0d0c4fe81d503a60ab47f687ec83d307540e8811b1aba24b448382b9129606c405182ad03a6)))) (q (q (ReplayFast.packedGroup 6 0x11f2316d1f9288e0cbc90745698c6a113c3b8915687eb1b3c1fa455f814a18a47c445398afe00d4a0b927f118a2024aa145378b06234c17b4491874e356cb41868d1451118e70e8e0f0252379a230c57b03b5107618a953319e50fa64ff871c87c301441f843d583a21d643af860f255a15aa0a9c7b70a0e5a5a06dc0db02a604021d2d22324310e3e2ad85530b9d0e262a985cc868332b41f38ca88527162414942f5801e4d2216bd1db10d20f820f3d20d108e035c06e86772a9a15f490681e710960c84a2d42d584be5292158c2ef05ad0ab6049809d15250a562d085ce852717b43b2827f0c4909ee018941c801710740058460846715fc67d42318bbe4872117c27503b6201440188af114e1a842a591d683cf483401b884e83cb53049d141d7864a33920e3c7170675059e3568bf8826b11ec341872f0ed5030e0da80c282371ebc8df40e18c1618542b540c78c1e187c4ff40c184fa05cc8f2405f81be124423140258afa12843a591c50791008e2c2870d24bd007600a81d303a215940118557125a007401288fd056a017c4ba80c1135207948098faf04be097480d8f0f0c4a4d1c04f40c183aa07446ae805f12ea007449688fd056a15a40ea802703a2074c7288e0b1c6e389c0eb82ad045e08c40f3949b0d5e11f472f405f804a273447e801d03aa074402f80c1135235744bd89b90122248c3d0894319ad030600e892d11fa0ad40e881e51c4d017e01289cd003a24b447e82b5040e02f41b281d1135e06e43d295cd108220e402f89ad01820bb41998752818300944e6801d125a23f415a80a3074a07540e889a91aba26e429c80c1018e0a4ca0886bf062604540ca83411ca1031e00e892d11fa0ad40e98e36818307440ea89a91aba26e429c8819139a23ac49680a3074a15a42ab81c703a6404c80a88e104660d0431687c1022a03844d280910d6a407433b94ef0d2a1ff202fc6af11b626f41588946804b00948f68946804b0074063892d11fa0ad401280c100be270a012c01d125a23f415a88eb02a202f40ea8023038e07440e98015013e25d44af8efd00e60f543b281d71e263c3c78f8f2f046207940f386770ffa0b5200ec8fd003a25a406380bd0046074c00a8025023625d44e68135135e0e0c1c782ad128e027c0398f12826b04d43d587a91386024431a85c91af504d61d780bd06ca07540e995cd107220b409a83932cb6065c9f9413592ea24b405e8389135a4f2c97989bc8237007401289cd0236270c060c0bd071a26bc1c889470c460d9498188410fae06e449680a31f5a01c4060411b818e017e3d7861b23dd009649682bd055e0ae44ba89c3135e0fa44e6401d92d2007449688fd05720af44e18025135d007647e80c7003a017c31a8d3080bf017c00e80c704a224b4051843d017a0d944e189af0c561e8c0dc9301108220e44218837103249ac470811b070a26b43948135125a0e940ea81d10a6e04ec44e819505ea1afc08a83131351046e3a180bd072e251c19e86af11ca4c844de405f803a25a449680a3017a0e2c1bf802500be270c4a389ad0c561e8c0d88754803b25a406380bd06ca24b400e802502360e044e18975135a0a5409ad4fb1379046e0128743017a270c4ba839b128e1e8c2fe86af105626f2012c0c703a218d40128cc50b5e0884048892306561e8467e89a8803b046c32280c7087a02f41b28023002a4d1ca7d809f003a25fc4a2898903721e941db89950a521c9c420883b26ae20dc460932124361fa200ec7bb29f64d1c31a801d12a2282409c852902ce1fbc4419321082628ec227401d817a1d0c1cc836503aa074c0dc87a5076e20ec460827b12ba0074794855f026a1c941b1455fa29e1d5a00ec7bb0e8602f41b2801d0abe14acb3c853d25aa250213dc1b90f4a02f41b287bb003a157c13d87c910561494b3c853d25aa255a13dc1d3229d046e3a180c7017a0d9449681d50aae15940e9862512ea44cc4af807102ea0544a7d92e124fa1e7c4a788010c5617f432e8fd520be3dbc85a827b023603744fa85750a4a4802400c0bd06ca24b45058a3913f206e459783b68fd353248e8921885eb0bd446f47d98e661d9a360c6cd0e3919ce27c95b48cbb2c144bf45978a5229120f4c7b7089e112c0cd85450a0e0fca063c8fd03d2031a29dc11308510ac629480bd06ca265447f87c883d3115c4d941cda94a4744a1f40c7818e23f42cb89af125a0af405e83650f5657343f48840818f07340638947017a0e041c581c50b2e191449685570abe07a42e7896312e22594158896c83d3155c0e8855f044a4f8c2e541cd925a23f40518597057a031c14786452b4e02f41b281cd074e0e3c1c683830f66254c4a2894d052a08bc4ae93bf24d61ccc209881f0f3a496428d886509ae4bbc4ac41cd925a23f40518597057a031c31580bd06ca074c0e6895314020e44aec940d263e26020e6c8fd0b2e031c05e8365039a268c4a841cd8e8624b42cb82bd017a0d944d18672818f23f429d8597039a07a432e86c1036224b405182bd018e260492c80c9125a18ac2b485570aca157c3e987d710be22e497788b3130a141c4c740c78f6600742af83f1074e06c449680a3057a0a3c32295a70c5615a40398c51018e27b43e987d710be22e497788b313e627f4ae786cd0a0e1e7439995c28d8324b44bf8c5113d5) (ReplayFast.packedGroup 6 0x25124a9c6cf0e35253e05f8e90924f242431242c7ab8a369a137c26f058e4bc2137ca5505922d5a136cac7064e0c841578c6e84cf1e3c346830712de15aa069c78f0356273cb3b40998132099c711826f1c2102660698099129e09b4331895684db253c2c1809904da10c413380d304a256bc49382a32c4e24f640989d6924f160c99a893d124d253e136843104ce258a12cc1a1033605ea12ac7910f121c6a04cc26d04ce034c4af85830b420964331894f1c22198c0698637075a168405e80e12cbe1a1c136861900c2160c218826704a209544a9938112b202640d0819b00960a640158b9b1f7a04f4aae495384da034c31b806104ce09446688f57098e254c4a6821f1a0d09664af85a10b0609b4218826701a60eb412882590a6e172c33795ae92c7386470984051c41257e136843101a6257621787712cea543a4acc637017a4b6400b8d6102822e6a4a7c0bd015a253c00b494d929a0dd41b98bba92a7099c7ab84c715660b045f4494f8c6e4bec5958b9b1ac1253668283791755096605e805d02c2179c12c49458f2e1e3402e81610bce589c510871a91f755541b98375170109b64a6826784ce09b44a243c5824e06aa136c0d304da0f144a788fb0cc6254c4abca3b23d5254e33185831ac218dc2f680bd0b4215ac66e8b9a92a318dcb2343c584da17b406980bd04a20f14056892712a2160c48d8624924f02f4493495184ce25442188ba092370eb414d85a112352546069923907890b86170856a9247085c74c43c584da17b413380d304a2253c2188923078a2e824a1c2a7127b066c9f949279ae60a9c30f816113be1a944eb492384da17b406983ad017a094414d88fb0b061684312891b8b9624264ff89d291f7253c218826717410f162c18625078a08849f98bb703361c5c0b082a6878b31cc5a787b307890f063af965e84db099c4934259ac4e169451089d681a7094406983c104b209b41d3926126fe1ef49c081971212555c47d962329b6018c12391e52462216c00982ff0ff924261e088fb102e253247dc3c112a63842136c3c112460f041368817123509b612c88fb07820944136894312120344155425991f60f0406982590b06254449e891b9236254e12a8e08927b094449e92672669096647d83c101a60944aab825904aa09bc7e18d8512a509661e0955711f6034c1288d831fd609647db8953ac46536c2ac85510bea208c2e549518782246c12a8951102e38224a8c25101a22a4a47dc3c111f6248e491891b87823842136c91b04aa09b477d48fb8782254440b843111f6254c2028fe904aa3f024a9cfe504aa3ee24a8c3c1129b38441368dc887830f0413389448783099c1e080d1102e249a1e0c26b04ce3a6c93683c0927b09442f68249102a0084929893d26690f061e0825304ce034c12882ab1526087c71e89098cc220542f68aa500d624221e0c94f04d6099c4a6894f04d6094c13383c1209d253e13382691ba524f6198832b02c20e9c3d987fd254d246617d944681a724640698e10923324f4069826b1232253640b8e9a9233034448c49478cc2242248cc93d01a6246411582211c2209444a1894584d63a6a4a1c5a1017a20542f68583003201ac124856b235e1ce41af4941a68e2a4a49fc4a3290924f60698e1101a6249e1298e3c878341342189049080a23ea069c25504ce382412883c1124e2054033881701a50f0648c83c1127a172411545d98bb21c7c2c489fe927b24641e08251124e17b4124881500d605841158909817a16fc2c18663173615aa1e0c9270bda205c13682671212094490b83c12d0e1ee431289c70b06162478486e71e19249e133892384de388a48cc2510556341c92949099212099c12a826f04da3ed47f188171dfd244e074802a92133f74129826b04d2410c86c88171e65240e2c684b11b7923fe5598a5101f6299a47ec1bb028205e247cd1892316193c84f48f58f5a23ce4e8876691d757ec61648e58e6e1462122c2db048a00aa07fc0ff28152386783900b1fa5051e0a3851e91b71d749f548d3a946172a460c5bf01c101b6044843700da0a22459c7370a3522c63c587970cd51fbe7ff8ff91ff63eec802850f0fdd227601787df0f9e554244dc505110703b4093486d992213d45514867a8760762065cce7169a032a432c7510e9e464a014cabd005232d242fc2b50596318242ccfd3207a097c85a452f8a1a14ba428c12d054e289c5494847982e211a427c57f2a85211e9ec906e907709a441d480184a244cc4009296908709a4421483b9086151c41d4845a44626ea421c0bf00624edc03b483b817e0164a3a8076905f10fc2878c4c905719444dd4077806201da40fc6cd2c2d0fa60c383e8903742b43a590b0903325e42e94801a7fa39c23fec68d05cd14662f98428834714640d143b982ce274a10ec21d07711fbe2bb874b0399148639b85208fd315dc3a58c8f13751f6e15a82cb18fd1f061d487470f39040606f815b005e0b5c3ed81008a9b19d4a48400b8aee17741e6850f0cea226c2a6885910da002a0a4c149005510361f3932d10a210323cfd65917e91d5e29f853d033250123aad12522711d4e5e08c788d5f047407b402985960b441628bf319a630c40148d791a6100a616882b9058a334c636802918610d76a9b835c8d430cbc5f846958b064b8a32ed3ef023a)) (q (ReplayFast.packedGroup 6 0x4fac6d68895134e259c4de8adf2bf209342a9838102da1b6a4c4cb2f0f7e053c1f083ad013209440b083c7043e0a8c1eb93eb00c236b444a89bd12ce269ca748adf2bf253d42a9858507020e0c36d85031312264461a4b2f92ce2ca64de95c6934f259c92c89bd04a236641378501134d0f864b389bd07c12c56a5f8e0e937f597c4df4b0b82820e52582c00f25452b862e285bf0f2228344f58398944f286c1104967829e172446dc25102c2289a3b1c58319de4ad43b18967074e236a56bc1bb0731236e46d8cee94bb0e9c0318a5c954b1d74639879c94db160c4ae4a5dac4636b246dc8db2521017602e8a62948b16f43e089d307311bd63d386f4937b49bc4de4a398afa16045aa90108e7316143ad95f88cf70d8c39c867a94371684b3b4a158b065954a5187630eba57e228dc3d700c62e3c337446387ae19ba135c46304d6146c74349f5853608824decccb13791cf639c873d142d27ae1d4879d246227aa274c799034e13a24eac0e113e64e224d3ce1d04d63b7a4d2c73906c5263e2018e7c930f27fc38c49719eee43c479a90ef020243d24aec96f0c491ef603f8a1486ab17d41aa45658e7e56b2129c565208e094c7f1456584d656f2136c88104da2a9a2abc5891b5e18921dcc61f0c1e090a134c5650aae18920a7c269029e19a20e0c7bb0ccd053e1dc81c1029e30e23d9d20f15750ee613487b304a20ee21aac35504910ee63de866d077205824a2c68725491ece1348619013209441ce934704d1110e1b183988383034404982690cd20344134861904d2110c0a78817013209441cd81c1150e020c0478b2b07f6331406a836313aa02ac0ea802a888702641348251299d0fee3c489a687eb35b490143e1aad256a21dcc331045509a69a28268860701441f94269829e485c13480d0860339cc1f842ada9ca0fc2134c269029e4b24112822b06060c044e082510456089404c83d70f620ab2180c09904a20c02181c78f03a2053c1289447060600f421889c129b6588c2ac855107c60ee419a4303829e59cc1fd8253102e25c2134c251029e09a404c43018eba1d8c156c78f06060cbc0b0879c84d30ab41ce4257a88a066c8ab85592ced053e18089c1029e0944180894512ba1ecc04c81ad075a1d741fa8a1b0c7e263c1dd826908860f844c3825684d30c04134495d92ba26924a2c94512bb0c049178a3904d32574218825793ea09a412b8e0894730c044e04945a68a25121fac7b306020eb404c82510eba1d941fa816105460a943ce819b06064902514c2430f39284604c825114221ecc3ae8a1b875a0a8c152804b13f12846a518ad72cd5280602582028587280416082c314b926e62da809086034d144d283010f764b024d2c251029e552c9a98944931f18fc4dc494584a2053c4d2954a89b300fc8e744cf89aa4f5a180c09906021d943ae876304a2263c2f6814f051e24b41d686190c3e133c1c194c5003200840588a110f2e05844a289df0ff62e441dd82e3035613643484a11851e24b41d6879d054e090c2d48202899f0c040a782510c324d4caa5430192a20c040a784ce9403292c1648b148603280412880ad1ae60a6c6628251015a35cc04c898f075a28040e081ab029e528c18083c694170a641894a098c6e0a3c49683ad0f6a27fc3ce4a01813209441ce814f12a2556caa549fd86322fea4fcd2ad040524fe2c0893e936726cc8cf49f59b96094c6e449f38bd227ae39c856a829f053c6af934513d51b569c486d50ad527ae4f5814e93db2abc5288319155527ae04c8251139b4d1c1ce49c786aa0e524e1caaf01222aac2ea8a5088d71a449e8846b024d26fe34384c693730a3c49681610c76288451f467b8e7a15aa28dce0302523b7a26fc4df0946129487444dfa1ca129c884435389423df2138ca2507e1090e36b86d30ad5053e4df83c7137e496433d814f23cd05b62818270829f08940f98251137e0cc40b088950cf60264030814f02da0e044e189c0829f09444df833102c2018404c89b9044a4e6433d809f002600f44ae81f307760cc41de8895075a0f5c14c8dad029e1b6c2d88242829f135c26f81ab06a6053c94b851a84e32624086827093870eec1d682991b5a53d40d585611e29090e2c78bf904860e6a2f9c5f30f3926fe4dc95c6937b0944aeb809893734924112867b138208ac04c82512b1e479c04983d7073a1eb41d6829b0e121d9a1fdd67304d60fea121c28f125a0eb412183530ad606ac9c4812684e330fc77782711eb51c2637e87090f3926ce25384a5229526be79a82691fc1269612889a5013119ee9a2822503e208acac7867b08620344ae3467b8cf6571a4aec1ad2cea26ba33dc9b3075a026412880ad12ba553c1ce875d0ec619ea4d9c29b0c82545c4d7d67304a625c233dc97d0f3a1b3455d96730cf609a459484011bad26b655282a2935317b42b549a5aab60e724cacf1b1e0a095c7df499193222acc1648cc2932359a466982c915790f168f0817102d60f124c7c35300d653124c4c8ff05922eb24c2c75d0ec61e724c0c33512fb1c0c38a879c92f73a4474683f71d1506a60ce81a901a925d606a81a9178102ee03380ba87f73ba475583fb1d7525c671f8e4107f6392a4b6ce991d220ffc746496993fe1c6a4b2c19b26f5257e2d689d0929f253c79d495980c6216c12349458c7e) (q (ReplayFast.packedGroup 6 0xc3cb1289ce96eb0a241278b6f85120d341464b69981e2ffc1938b1082db1ed40ea866102d92d964ed968296b71e845b249fbac4a27ea5abcc0f23522ffa5a9c387049d2d2e510871c848302f412083608eab1d545884b1986460c5c5a542118422394a4d7c9af16b527f64fe8b1885c306cc170447385c611cc17242e18f4a333a120c24105c20d7a378c6f1193d272ea2382248ff7272c27346f38f5e1bcc333863114421fea035c06b049d277630987af13ba27449c44b0da1be50f47bb4989a67e4a8a36ac6d50f39261e6188b0d1849259e1058e0e852f18dc847420b852e082c10a8e28829f27fc4c387590f39022e4c48967029d01fe03f808b0055296e83c904b222e40947f3912114b63e0a5a7c3512a151ef609187bc963b0c8c18b8b1c969b0dc46204b2facbe50aa594c32501212c961b48c42961b0ddc5c24ae18f261db256dc3ff1d792b5e1f38eb088c7118c748495592aa0e72553caa718920c8c5924aa7864a55ba552cbcb160e0c645e34565a7fa11e42b24a5d83fe29163c792ac942335748fc93d491fb23f41ca4a098cca4994a8c49f192124ada4e3c2dd0665270e1218d1c82031234080406f833e01bc4e749c1972a0dd45ce436d86da2e524d9c07f011626ca4dec36706e62e4a4d9c3ab139e57fc01549af980e0c74670475597fe0c645fb441d883a4f82359d65f0d65016e3aa89af00b644b41ff9144935f495c1fe9130934f599cb38856a933f0244194832516712656831906520d64164833899f1f9126464ff87c09313424c84383f92139259e20183fd2109255e25189b291c739f446dce77080a3a12131c8db1c12098c70848db84be09d471e4881896e1ada3dcc34d15ae32ca3b1cf4b200609cc88f46db9e0609d479d451b8a9e156c359449187fe3882238ced11d760ffc77443e187c23862231ce8d07fa3a52221d05704b6447a206cfbb04c63f9a1f0ce1d07fa3852157c5f5049109be13782af17460dbc5d843a7875615ac121868d02410e0633b900486ab09cc79c42c784ea09dc79942c5a0c23f2413a906e858733dc6ae42c180ba321215fd20f19390abe1b38375175109be1b9837906da33b2136c05d262509ae02e826b1f8a09cc1308fb28183094495f80c084d701749e6426780ba238c7e58f2304ee420a0a7d08b07ee4252060c05d1b0e36046b340b1806e3d3a04cc30f01821e2c3cb91c280bb094404c814f137a0174058826724a62d3c3b1826b04da0cb46398a1084db09ac13389bd0162094404c814f00ba1d8c5a792530f7249040cd8c73054909ae13389bd0162094404c814f00ba1d8c5a787b924a60eb42c1801d0bda4cd44ff8aa484cf02c40a7805d0132094413383a72c422852133c0b1165105ce08894e882db1a344f840c184860c3a058d345018201740a786610cc6160c4de801d01320944058816d25b248bc0cd81a5016a16845fa966104ce572c3f240b1829e030402e86630162087c4ab40b18132053c4de80c10b9202c41b2822103c607bc64e89af2516270a0b6c5ed02da1d744e3416d875a198c2c18a0927d64ada060c9bd029e094415585c9154e02c402e801d0132220428080c102da4b443c781730b7e1984331861901c21a342a19347032e2b8422141738bee10d20b6c78f02da26f412882ab029e01743308663003a02640b9868d268e150c570819706c618641cc4173937a0944155814f02e601720b6c9bd04a20aac0a788810b922a9c28080c10b7e017433086630b0600742d7809906ca4afc2f6935f22ae0d542fb856b13d6113cb2f868727121afc369850b0fda09b426383d90c3205b41578c6f18f6103463f416d95a62b3c56d87a1121d03060a785bf0162017433086630b0626f400e809904a21e3c06089950bda20549af915706aa15ac0088019004227ac9c486d3078a0422060c78f016201744de814f04a2265433086630b0600742f6881522ae17dc2b580110032113cb2f868725461fac261934e81634d14060816d029e01743318583013209ac95b8bf50b3a02c40c1426b84a2053c02e89bd0cc205b41d6867d0132198c2c1801d0dfe4d1c52240c184a202644de805d029e05b41d68663268e150c06086191eb905ce00e88c082db4d143c78251137a053c155805d0cc6026440b8543018316fc3308663003a065c0b98ae10c3203841cc868d06c502c61eb922e80bb479c058826f057e01744e08099137a053c38b83ad07ae208c31b9259169d017615f83ad04de09440a780b1137a02640b687b924820304160826b13821bfc1eb805d0f390b0603189c084d702c44de8099029e09bc15f816d0f72490406082c304a253a413540c183361ee400e85c30b7a18dc96c91eb09220304007966082db0afc1d6826f04a2053c05889bd0132552c0b6863700c253a4135846313810afe1378251029e02c44de809905560afc3808a5d13810afe05889bd04a20f1c155426f829e02c446d85d282db05b416282c1161905b64de8a55057e292a058c0b112ce26f40b683312b8d05b68f383c702d9094e516871c82db0f841288099029e02c44de83ad044207bc4b3826f02da146c163825282db094404c814f016226f41f085c70b82007413594e902ea0184088878d0c760fa20b0c4712a3102c659787bf029e0f841d6809904a226247858161078e087c15380b12772) (ReplayFast.packedGroup 6 0xc5a4d7c97907c5126e24d910492cf15eca3c81e0908b302c58884f9181d0ca65b48b6b167a0ca46814325864a0c8c553432594aa0c9452f47e98b0e2fd23f1c6371751199e6788e768bb3085470c4545813601021d3c58728310dc62bd884503b90c5e18b9412809b01341f5435789161fa2120ca6b06e1018e1d3835718ae09041e387b700c6259a1abc35704822c7c5db8a8e874f0f1c12085d300c610745e98bd10b6a26ba120c357260a007412085d904824c1400e87bb06ae018c2c185bd18e60f1c9f6819b033a34a415282ab1ca62a9460383a684830f1c2a280630482394c09696468a8b1eec982835700c6160c5fa83c70a8a09040cd8c951ca50d5e1ab89fd1b3e1edc333841d078e018c3f149fd86ae10740318bd3078e090458385011d0126be5e98241160e14048814967954a56644b345558b6e316a1abc063078e15542c383570b9e16841a185d30fc72f446df954b14ea1ee622d8e5c86af1eec3358063078e04b41ab8e528aab15542e983c71b7e552c56c45558f7619ac0968ad88617337c5cd9296805b37340168e5e80c7537c03142c5935e2c744fe409f9ca633942aa4063858a0174031809f078e29dc6a3899f0fc50b1633e85d2813f33f433e8c1480c7017434e805d058a0b046a7803d00c60f1c659809f1ca6070c89e95991a9a2cac92d88d70f720c2c8d694cc9a9f353c53b4d51aa520e726a7c3c70ba61eec2a281bf176e0e7204fc0632a52027a6a3cbb70b1619f499a4d458bea1d0267ec43114ed33beb3a8cfc858b54a45db83c3058a107402e88fb1ca90b161628cef0cc614f2162c3c3133e0b122ecc60b0bb134c61f995dd2a9128ae0e98a2a9a5317b43da85c30b7a2864515871c8aab41a42aa8f68846b143c11a4967aa96394a1a1c34312ce082c9ed4d25a51639f2690d3eb0ad534462c392b49a03090c1884cfda4e20fb4a9085a706210aa632082a895073b2c76e84051d490aa605c82a89497292c541832714f533ee2d08d4e99ef090c1864ce5825237b2599c58705291a8e090929e8d3b399c70585cd84ee37321aac5850b990b1e1638ce506aa3f8a163cce5058e2cca0b2c13902c9152635185490d39196e32d91dd29ed24a60db892881c31b2c070431799ee2ce418b8b3699ef0c8c18e8c9299e746ac9744ac18e0a1be44e9965f158116a690191c109c613942d495b099e30fe473c4bc5978a4b6c58d4ced9d061d2c7434ceb8b0e4b8a070c6c901c1339e056915686c303c41b042c580ba0b12672cf331fba09dc86c4baf93de112a1b8cbaf19d60dc46884af38ac22bca671d14929624022589d10f0806444a4afc15b11391d8eb2294f312bd1b6e27f8b1287031d8c36d827704f23f9a1a7c3811fb50bf617e834f03553386622837717113376071803129712ebe5358bae97bf1d7c3ac8a2882ef067c0bb49b7936e2f7ca5880b099b71e9c9134cd9817a05d46b74cd1a60a30740968d6a999f19347b748f191e20242662c54f258532f6ae8802a99670eac46b8d8c992b552c8f582aa99231edc3d886b698af1edc62b471986760ccc3db86cf0e310ade15b8db8921f1e9c4874c8f8b1225bc3ac8624987f0a2461f828c990b3d8c2448f6686af309458d832317890a2ead282e906ae0a2a626c0910b7251da166d66918610ade62682cd056e318263fc62305120a341c3945298fb1a1435d4c7799562cf41918be891ef23dcb2f45f38bde17ca637c685295931ae28c95192d051f3625287cc98a336ec6614c4d99620acc634499f933e31265848be518870c9c0484c418eb62f524fcd68313f130fe11c839698730de41b98cb4986f30dc5f78a79057a2f5a61bcc37056a0b3c6344c3795720adc54c4345889a112c9e7819b034a0d1261acb6f05d1305e2fa85f10e1130565db8cee980f0eac367896e97bf3be45ef49a7a60e269a3bec77d26ad2fee3d6896894530eac5144b51a2363d1c0ac8f98963b0c8c18b8b5093fb27f44d741e7894e079a552cb1d15492cb63a8815f2c812bbeab08b2d15dd2c7e2ac85510b9d2c7658e8c33063a2c7a5fbcc7d207d2f7e4db94b107b63f5ca2e8fc697bb3d9425290a497ab1e443c4871896331e5c3c9869113dd0e262ad83888eab1d5458c8cd9063a2cf25e3c7b70a1256620a7c7ad029d0306060898504d52bce2a9862491e323c4579906d0dca41c25e0c9ef08a12ef64ef82a6975307e44f3462f8f5218ba482d0671e42419483581011ebd216612189fa90231e944824235846a2044a1f407ba85e01ec02c903482ef06640bb47c18f6a1f02122c1d3048919ce02e885887ab187c1ea462f864e19ca061c45701850f4e3178bd4879724941e940458796011200bc925002d26f64de963a84af0a6412b48c19752230206dc02f01b50b562bd82d4943b4e0c50e419188aa064259ac05d166913162b084c493c724944f149d9924a2762070cba901c12ec622c92f892c3047c4b04ba9a60a007232ac5010ca9119e0d7846685930b249414ba588fe2eb25d1c6d928c1179e2f3916695b331dc730412d80ba04b2553c32915b109065539152828b0514120431f97463dd424390e083af075c66c831f1a052e8e241849d1ef12e7663282b515652e4e5508b9317fd26de848905d1f9a26dc7b14b9394fe0ae45ee4b91a1be3ddc25390fa8eef1ddc64c82869703)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc6cb822495d30514035945f0c4610c4215801d0b162ba42e582850ab6167c5d78ae71b061bb4558845515711bb63768a6695d329a41124add95d2115456e4d5fa14a1d3c84f4a698c4601ac0a2801d1ae6357c72e8ded1cc639a453484a507be36b26b9c06b0862051418a945f050a08b46af8657066a07bc5c68a6717324b5c5ca4d5f866a07bc5ec459788ba165a017cd5f005e00d47814d5f9eaa00c477b4bb98f6233f25d5cd730dd9124e1b1917909263e6249bd0a91ed6124c85b43639f3e45fc246918c828b2eac0a2893700d6051401f858b06c62ee438083330212531c072829506252ee60a2806b175612e438c4363828a0cea0a4ce691cc6122c72f41458c22188c0358145007e4b4400e858b06c609fca94821f0212531c1cb80e502924cf450b436380d6162c0a28611283228c4311803f25a254a410f801d0212531c17a80e502921c0450b89610b821a44a1089f30de2118a0a4c33527de172a0a2c06b007e05140a480e902120e14ab693ae82930514035803f175612e4a94827f0c4600740848397044a039c1b181489757521c035414580d610c42c5814483e307c46af4145844a00fca0c84b92a5205124f3c1f113cd0516084802129be14f419a878903de07dc0a249658a7a259429f4aeda302461c245917695cf1bc411c8bd894972b9c5768991149614a45dc8baa9b7b0bfc1a8879c816702cc2284dbba4da0cd26dac6c5022e47ca6d6cab31b4b116c661491d9fa6231c84643a987520b8a11dc23b1239368e08892c50ff53686a1c81da828b0514943406ba65e01aa6cdc2250675363615d8c6493372764a23406b9b1a01ac63c8ad90b3e1c5cb2a406b9b1a266c035827f1b361c5c19887eb13b22f626cdd3451b1a01ac13f8d9797b2160c578965d05453636035827f2a1e276461e8c3700d609fca8789d9187a272c5ec406b9b1a01ac38b94de80d736342c185cb0b3e31e49368bd91b1a160c2e5855b0c462b7c4cd806b24da167c4bd8af1043e0a8c11c86f09337266c2e94d8da4da36345ec8c3c9b2b1edc9704d939da6363e75684051dd527660d689d89b1b49b4a878a831b1a02d4283926d2b2d363668d80b5abba02d405c83ee9b13565c19d49d993b259d42a795b69b0f2dcc19a406b813a06fc14291b513c601aa6c2c50327412a9e0b78aa69b0723ec72a4d81841238621a2d453068935ce0ae815f1ded35b63ac875f2bf1359eb1984c8923b24741504d5f8536279a4e5c32b139529a613f8283066a05240fa81bf14d1355e10b8e129a9f06fc9d8406b82fa4a640354bb985a22ee26a6d0892122122c8464d47a8e21234a84465d8ab6209432e4d45806e379a6a0ccc31a8232aa65ec78f03a60a640f8823b197902160428097812e00aa69acabb2406511a694c44d089602dc78e4d1589aa4aea4ecc1ad2cea2764a8f82a099ff0894197967697ab12048444ae79a2a2b9c67f85631a69052619a82fb03ea07dc1cb8621143e19ec99e814886c72f541b14a9b8546276415087970f2624740748a9a9a0b580c72e4a83950634a468284071d4134166948ece93371c5c34a87ea8de3266c378942894af34143ce40b38166295a69dc04b08a11dd63c587749a53100c2048ea89a37141c19d4d05948a190a5d5cbb9175606e48504d03a7d64a4267ec9d10ed533c64e7831299cb1354b4d4cb38e6611d2637cd2712512bb66828d3b1a36158c5764c5b9db23a8c2458eac989348248e34c198f161e443cb86d4982b05fc94c92808fbb24043ee921e8f331e443cb87990da9303e512856a973f024459d832719512dae5f18b7706d22f925abcc190121075e0eb8b5694df0064a624969a1be123c878494f93a21da247dc94f017e374a3bbc60324461182267d4e310050eae009957c86f3384c1fb8e14858b133c30e82c4863b1b34afb42c5899e4d1c30c83c7073a29bc2678615260a00741d587bb0c1625a44bc8619058a31bc8b042c5899e0eac1e38619268e1ddc1148aa5058a2e841ba837911f62c0c18e8b9e94df0eac1148a6b0eed292e5d58cff0a5234124c8ca6f15ce14a457647778756238a18dc4a10e960c6a267c66907570884267877713220f1c3309305003a182c50c83aa932329ac3bbc4cf0eee0f1c2c186610f764c1400e861d0c1626444d682ab1ca51dde26787bb0cc238cc0c943ab8b920c5c1d59161097e04745b544cf86861ddc2e485bd0cfa1de49a39659078e4c1464084ce864b0c9452547778eee0f1c110867d181e0d0c1e387bb24564c146408e52981f235c938850a963b2c74335451789ae145a485c6671d011dde110877690a30fdc6fb47778f76150c0cd8199032e10ec2198065268e0d0c1e39305003a3124458866b286647bc91583111216546428f8e53245a01743bb8850981711fc9528c1a97a71d6c4134ba9975229325e8d5e9221a1d3c883435986b235125d4d46d15192dae3da9305003a1f04a8544cf8b9219f43da866b23de31e4a8b93d7099e0bd42828afd06862fa25b4c3f71d791a6e34d88a8852338d41488e4c86370c6c1e44b1da3de546226fca7b14c20ddc542435389be3dd41a98f7e82c34c1400e816113b52c469b68e7091ab23545ca47c78bbe1f1a037c1a500dd2c1e39a8392954f04140b4805100550c6e909831a94d70f1c4cf4a5f8d521ac42b549fda2c2) (ReplayFast.packedGroup 6 0x267a76ec27f26692d2e3d680c70c1e2d2a6d0c57f1b41249e09689269db3129c0f24dbf8afe076c6b3c805115e1a7ca0b8675218d354683188c71f9134ee8318fc920d641c45c5c4a1118d2b8627b92e495b742444638fd694831e3457049098b062424b2a4a3d88d228f42a087912c150bfe3ce82ff2cdd144601881dc883f178c2888a4123aa107a52dc12d1879262ea238d3b040925fe2aa8e6492c31ec430f8cfc91a73bac2008ebc88c7234c4c5846312fe1c5c0688093086258a46b3810c88c703444c593e911a600ec04a80930212043417a89611aa21dbc4c38a5b0e2e50842314a5b844a2aec4b6498b92fe0344469913d24de00ec04994c7043e0cd4189878b0fe126269a2833492ff03449378093012a234c9a9810d073a261c5d984b9174125ee1c5828c92b317d412548d395b6234c38b8dbe91a72b6c4ac80d1012a4c142c1935311a525660688adb12fe023c9ce821f038649b406a924716560cd44ac935324da024c4c381c301aa491c994930515be26248ab897b260a024c4c3842d1716296a4bfd26f01a24d4c76c42bb92fe0aec4c54ed98126309e997839c95b72b6c0684b8b985a11546134adb81264d4c56d46e58dca460256dd30515b62e2c1958095130e58744758e549b77261c5d04b8b95b6164c6dd4adb812a0e741de87f084d3528c2c58269266a19ea2d1c5a3171523ee56d8eea892723ec2494ea9a3163d1c13b8ffe9d4b140c4804e9f8e96322a746ce6508023962625c64f1dc50d6634683590f392d365a68c4a839b143c0e641ed8b2a07b2739c98721e5392e3ec85190ecd38c638595aa9b0312847cc44818902125c8bf4b5d9b0238c2475c05d11d50c7e18f8b5c970f15ec5c392ec9c7f1e2cacc43f9a0ea41cc1fc907c8ed31cd43d887689c6b0bbc8164e2baa5601aa704c5df1c1136366558d8d1985304e609920e944f289c1154e298aaa41b24acc0bd166a27944ac82db284d28e651c8ff49c4f439440e8f7c960f1d9c583876e9c3b153cae0425b84b62b245c24e098aee52226e5ca8328421faa53bc08b284229da6cbce671cc61d2c7344d8b9b160fb2647c2612669261e3fe89868aab554cac6855482cf059c9fd45758f221e24647456f8ade40342bb900e8adf15d42b8856f2021349e2da8d268f9b15dc3e64d5782b614d26a8c39d07261cd4b224bab810203323a2c6470e89217e42f8baa9a971dec5ad4d49806a259a104ce571c2608247154ce19aae3aa2640caf3295911b6010846d0ff531765db92591aa130e60968d49152527060f7936c8ffb30e44e043ad825a2a4c1d6879c87530ea43fe4c5b80ba519a607c96f181d315625084892155313e0b58108960716243594a4994922c0a422c48d21c1176672e85d91cf913c62788844982318740354bbd944227fc0c14a718a4a29c25ddc6eb0121217e42f8c80975729e455782b315311f2e3e5809097133b344dec9bd1cc52d46854848f216d2d3e30e802e962f027c59e40bb853202ea10cce7d1d9e086470c4b0197c62fcc1b58be4845f1d34117437986f23862492c9251779288e3c48b00818713dc061431d8f6e0c7212bc1a104ad0a762f8829c9227075448949a983a626a24c5c01d260a262a235c1a508d527c60e58a228ea731cc4f841a983521d4a4d9c1bb1365246e0e8891a8e731d8439c40d383a2034a005c48b001508be2bb822e946b116c51a4b018f262d3a396c72d03ee287a213d30b0e66109ca624ae7989655e462e494d80de3402170cc551712313c622894d0a520b824a6c94d19c12356525815f02ba3bca3bfc77f11aa017432b48678062219a509ca1302f904fe09f817c959b041c082802a86c30b9c1b082e495932eac5a84a6980ba56046164a4b9ee6435c0ad8f32937b02fc6ef4911825a26b454942618bda2b249af4129825237ea12dc26104b624421b6c9bd193e0db461248ef8f6223ba4b4c05d2bd90a7614e9156923f07bc938425b84e6096c78c42619e063eec1308fe68da7156c3698120922f25a487d47998f161e62108cfff231a3d1c6a59178841f08441078e5c8dd7245c375891e932f107495a83428dd71ba43759190926b316c93c47cb972a0c9c57f46dbaac632c2278c4f1182213cc58b44f189e21b6a376cb0108b60d1e1a38997159a0da4539407b80f63a52141c44b126a11320a2c48b092e448a03dc4091d3100be035858b04a2051453486ed050609fc21587b700f614f42a185090a0e066c1f1800f005e10441b1c44f089a18f41f9402f97b200ba03dca6900d60514376827f0c461edc21583650b1617e418a81ad12f24b8429e854307c60e5c283819b00260a9498584770c4e10447668ec91496122c1b1402f805e427c7b290a51e4a3f3c0ad807b0f96222247dc363094a122c7cb46ed94d20514035862308561edc218817f0a7a1c5c28482850dda195c5dd8d97121a116c5cc46ed82fe2b9c47d86ed11fe3d4477a8f851f02248c2ba88429b8b07cc1124dad85364ba25a2c32f044a0a6c5a24bbb977641e26cbcd8314cd35ce7918f6120ee41fc080907a8dcb463437291889abf1bc44b64bdd97ba427a534ca6906752eee7b290a5213e357c2528bba9a531dc48fc8d2895d310447b2909f21323c94080909a94d32ba4035858b14d210ac11285cb15e2167c2258baf88223972574ca6915d2)) (q (ReplayFast.packedGroup 6 0x1e4412585f700320d8c5d747918ed60d3495f879d0c3e074c4ef86410d2258dc255950e8eff4d1430f91ed13ba17b40e987910f261cd43ae89d10492358494b94c514022a3c3b8801912f2140c25c84ab07de16b40f981fb2a960ce43bf8904924f122c6fe49098f62187c54692bf1212141c28195f90e6a2a3a484c7b10c3e47b454692bf13ba17b40e989090eca1d7450a93eb0dfe249c284866f13522a3c1a68691084e10ac2fb864107d631e2213c42708ee004c1d58c86951f358494b94c5127b00446434909a7e6066c3d8861f257e17b40e9893d1212156c2cf85a127d62f0439a89ad151d2a365db8a8c951f4afc2f681d326be494439a93eb12112a362f68a8f266a162c5414a4d8e3e2eea525c4630665277692d89dc9403358492249f39e162fca4f5d559045523568d7856b03ee0b9a136cac904da2e120acc8d514963cdc0ac8f7c93bb205c06849d599e20cd23a9c2930b120cd419d961d2362323a30dc5ed03a6160c30d804d0cc24afc3a98a190b421cd44d682ae8b4f59d411144e589ce13942d383f0937f10c403549bd9c0210146fa49818ab6153ca504947806a37ea472c63d16c6113a460c4091d09215e7f088c721bd20be1468b5305111d069b685ab279d1b5684b885719f511be2d08f0d0cf910be2838c02861745e426a918085c305fc77d419d8342066c0bc404d8b9216fc2c186610cc619f42fc9305003a150c9a39345032e0674026850b13ba2c0c417861d08de17ac185856b0daa1a1c3928737085610bc1358741188a2c84629832705c11d060868d0a88df4d1c33185430332066c0ce85c90cfa0134285861d0b7e1984982844f08de393c46083f12ccd11be33086630a86066c2279305003a160c0cb85bf0a4206640ce85c90cfa013428589dd08de160c2f489f30e82599c5828c86905f198c2a1819d009a17242df9345268e18743308663260a007433e850b13ba160c4ea839888df182c36a404d8c3211bc460804d0b9216fc30e83651d9a19f43318543033a4d149a384ed0b0619842d79305003a0e644f586bf140226f4417805d1cc520be54a8a4d0fda2a32237c8c1009a3b3433e85030cc6150c0ce8197268a4d1c2e485bf0b061984982801d2cbe2e6c5dc86f120fe11bc2188f3d012202fc55e8ab514a22abc46c8a6688df16fc4df911105ea0fdc1f99114809b1874982801d0b92198c2a1819d11ca1e446b98f510cfa140c0cd8197268a4d1c2df85830cc2261c30588c10486251c343846f1302327486a8aa720c20174026830b25b2316a026c04d089e434441790ce9ea329b48714d73a68a4d1c30e94ce940310c404389be91cb198c2a1819d268a4d1c2df85830cc24c1400e896f13d61e742b58a0d11ca26fc50086630a8606743308687260a00745069345268e1bc430e84310856360c544805d1ae523962c19305003a16fc3318543033a19843ce867d0a064d1c96882f50f060fccb3c88e50c3a021c21a4aa7872e327437890d2940318741cc462d82fe2e12029c58900a616ac1f984db07e251240e8870712de15ac34086852712190431648a3897604348f6949e861f06941878a00810f00ec451878f02de0074043803b154e05d49c884b9095e550497091ed268e1e243c691c70166543c56f88232a492f567a88bd521153d462448495214d1c763da871c9e831eec9694f3fa71e29044e94f398f161e443cb81809b73123c4634bd197a2436c86b874b21b1238602e88e11e5609dc85a4d6d89720432653c85f260a36e2618c4fd0951308e0ae84a3006e525a536c589078235b24acc4b71501208e2c194a314da172a24ed4630b0a1a0c4ed436f86de128c24e90ac86df3da424a8f6a86cf0dbc65a8c3106ce329a1b7c74318460dbc1ba8c9e80cf019c14e89591045313e05a93ce889b112c14e844c94db1c4437f8a6c81cf039c6274f33a1a644743739120953f2a7c2644cfb80620974a2a4c1f983e2dda46ed33911b9306633a94e697872f0cb0c8c2e93f34a246cf89f893172aec9e7898a89c730642714a198cc6160c982801d24164fac50c85d094df59845378cfa9e5f0ff472c4f29883a16841a14f258b1a12dcb4c4f23824a266a78ec59f1e371614a354f19895e401a78bc5d317ea0b1278ac03f09724df2789c7650aad03d607a868f09aa12ac95247098b120bdcb1387090aad3c3e13e82a49e1b1c5c95b4f0b96ee0ddc5f24f09a43e3572239d21f27aa11ca0c0c79d104e4ecc0c04a47967a02441938caa82ef02f45238176929f02f43d685c10b8e253a6a6c78f0eb64ecc52b4c55a82a4abc397876696a3353462a8b508f7b02f43de91b69e0f00c4a208510800b001416a4f0580623732639c20718e61072780c57f2872077a77fc70f27793bf6a17938d29493bee1358657170939ce1ce8e7291e31c7c4784d218456018a1e0c7af0b0a1d64304866107823482359c5850f3a28343594ef9a45a4ff49da4ef7a6da598a5aecb5d1cb93bd601782f69de704e496f43b590820ed2637c1e326d9227e1688d2712b5221641e87e7023213dc09840e18e3603843324879814618ac15e8a3490ef33bcb1847d3864e31ba22fc0a524c621dc3e9418d8d861c9c22f93e710f221ec442889f031a4a72777c38526453bae01d80d09dc701ac4bd4edfac4a0c34342856a8bcf179c54749fd93fa) (q (ReplayFast.packedGroup 6 0x346c4cf8bdf15292fee3b883f097bf563c60249098a4e41fa3c7c78f12112f4e3c78f3890471e3c4114bc58f1e3cfa536c78f14d906063c781808e131e3c38445e78f1e179a1e0c78f078128663c78a1889c71e3c27149f98f1e27e2359c78f0d651ef63c787bc85ff1e3c17f42fd8f1e0bf21acc78f06b1289e3c78a2697771e3c6de4bb98f1e303a5d7c78f1a05295e3c78a5697371e3c672428b8f1e0a2a235c78f08d52e063c78bd296ff1e3cb4d4b2f8f1e2cba5bec78f19e5272e3c789ca928b1e3c4a24a2b8f1e28aa5bdc78f2ba125763c7895c8aeb1e3c2ba4ad78f1e305a2f9c78f0be523de3c788f682db1e3c0b649858f1e26120a7c78f029d1ce63c7873886071e3c1814a1b8f1e286a1e2c78f078928563c78a1484e31e3c138497d8f1e25f2028c78f00a128963c78a24904f1e3c413496f8f1e25ba569c78f1e5919be3c7866e95a31e3ca854acf8f1e57e2343c78f0d0d2a763c7963694f71e3cb3b49d38f1e4faa346c78f0d191f6e3c791e08f3b1e3c9e8473b8f1e274a234c78f23f90b7e3c7879c83571e3c0d54297a77611a48ff42478cd21ed414b82470e2e14f214bc6690b5e1724b2c85c30b7a1ed48f7866b052e2d745f24297a60a0a5c8fc82012c62003c4d782df0e762ff456b8c008e7731e415a87db1d620f9c63d42df953a2b3c569873b07ce370a123d305003a19a42e187b50cd6276c31891ef0b7a59642e488b1145a0d0c14b86a304021a1499b82df001e1c744d78509021e342c1238ad0945b29ec22b8bfc85371e3c14d8a2c927f37cc83f9073127e3f2a3a9c4a30ea52d3625b935c8aab15545e28e84849f1e3c63a824e964b06d40644925acca24921eac78f07a909be1378b85164a2d32094c1291d952de64ef92fc96c706bcaf242538f1e1edc18e850704a508ee008823a943b0e149b340a9870a02a20c5c82d03150c9e193958693cf23242da967c8e432fc40f789f51ad5189e39085c707d1025e0df92b32722025c0bf423b804208ea050c62701425a0243bc9e714390b6e00982db1701195e19788768c5b099c32b862c853b38dc12f85f90e661e243a1828707221d6c73482d5115a22a440488af111237b414e847f18aa052214ec57b2962395c645829d1cbd24662c481d10d0a1e6c2b587590ebe291246ec78f0b061c1437c85c112de28844ae444da79e17dc226476984be52323a9c4a11c090d6e5a3837715fd095e22b845b1a2d091e22b8cf4848b0b449ba41d39922150a0d4c78f00d61c22098c1b525ce04c207bc3870ed102be282818e815308e41ad81a111b9019e3c79305015e09441608ce7015a2c7c033930504a20b0467380af163e069412b821f01521f9456f40a9815a09441608ce70152095c12380ab01ed019e110806715bd03de0478244815f017470582510582339c2a88559015a02a412381d300ba02bc0d2819b034206a4b4c84d3007a1d4c23889e5097212ac13a80f7069a25b228bc22b044a145c48c8954949320144578c18926350642a994248487090c4988a4896bf1a0ca1246a38b421a8a588c1d113b618dc3698296846b39347728ed7046a3b123fdcb1128a51e663cc87fa8def12c437b4b538e1e2202370c38d06750e8e1d186c524a91a6e2b8864b0dc21a6c3014b4580ba39a2468c05d1ca91fde3fb88d12c0126f608187170cf9229661e869518f121464de8dfa901f21446fd42378e9a15dc2ef94a5114a203c06b8677046d2bde6c08f8694e72644539852715ed110e2219002965b251c70c4b2197f253c2581c00303c10cfe40288af100e00d433a833f18312b0692392c6954f149c779446d802611b2547ccd1192927863c789e0947b1ec43ec4a238f7647ba05dc5031479012e02580ba8f2b1e54511446b99fe08aa0d3c1a708d52a365a2822a939716145604997840e265a4d3cd6f1b45145e4e5822a8517145c4a240f181e20a2a274c4e9134d0306060913294c3205c7194a13817a284a0b0c63502c128ae2c28a2a94ab09e45964a018b122f7a484d2650c6a2cba412ca212c89205e3368791809a19aa0a6c38502991d4e7468e60853b00fc25992c484c333c419b4183853a060c95f85ed0c3e074c3cc87b10eb21e741498a8d0a06141c484926d0d7204b414986850ea609845b9829b154d0a763d8861f151a17b40e987910f260a744ef8183177a1aa4285429d8f220a740968909151a17b440b824b0bee00641b191a1030647b44ee85f9052647c493682250cae335c5bd8b7f14c22de45be83e70f56196a3c8c7b10c3e2a3495f85ed03a61e4440b935f0bee1cd43ce89ff0a16060c25b84348f23060c05a89090f62187c54692bf0bda074c1498759177a2f7c9368181193a0cd425b821a8eff0eac5af44279d4a2092121c1af036206cc52a418392121ec430f91ed151a4afc4ee85ed03a64fcc9a2819b0efe1dac1218bfb13fe14240a9897d075a2a3c500834d0306277c6988691084e10ac57a424392124d1430f85ed03a61e441218b0291f723ec76944919c32124470a4b059d0a0ffc73c4b03866a32744ee822b2a962a523c8c7b1151a24243bf876b268a4afc4ee879d075a1e442858a8f069a280414d8b73066a2a9e64e8229152b31348364a018bda205c125893d8bee24f23c8c9dd268a1ec454689090efe0eb43b593f3033647b42f685030726) (ReplayFast.packedGroup 6 0x3992033c06701a90f7692d8c64855f0abc59e42c79dca312c73142af8632325a148cb3d0122175464b424d84a244cc226880082b31d9405e8a6c826b2edc3d8813502b2093412584b71c62188c91e8c7f086d09364ac853c82b3092c9f8813507ba4d4c00e91ed26b21ec412686ad0d4a4a54b4c83e30022004c7368291063a28bc5db8bd3055e17cc2a181970336044c21489f717822e04413893b044e08344fe815916ed0abe3118436852304d4126870f176d07762bd931b03b9093609a83dd0dee092c3119353003a1ec429e8543096e2f4c0cc86b90b623c945a6850b086e003c2758d772a2d092e3d8824b0a86065c09a853d096e18641ee8f25169a10dc008824d0e161e3c37b93b30a75093609a87b10a7a2d3400886191e4a10dc2a1819707ba4d4c00e8d7b28ca282431986310226209437b424b976e04d45a68011001e12dc125870f0a163c9494a83dd1dfe4d4c00e93590f6226045e986f7066a274416f83ad27aa35741388447171e0b843b28436849704d43d8824b1e4a14f2125c135252a092c12687650eb60f749a9801d23da1ec45db84b7030204b489993651bd9092e09a824d0eb60f749a9801d0f622edc25b8181049a2edc148813507ba4d4c9ac87b1025a17c425b87650eb60074b4c8b4d10260044113824b177a25fc4cf8846852304d41488b8f00222d32148c7b1026a1d6c25b83dd26a600740c0424d826a0f749a9801d23da4d643d8829103064e3c3b68a410e621cd44e882af29ea09340088b4d252a0f8c031816703e6216464e82c702b22e12148c3dd26a600748f693590f620a4428b876d0c1e10c42a1826b0332066c5c28221068634040fd936914ea2a949454517852204d41ee9353003a47b49ac87930aea1cd439989d105462cd45498b850442018c79484b7179a2f245e58bcf06d22422148c13526a600748f693590f620a443b68a450c1e10ac21883d514be288413585b10d060434ac5812d12090a4609a83dd26a600749ac857513a21684148803f007a08acaa5862c85230f749a9801d13a216846908b4d026907ee09682a5152504d60fd847f07ba1ec41f180130a2e04d431193f10fb20a4209ac51703f611fc1ee87b107c6004c8f69359160e10ac30c81830a8622340cb81351202255228bc1fb08fe47b40868926875328a41d4429d926e37b2148d1ed26b21ec4569813529e6188c1c9426d83e6249211aca3b178107ee1ee9353003a47b49ac87b10aaa08d4b4c83e30022004c136876f0ece53cc47987310e6a2b441c993f303324fbc0fd882e84db0f7411a83e3001e47b408696990aaa4d4c00e93590f62188c307842b0c320ee40c1853d0a86065c0cd826d052236c428383628523007412b825b0eba26141c9925113be0a74b17426d8c3208d49ac93530c462a44215826d05062b3a136c7b10a86066c0cc81970c3208d49ac93530c462a441ee81830aaa00741dc842b07c6003c8f6810d2d320a4456e826c852318fc5fd426d85c2261428b91a31a3908d62aa9353003a4d643d88979046a0ee429e85430956140c25c8199052209b455d84e99b360c42136c7b10c464d4c00e83b90c3210c42159359050609b41d68ae8853b28a452b85a52342277c16e867a84db188c9a9801d077210c41ee91ed26b21e4c3ae89d10b5a07dc136833b133e2c12148c7b10a86066c29e84b90c464d4c30c843126b2174c50a818318720b8211ac55507ba4d4c00e87b10ece23cc3988bdf0b3e08d4281812509d108d69a9801d0aaa0f7c5fc87b10ece1cd41ee88f326b225e4a798731152a07dc3ec865d0f624d4c00e83dd07be2fe4a7987670e621cd4479935912f22a540fb8bdf0b3e2834103876f23da0e4c12882ed0b22250c5fe842d04fa14f49688235053a2f6470542359cce0a4411a429d84a21d0c14e8741006a251c6f486011bd52ff69ac876f23da1ec43b387350726094439893530e8620bc63f8783234a2f647338e0b0e8315ec0ee87ff1006202c45385990c0a1774717459184a21ec41ee9353003a23cc2c887d90e8638b475d8eb71d663af470a81cb0af60f3c33a800b243a3abc2ef842d18fe39043a08e7097bf4d4ca7987b107ba0074479935907be25e43b38bf90e621cd454a81f704492a5600e833b133e21642d081fb28ca159c729485990b20c340108ad08aab15544bc8555152a0f749a9801d23da4d643d8969907c6004456e876f0ece23cc39287310e6a0e4c144882f045a2f7c2ae85c11b892f7e6508cab172e344c6614add87ba0f8c0078a9526b21ec49a9862308562a4429e85430a0e066c1b18acf84ae39722aac555152b1ec4b1a8d688aab4d6419a8c9d07ba1ec49a98e5317b2007402e8c050aaa08ac11085a113a115563b38acf0c46563c2aa463f8c7e0a9212bc25715b90f466558ab319862cf41e88c96924f49dc70289271bfd11166548cb11926111465643dd8c3e1ec42c687670ede0f741eb8a95086d2f768f6810c926f24dc24684a521552a5630f87b10b1a1d9c3b783dd07ae4d6439a91ed07261f6463f8e71152a4f3a1eed3590c3e16343b787b10ece1cd48f683930b0e2a1c1b294f307ba4d4c1448071085a150c0cd82a5089e2f64086858d17ba2acc6618cab1a4632da53fcc09181a2ffc6918a7e97bb10445ee4a958b0e2a1c2c68bb7016a054c9ac93532b1e)))) (q (q (ReplayFast.packedGroup 6 0x133e9a2833a893b01341124499a3420a22212c18f0d06570a1d2cc1f16110a861b78f630932422a148c987073a2dc2026c04d0cf90a2e2bd884f0e96133a0b0c28d05120e14778405f8c020a44655404d8b92058414584251c16058402f86d7009a081c32288c708fe207c15087430eed058602f81610c7a228c162428b809a0584458828b00ba1b5c103880103ca148a145c05f0b924c1400e849d095a0e9202fc28b009a0b040b0804d08660a2c12885c50b7e337c2fb867102c20a2c02e87610dae081c63c80b51dee132c26a863d00bd1d86145852380ba382a145c5230516382a291c523040e1b5c4b58803114e172432287611376109473447618b921d8421290b68ec3191410386d712d6200c45385230b92231cb3486028a47013436b85c50b9216fc10387610f2242d47d4919f1af2148c6dc91968f23081c36b896b100e213401c82710f21148e982801d095e148a3c8c761009a1b5c2e285c90b7e081c982801d217a38146bc88c708fe12248cc85238f76148a3b0c2070dae05840268957118d1b5e2e4842502c2395a359c8050a961f12291c0eb0345145e84481e51fa105860b085c9084a398a246cdd91d7e02fc72d43a58b8a1724982801d0d661ebca1b428b8b9210920b0d2d10b8a172402682070c8a0a2c0b09699085a11fc255848d0a2e39a47028e251d8e01742bd83a52ba5145e32285171d82397c6fe8e1b0bba01746a44517840e10946f68e0b09af00d4291448d840e380c7768ec51dae19d4a4888711012135a0b0c161009a12347338de3017e3b4226bc84f1c451236322828b091a0584968804d040e13a428b89bb09ae22b46d98de68a2f39a405f8ed289af1914145848d02b6013427484a513762274455448da5a2081c6e68dc71bca01742bb89bb115a2024ae98dc8851712dc1454161809a17249688161260a1eec5118543026a4d1c28b88172866065c7338ded1cbe147c2468991096e140c73493d70e96267472c428b8f76058454085c507c6003c00887910b92013431a9517086e5464902850a82c317142e4804d0b7e4c1400e84ab15020f8c00880130f76068c21b81610a15068e145894515a6148426b81a28a47213c40387df0ffe21a431c85230a52481a346c68d18691a768318fc920e23b647af463d8b921eec28b804d0cfa288cb3a92d118f1168e70594b11cad15f604385658756469a274c05d0d3910966bc83838f76205a183cbb508c10a862e486b680bf4e8c3ff8e5f1bda21a402f42718afa42ba125cbd9047225a2106d21305a907563b281d50ec21fc20eac13508761a148f6820d070e0eac17387610eb6075412582710d562d92138c24b04e21d8434281d50d62276c335427184961a14a158a870d71092e8f6820d070e0eac1c1834d0496469c13884250b0a0a840d6930d152624044008307044a335c5f44307a3da08341c383ab069a0a840d684250b0a153c34282e71c9e0bec115820085431094355858504e247b410683870756092c8d3868505ce0e0c1a680710ec21d6c1b282a105f60c1c6a68bf1075a018c20e8a7f1002345457a42a18d5616141c383ab234e1a141738383069a01c43b0836519ae0a8441282a317761b645498223254a200453f42a18b0a1e5c67482a1034a13a2212c27104961a148f6820d070e0eac173834d0ec21d6c0ea86b92d0627dc4ef843300ca31ac2d196310ac909c6484824b841a0e1c125827086ab395c4638e0a84e31ac434291ed041a0e1c1d582e71c9e0e0c3b0875b03aa10cc03283552a9609c452f8a29177e166c57a4271884a108c138435583aa1ac434282e70ec20d5418381ef0be623521aac6ad0e72089217fca450401083609a91ed0d0a0ba41d5838d04fa0944010901705ca487c94687610eb607542198b1d128618f441282ff060e1b5c15182210ace20041aa820d133e354231ed1ed0d0a0ba41d5827d071a10cc80b802103aa0b944a1811d00361e5c2f79519088e27bc31e8a5f035a1614492801f15e9250e3b0875b2d0627dc6354271885231ac1388adf2a1d24de982801d13b524ae147892d13bd249619d8e1d1f4124262c6969887831d643af83c1175d23ce6118fcc874724ac1d148df925649523fbc92b0fed0636495818c8e8b24ac3a248a192564a12446c92b2821065649581948f0f24ac3c348599256237a417c92b114120963b0875b05bd207e7b784a32169204e02e93428163204c0588fcc902700e401a8f629003351c64294708fab07d467842bb925a017415d46d38c6e1b4c84782c48f833d243278f4a861f10c4187861d14b6040a2dec2fb14b90c3e3da9305003a17242de867d0cc210c438b86ff0f8225bc6b0816d058a0c3c15286a28f8716142d8856a8f1f167c40f83ea824701fc00e80eb00761f0c015407f81d600ec9628cd902d205bc03f89e5024606aa14bc5890ebe183c512856a817702ec3c582968e8325e4a56471d8e16537a14bc789052d1bde2ba9627104e524a32ec4e3031e52521d8c217118d0df61d8837c8c7f141c3db86c08c632c943ea812a8c270c5c3f2899e8c1349a450d4601995632841b58cc68b771b9c2dd898c80a301441f68a9d028249d22d6c27712cd014602883ee8abb2fdc2ae828f07b916465c985c912291556035828c8a770e3c364871c829f184c304814e8a2f35e440b44eb8b6a) (ReplayFast.packedGroup 6 0x334c2ea8a3306ca05dc5cc40d3806a076409380d901de03fc0698cc919621ea4b2840d38d8a1e9c37a93df0afe0cfc73f409f809a16bc59b8c9b0f4e0f1c649809f1ca60b4455593291855027e1e38c930332047c2818081013e0b4455540cd809a0ed4303804f034a06640cf85a103a229ec08e8bab1ca60f1c5ec40af809a0ed40278607034a06640cf85a103a24f8c0578a7b040204745d540af815e171c00f83b500aa013c30381a5033207bc4f186c9019a226c26240af876a06649f185c7009a007c303804f034a035410081ef13c6034c3478883015e04441ef8cbc81a71b240cc804f0c0e03360d38509141d007e303804f034a066400f80cd01a6013422f817127c60354100cbd91ca5034e25b92e902e219f468840cd803e1614303804f034a06642d080d3040201347298a81019a17449f18bd881a71684069829b8b0a1d8433e85ce81a7007c2c283b50b421744069829a803f0ed40278199033e007c092811f2cc20a6c50d401f8b0a0ed402781a50332067c2d0801f2cc2286c4f18681061211a42e84309809e007cb3083b50b0a06940cf81991436278c2d083090d4e1742184c5a10ec2181c0cc804f003e59843c69241033e286c09380ef051e013402a831f00df394c1ee8d40803f16140cf85a103a2047403783090c0e0664182858500aa0efc385831f003e2cf43c69241013e11f402681ef117911f6588855c803f16141df870b0f1a181c2d081d107d20c1402a804f0c0e168431d85ef040213044ca870b003d0c26341847d0ad617bc290406f8b0a168403787050ba101be18482df0b4207443e185f50be604741da804f093600ac044806e89370ed402a8544876b126c02683b4893706940cc80d50c0e394c1e3896888bf16141dfc5a10ba107c658d8c2d2abe308202ac04f00aa4ba40f8923d076b181c0c941f1833201540d281f100760334303804f0b42080c72986ef180907c6303804f01ca01542d092e903a200ac2e785831b52064e1558e5280ab181c2d0805509ba4b440c940558c0e3a0402a83bf0c0e199c30383b51d1101561df804f0c0e07c402a81252842199a0f8c6071d01015602780e5024e132c30381f1077e074402a802b0076081c6e8869300ba01342d0845f09c2126c73f86750cba1b742e58d530ada1c844638e0e8e431a4c24d8fdf03b61ffc43491bd283e42fa32ec27b1c1d117e303866680ab0efc0278607034a066402a89e1121604467918aba80ab0efc0f882070c0e374402a805d1c1e37542bf886703b205444038111109a11fc1ed8e76877f07c402e82070c0e16842c39295074e35942e8847f0dba3a24707857f03b62014457869f282e19c433a90c3060a46f20f8c6071ca501062d082890ba207c42c380408103020493440d3834a06640cf801300420f8c1e580d2876b1614026804f0b42172ca1084e12406251a1acd241077e1e34787434991fe54041688bac853716843b08585009a172c02781a503a207bc4f18171024e251c35286830cb9055e0ab8fef0bb60d220b8c58505361a9c49582a482d705ac0b881aa8553141c9fa41958072351201bc037006a384a09dc5590aa2174203ec72b1da501e644a8cb1073e247c66481ef168606dc08c807d17321c8455c813b185a4db403c8bf1197608b411c80a5194634e409b8349032a1dcc1da413b9686247c66488951962017409d87e1012104ee03e8b990e422ae40398b43123e33243678c2f0c82030c65d407d83de0a3c496813b015a3e8c3cb807d2a2226cc6bf413b9686247c6648895196204ec61689690552046427b89b106ea20c2154c895027625a455c891f19922d0c08c8cb1036e07bc36d91ed01221b3c8b084bf01da13dc22f8cbb0f6e1904154968306b21cfc568413b80f204ea418d1ed19a504ee44a8cb1168606dc48f8cc927821c845f88cd3157208e4651836b110a233203ccab9138232ec0528895196206e45f882391946247c664822d03de20c48f68cd306d61b6c03c80910276458425f8ccd243e03b462448319572270465d80a5112a32c40dc8bf10472328c48f8cc9045a07bc5cc8d39026e01e6658839f16861b6c08c8091032a4584418807893030ae4ae642eb88f249c4175497f8cde259e4e985d091fb23f40bf4959991a174a316c28d055618b24abce0b1cd226d47284947a88e0a6c4cd4945a8a2213a4a1cec7087e3af2492c01b2549242605a945691ab00d413a946e90ff21fc41748bd9b1a2c5a438c583045520ae4c88a730a5629c22e8c5d1009a172a240c48122f212148c64345a79e0d12065cac708b6032a40fd11f0e96446a40cc67d1031205e02e8e528feb2aec11047c59fae52c48484349826e065441883488ddf490492186ee8f23167c3b047798ebe0b7a3b0cf1b009a1de2379c10d1c090aae9a282aa8cdb017461642bb8ba61072155c2ab260a496c60e42abaa961eecaa5812d0cda470c1558bf514762a3a155d54b05560aec09687b50206596433e89bd0cde1d1c2f489ad14de05b43fa87e4829f053c379472b96d23ab236bd18b0e9a463231ec1192c1117de08c81b508bd07a60268668816f113c05b81e88b932814337445f88ae117a2e2ccb10e562d0a275c97915c50b3e36e8645040e174c16784ea88cb15fc33a89c50a1e22f4462886910122c0c23245bf80ba20aa291c39d05c1)) (q (ReplayFast.packedGroup 6 0xfc01d829f042607c40679317037605840358a27056d084e01d803f029e0a7c1488212853f3b8c6864291829e00fc01d8291052b01ac21d4291829e00fc01d822b044216840f781611b2a5952109c14f180a4c5c15b41f1980a0054008800f159a00fc01d821303e210ea109c0150022003c566814f007e00ec146855510e208ac10995f083e3053c01f806b04fe21c411581f12be1084e3db835883e308ac00782210b4208140a7803b050a07c414f810d05520f120f8c7b7001e08ac11085a1040a28ec152416797ba08ac11085a1007e00ec0b380a90875059e0a785090c46059a0a7c2ab268a053c0268eeb12d1078e231870d023a4d4c662414f84260aac01f822b044a053c92d8463114612d469a805a829f4d140a783dd0555053e1098107268a00fc0a784ed176e0a420a7c2ab04560cbc11281e3062a01741098107170a4d1401f801501f20a541d98e73025a053c2d981f10d7e2d8c08b95de876714241094295852a142433e4213a68a084c1d9810d076a102c155812d264e25a2205cd8912810f76ac78c5a876b0aac02689688767084c155803b019e496c231810d037647b465c86b70e1a11aa109c3b3055608ac0268221268a00fc01d800f01a22a4c0f782131b961fac4a3863e876700ec06882ab04560884026812d007e00ec109866f0a6e10ea109c2ab045601349a28221152607bc0f881e30b5e01746cc82132bce0a521c4ccaf196a2b0c5ca4359a5c204321a9c5c113950d1e7ff80311e8d03863da80e0867f1634342893686131bec383895c860b39dc16285a1061209441828dd106a63a1c1a3827d1cea383c19f8e7700721914744874d244a48a21a9c04d0c2e0c3c78b43479c760c2473b857904a20b142d08645291a22ac426833f063e2c5219fc761131e3a0218fce771d1212847414309809a064a182c3050c3a3292182c2c50b420134982801d00e20c146838e75051a183430d92b71a4a28643a38346860b0f1c729804d260a217c31b823902360e5a17cc6cf13f50b369b286f283e301740f88a8a852b0174ac88b22842b2b5c51042138f521e9c6234201998a04720f8cc3305a230ea0f6c05d15cd07663c6963e834f0b34614419f9aa64b3a0bbcf3b1fce4474565904a82e30aac72e413180ba3972094c091168632c43178cc8824f2924427400981ae202c177821329de00240f6411f8e961434296411d8b0a174208ac03907910446115804d01ff1c2c2c295f081fb1c5c3f440f38e161d8409a851a81df167c2e840d3825239f2066c7590ef102be10a8e548153160c2e8409f9826290c9384085821a4d94ac58df081031adcb348e0480df2be4280840a80ab1edc4fc404f8cfa0a52020c9592ca9005e72980170036598410385a1002601042c389af0ba1010602e8e0f118e39da00bc04f002e11fc5408352802f013c020847f0036598402685a1040a37c40f185af002e171c2c185871a1e024402a82990f3a0f1c0df80cc80ab211c14481f0802f01542d0801b040a013c020847f2cc201346f88013003e0f8c68780f300de066c00b89e3108e3494544406f835602e42088b9080ab013c23f80130aa60f8c1a9404f8036161423f85a1040a004c00f81d1009e277c02a87610ba2251c18f870508d2300c39b8b7e80ab16141f1404f8b4211fc2c280130d060f8c03740418036168410281d100821614027805480df1d8418f40559be2015402fce27103a211202ac0ad0d06005c2b58d9116f1013e2c2847f2915010623f801b2cc2081c2d08205157e010492381bb150211fc6f8869d00ba4d92020c0cf0386182200fd13d015e067c0cc8a1b076a0204037809f003e015430381a503c6010400980ef023e2dec02793c11a1a02a4042805e809f02446f885af175a1e9c0278085a85a306a027cb3d197e4f7464b4041809e02bc0cf819914360ed4040806f013e007c3038055034a078c0e88041010a0d6407f8df10b5e03361218091175a54041a487a729320334838883d093e232c1d98b36819b13fc8e9812e8083013c0579661033e066450d83b5010201bc04f80550b42595402040af815e07bc06640af823a0494040806f013e007c02a804f0c0e16bc9748d1107120a3c60583dd19862cf45598be9197e336c048409f809e168402682030fe619f2037c3b5009e01bc026923d25d101be04083b5009e06940cc8115015e03f459e8cc300de049408e8cbf09ee034c974828f1ab60f7404f8cab02622aca069c06f023a0ed402781a503320744069406f810203f402786070332067cb308a1b27c60a3c03740ff9a82394a07ec081003e181c02a8df1009e18fc07e9661024e171c00980ef07c6343a07ec607003e18fc1da804f034a06640e8811d01fa034e5d580d281fb007c02a8607071e2ccc60540d38c0e06649f181ef040102be00f8607009e0c1431f8882813f07445d58c048103020404f804f076a1684101811d25d201542e987e30fd2151204fc607009e01541da80810b42080c08e830503a206640d28bab25d2356c04f8c051ca5027e3f183df0a8902063038e0f022a078c0e88607009e01541da847f015e03340f78091013e1b1417c8829119220e41038df1006a09440ec88070fbe01340cc85af078e034c08f868b010203fc07e8a5116862d1c1228b3881ff045436282f9105220e4026957b1962) (q (ReplayFast.packedGroup 6 0x4d6401791ed11de438c3ba89d70e5e04d430f83dd04de1cbc39a85e904b6081c136863b018109be09a91ed07562edc04382e081832a4c1248fcb20e60304463425b84de188c137825b055604d4452426f84b609bc38484cf04de096c2f382ab0f6e0bfc381895d0b16229217fd2590e3109be26785d504b618dc9a2802e84b718749a386150c321eec31b801d268a4d840cb825b08de0fec96685bd148a0bfc00c88150cf609ba12dd3450c3a4d1c30c825b04df0e6413785f284b74d840cd91eb0332065c3dd867d268a1854305861d0c6e007419c87170a120c3c0a5825b127a205219cc9c30671190e6ed815f1d9918f615e8e5c8c6f4c1471586368c770db439a89868c6f034421882ab260a2292040c743010103be2c380ee84ab1cc43978a1704a918be3d6894f2661189e08688ff1be1186e22c92628c2f141ca6f436f82f22c2c0bf417382ea05ca166c1a705990a861b782a12119183621f84188c13017457e4159809a056438e819e82b301340ac86230eca02f446e4607a4e2181c188850b033224ca303c6cf0a150ece09c83b28bff342473245f789aa2494a1145f5819e4df217cc2f90ea9076614681d9116d071e02681c68be70aac72a45f18cfa1c5c02684ce8bdf1d6c4b345d58e1e537a2e7c64f0cd9172e18b8e808b6702f467e43ed87da0fbc2ad89248b47167c054459d8b3a02a22cdc9c1193916362c48a010c490c861908db48aab140ca94454592fa537a122c2452bc24c82260caa70ef6130229dc70b0ec233142ce859b104914de231926f0675120610f871713a911c6386819e878b496419d41ab80fe3d042e9807f27e9069640f912082df0f141f08471045e25b20b4c48115d9024ea94807f812601fc0b7850b0e2a150a049c093013a021a049c17502d24ffa03fc09d00fe024c043407f914605d40b4816f00764df429b81a500fe06ac23180ad24de2844525453780764df48f6809d02ea05a429b885b24da0d9c4a08e548a6f05d4936803b26fa141c6c3452d8426018a070ca3f01c11486658836b1945146e08688ff1be62abc544837314cd13fe9ac8b0689c31ce40cf44dd8072382a26bc6e72009053e6ca814e898b122c26b44c189e618f225ac4f70bed126e2bd8768834b06640d24483895624c2079c4b701e511b601c8b5885b7008416d4327836e0c9a013c02708d911f609a85fe8177140c05d446b91ee15aa22fd30f1785110e5fc876285c33614264418d8a4a0632142c28505c109961328efc883f192c3a2413f827e1e0a206c45b113d102e18a89fc834b06943de43e98cf2107a1eec0bd12c10f164698ee087771df486e43b588261dc21d9d37506ee4e9445f406780ce034214dc0af1c210a46637821c84b7271c4d2425382fe096a11ec45b01a50816221840d04ea4eaa0ddc57f0af6464a0c3cbd5215242b4241908c8117022c01f81ba829f25e4086411d8e2e30f2045c11d0116088401d8167002600445b782e3186a07bc0a7411d811608ac11085a1042600ec0b38289051a0054008811d0f2e1e342f889f50c863bbc08682910b8e061c31384af16310476045822b044216841038251078e08140f7823d023a033c01f8c9d1a7508f604582210076059c1448205053208f411c81ef078e08ac109828d002a003c2e3891b13fe0e5c12983c4840b022c11582210b4200ec0b3828d0512033c01f8011001e08146e0920f052219bc53b4291811608ac00782210b420814907803b02ce0a3412880cf007e004409d811d1dde04341488a768117022c20e83430b42003c01d8167051236b4009829b07661a3461a87891a6e19bc29d4291895e0a421d9c08b083a0d0c0079661241e003ca1080cf007e31e2148cb510b45022e0458290853f1ecc8b0408b8076059c14480cf007e004c007808b1b5a0b141c78c351ca60f1c4fe408b8076059c14480cf007e003c14f867d0ba60ecc382808a876719f42e9863f14ed022e53b808b0d82167c515429f8076059c144822d051a033c00a829f0e8647b45298387076619bc2e4872517de2ddc5f28d1317c50ece12885d30c8a399c3bb8e0a853f00ec0b380cf007e004c007829f0ba634dc1628c352cc2483c1da429f819e1c2c6cb8bf282cf00fc148829f02ce0ecc067800f0a0e0ed6a108c78876700fc148829f019e19f434a808a853f00541488583042657c411085a10c220a7c3db93f507d2043214fc2910b06084caf88711052b25e41ac4291807e033c61e42158f6e254a109c04d045507c60d28a0a83830cec0f18224829f15845ba40cf807e033c0a781bb982206ea067c3c7007603440678c05029e18740ddc03b007e10ea0b3c5831e2d033e0a780cf044207bc1e3822b009a05869978bd8819f053c01d800f02c206ec0e08221078e08ac2d0804d040a059c05480cf187d07064c481bb83e2053c01f8c1102c2084c11281f10f6e58840a7803f00760054007828d05122a340e080cf021a14240dd81f3187e08546208766842707c40a7803f00760584026829483e31edc0b09621029e00ec00a800f044208ac2d0804d0b8e0814067810d02ce142461f861107d106eea23805a82c305841e3803f029e30440b0814f007625ec19b810d0a12053c01d828d02c20eec1de854082c30ccc007803f02c20b148e09661062e00fc10d4161980a4cbc0a740cf829e) (ReplayFast.packedGroup 6 0x72c024948f01ba3834480930b05d509ae2558e1f1bce129400c85af092221bc1138be884c3162c26c425b9da6250c763883b1cd103062c584d90862377c06084ab269e10c46f28dc90afe00646e891a503be201445787ff23b6377c06084ab1b8e12942158dd91bb6003c009825b1bc2508c6eb843f04c21b74578844b196d09862bf85390d3e373c2a589010a1a105a12dc57f03be201445794810ce24a941ff84d51bad092600c822a847f3a046f88487093e440211ac2b7260a217a117ced3045e3b42100c5610d021a14aa340f3a4be36bc07941fb8a7a14fc3c5960c83ef008c33e41f58d6a1bc4340835e83a31a94495873a833f3d3c4638f6281ff1c3407f85850ba2331470e965d0032008c3d892592716150419a819927de04d4b1640ff8e1a13843868585009a0cec1de85ef0401017e02f8df081e733dc64e402381fe056402680f3087610cc032870b0276008c21481d10e7223a2011c0ff009a008c00e870b1aa63c742c282350f62067a0e8c70b01fe01340cf41a98c52493445d4037806e3d4a07fc0f301fd05de2b38e5c81ff1c2c2c285d30be23c5a011c023260a03fa011c023260a05dc00c870b0b0a14ec05e843b011e020c0d4938f03a24ad413041d1817a499c24041a9a60a11c2011d353004505de38584b72b5502b605680f31cfa02b474083fd1cf20586a6f80ee815b39f40568e7681ef194461640ad88060fdc74087911cf100162c1800480c31b3c94f40058b420744002858711ea1742002c00500c2276421d827d0edd01860028abb00c2087ca2380ad0c7e0e1c1fa84ed241e487c67c811b1aa64a0407b8afd01224cbc2818cc319562acc523840c81ef342c263932f122902b610f80ac800b00140308c790236087c67c8160815b18bc1468287027603dca2b40058ede046c03082070e8653cc00282a504fa10ea002d3cf051e0de4056829908223b440028e4480c3046c2e980610c2e2aea030c1a900c2006c08d87eb0ba61bfcaea838f070e0ba43518abf071a046c6028c7880c3046c3f592e903524f3c1c68c7900c205dc24c40618ba62c7c337873308760184a9241a982361facaea828d18f233e40bbc0951809046e982801d009a11f433e81770b921ebc3358a61023610c41558c7882ef19f433086330ec253ca0a5d305003a28142344141a446078209fc4a7101d047666a8cc3023a23fcb108c510f7104761e38331021a04746f6412f8f4216e49134125821a2eb46f8411da68a1572083c07b1d21041626c867c8183371c6ee8de5098a3722015cdcf1c720974706401980564d1c015861d0056186400c825b0056013452d8382803300ac12d804d1aea0fec982801d0b1610c43dd838312a2052c4b7812d268a14f426c852319060924008801907c62d3424e84ab235e1a4203fc293193101ae255806989aa0fb2017c1c9039e3f6a015c02f0056070c29f859326a6096c231932f096e524a017c02b04b64d4c0d48462805700bc034806b0c4600ac6ca88812a5100ae017825b0b12056403489bf00d6188c9a2842b252a00744818b5329be14fc29e86b724be331419a81970332066c3c5878d07be1abc901831328e607d4015823f072e357a034c069026a4d64017876523da096c0ac8589176e4fcc0cb807f1dfe3d641b68ba080ff15d412d8159003a1aa414b950e80d31c24017c02f0b1610c409a842b268a2d3c77a8625266a589ca518af300d2521c1f1800f002601fc0608545027623ec1ce826b034d03069a283f10ee22a4c291407f9b2a54a4970923b2a3a0674285878b08f6113c4734069805e04d49a28b4f086201a40178135268a2d3c1ce825b005e162c09a9345169e4cd43128979027610c41038987044a360c4b681771576140c03d4069837e54a425c836e805f01ac034935900fe4964411802f04b60cc428587bf25c2543c08682cd09aa182203fc069005e1efc1ac802f04b601a459e806b26b20cac1989319059a01746f68bad11fe04bc7ca809080d301ac034807f176e4fcc0cd818303f6047419a40b386ca18ec3b5407f80d20cd4a6f8069066a1edc035882325c20e746dd406980d601a409280b3020a0304411807e8183041406080b309da01a4092825b065e00bc03583150bf21ec48f6861f0b6623bc3b5810d0a3607dc9f787350c7637cc2138911175a540468584ef0ac6095c6938d18820b01a436c825b065e01ac50a81050f621d741d68c3c820b096c197806b018201a4092839d037e0e5469594a309a62854a8740c1816601a412d832f005e01ac00e80c12a1e135449a8a91187901fe5d0898706ce06fc5038d2b00fe0962060c5831046168c6a987b1046902ce034825b065e4eb42d18a8280d3096c197802f00d6142c62e802f04b60cbc5b3850b00d62edca9482cd0ffa3a52017c06b003a4d144bc802f29462bcc09f80c12afe317419a8395073a10d42818f19028206fc9708105020e4ff418187890f1a02cc4d58e7100d20bf41ae413f80d625e40178af30182007409f9345294602a46dd413f92f24d1412d81bf25c254a4083807f142604fc19a878b182a1f52060c97900d600bca5180a915e6132428180c129f655c2060c4c90a060b8400d9574805f4d64017818301821d749ac802f0f62007419a83b90c3e47b41c98135142a4fcc0cb895505ba2ee4a8740c188fe))))) (q (q (q (ReplayFast.packedGroup 6 0x397433482ab17de0a34699842d14861d5c27840d7874e006494a84631cba19a406b828d24b225a206bc0930219012e94a804b12f24a54021c0ef0121002602e8549118a20d4321837c800f3a84027800701ce4a540048043230e035c23f84b3230245dc33a80ef01fa10c48c28699118a20248c391850aee3ff409881da81fb039c8c391770cea3d1472e805d04f63ff2077c6dd01f9035e94a80430012012e1d38a4c8087002496884b9007e4d3c72e86690456010a004c03f003228c407784b9021a136444b81750a9e1f6c6439695049a0024068810101ae012a080d1ed00320a240a781a681df3b2c073c0e70dba13b4077929501fb038c37540ef81ce1b7494a80e30dba14dc72e80190cd21b7427692591b124aa2073c4ed29be0242071c587077d002e2c385d0800f013c750800b000d03763278bee8017002c06e8e5d01b319a41128043abde2fba017ce5d0cd2193c1128bee80174a5427680dd00322932003cea1000e4a54769400991463b4a003cea1009e002451880190d26037401f8043005e038c25c810d021e054404987db000e3f6c1a790011f623fec801856f1ffe16541e7848b0e96002c7fc80d90a1a039c40682311f75039e06b8e7081b35414a5740d7889211341c28344800f00fc25c810f01b204340498a310032001c8be918b219a3d2c245803101de52e436e82ed1311001e2bf803f0972043c06c81511462035c813917b1b6e431c7a191790cee00c497682770e96219ca5c87ff2bb60dc45c382650d36001c179880b0c8e176c42c81eb104249aa06bc03f0972043c06c80d71e22039c81540d78cea0f3c2bf8151005e03f48c48f4721920d1c754859525da1ffc43380d71132513c00382d90bae415419e89f081fb376c073c74b091600c431c40e3808600bc518801901ba460c8148ffd230a16548bb8693230205a43a5800b0c7245a4018842d1e89010e518801901ba00fc0748f150f2a460c8148ffd22ee46142b881cb0b2a039c08487230a3e46040a88f450e96002c018916904ca414c1a687fa80131a4c750804f01ba002478a8a4c80131a4c750804f001205d406e8d6d149900263498ea1009e03745188a4d0972002401790cb204243047ed8f31218e15c4373859500620f3c33a8f010b76077c3ff9487113217ec86640098d26037452684b914620d940e78677001236748118fe11e6a43dc87885950afe00c41e780e303be52e43ff880309b2521c17880d71132229c2a890f905b2177c13b833d208a27c4003804321ea055c43340098d2603745268a31024e1b9c080809122c203f478880310011049e800902d1e9245ec1778cdc82030374373809122c23ec407ec2ef04462f8207ac64f1cb9002625c94870afe077c3ff80d71016002481682ef056216648bd848322b5002633b857f03be1ffc37380091e0240bc3a5902a81df15fc6b381de81bb161c06e80ef25a2018c07a80d101fa4b4433e8c371cb903f6968896481eb00fc0ba827d1a7e397454d83c7046903be11080dda5a23b2c06e80ef1cba28c403b80ff08c6013400e92d10b0e04ec271896524b221b2077d2d10e2614f203bc0ff08c64b4401f80ef0f1e0cc49b6807681bb03fc00c8a3125a2397415580dd0dba03d4675818f01fa3b2c764810101d221d461a410180ba2fac2668ff722ba12146df40fd871e03d6968867c81bb4b441e2404f840e3a8468285d916ba161c07e804e81b71d2c11940c18116244a03bc4ed009a4aa459884fd09ee1c0438985911546009c099810880eb3974155812d070501ae00c83c6809300544b440478032088a022c53d0a7e1e2c62c402b9576543a00ad30524b623aa006c42b0862030413091a5002a0034015857f03be201c02280491c8609740234049a34a15fc0ef88070f9e1ffc8ed806b00920974724815b094a0404a868e4701ea38e2035cdff1bd6425c2f2843d28fa01ac6fe40499e0e01dc5c4815b0091011e7618df9094a257a022c43104c2469400a80c1005615fc0ef88070f9e10ac022825104fe451c783848d000101161308019002a0304006802b08560114b3a806b00ea08841558e631bda040472f40458bda10ac2c58569026a1892015c42b1dce3814763815b00b22d14433400d802a0304215825b002a0984060842b001a00ac76184a51bf100ae2bf802b094a3b344218e62805715fc024400d886209848d280150afe077c3ff91db018210ac015807500b200346ff8dfd1bf637dc287860c801b01641e6857f03be201c3ef87ff23b6072400c80db01ba3a0c6ac8eb71d9a3b5421f80df240e049c1f4841b001a01140aa86df0dc6178402388a081bb056c080889d00ba397a03acec31bf21314760402b886209848d280150afe077c40387cf0fbe030421584ab00563b0c6fc848d00e900ae2bf801900563ac44218e588057016422e91a50afe077c40288af100e1f7c3ff91db00563a0c6ac8dff1d9a036c21f841b0832152c2f085e30a261a7c41b86df0dc620ba015c57f005601266fd88431bd900ae02c91a50afe077c403889102b6219ca86802b0a5e2402015c2511cde00ac21f844d196d00562188261234a0064060842b0b16385c6f38e251c3e01640ad8101094a386c255826b1c4250b40078013002a508c70a80490b4202a438881a30cc20344705811d1a81012670b83cd1c0e) (ReplayFast.packedGroup 6 0xc0403b40fd811a19f4081858301f9040e30c80e08197023433e8019019612dcb3a82c4819719f406580230b12023430c8019295a32e435b8c7d07e2040c0078b4d0da5032e33e8023013f023400c85a6811b02340268248811b18d4b2486190cfa00642c1866312fe168c2f4816d053e470416284d900ed00fe09a809f019605a4215858b268a0e7401f808c8197027c1ef858b013e4d144bc80cb09d6049c00c89ea824f00642e9812719ae59d45828325059e2bba093cbef08aa116c53e40cb813e162c9a28169086210ac00e89790ee210f43088019024e3b744f58d290ace25340658fc920ca3c8469286d52061049e4bc801913d6265c2b38bef024e116c1924127a0c2349426f409f8b160f8c009948700ee10ac0938af3013e4c2c174409f824e162cb1382f702de528c9a2948700ee05a4218842b003224040968771016e566c54989eb053a241404f81d6825b589c17b816f025a4d140c28a93053a095a0c2d335003236ac411822b0556398a0b7d49302ab209ca6f412d9056249c6d241278b16521c03b8c7d290e02343089345290e01dc2c58169085600641cb83512616049ca6f89eb02a9049e2c5816908560064093822b025a27aa093d3450b16007400c815513fe1edc093871a82ab00640208997133e2fbc5ab8155221105a6218842b0b1654a40df84d90a8606743c6844f0821055e218858b268a54a40df84d906dd04160ab813f0b16521c215803f89b200fc08295290a7e14f420882f50212066c3c5802706c5055e09f858b09b22eca09fc13500ef01dc00c8131027e084c070c019078e1eec30e92e101c2261c1ce899f1ce904fe00c83c7009a4d1c9b0861d130e0e740cc861305564182046c43102fe02348a38a66811b05fc22d9147173101de03b842b003204c40468041027e04b60968283082104fe1ec804f00ee02340988041001a537a046c019026210741158a7917de2c24006823c80ef01dc046801513ba04fa03bc58b266a10c40ab8015268a01dc14241578862162c99a82f702ae4d14a9c841104a5055e218858b266a589c2158771089e29a40d0819d04d20e6c142413f88620a12098c019078e04443b281310c3a2732088c131086205fc30c80191a0e4c1421881330046044420e8a7913e6360a099c0190c3a14b2098c131096e496400c8131096e04fc0228132827f056440c4133885604c425884b708fe10c400c81330b960c5c4608970826304c4a95813e82ab20ac4dc845b1d9d04fe2c581330eca10ac00e843100322bac4818cb911660e3c20e8a7917e62fa45f68525171104ce00c8159045504c6098862300321adc9b9858b0d761a0465c935d001e32440e994df0a0e16c40cb802302220fcc639835f160225b2098c135190104b62cf863f12f20fcc007942c824f161c3888a6312fd005600a80d0812b070c4ba4015812a49bc00a4121827e01f2087d27108f24582085cea1091212843a9917f284a01f2020c0190081041e18a871f133d04061cb86f11be503f62cf83eb0a0a174207ac3170f2e04842d2840a81d7006439640e78d9a109203bc8fd073901665b38e8080af04b472e404ba23a1d348c84003800e3a8401f804f252a000c25c934f1d2203bc750804f000e3a4400184b9252a00fc9a7804b086e0e0402c80772326462c801818502be2014433883300ae0dec82b833d051a4a5a03bc003097200fc9a7804b07023a44968807720023974334828d0b9d01de94a803f09724d3c02c8ed325da2014457880711221ddc98e854b09b2154c96892951b4201dc07a80fc80ef12e496892af0a1a01dc2da918880ef057c2984059a5a23c0c7a587770f823972025ce91000612e494a803f09b2154c2b6934f085a012c8c991d9231645b402c820520ae076c3ff880523b622bca1f89c50a1a4abc8be4059800600fc25c934f2316476494a9193085a3a4426c85530aa215b440981db100a22bc4e2807722f9012e001842d007e12e49a792951d2213642a985510ada4b440259005102610b47fc8fff23c622a445780591f76039c7fd848b1915039e21684b900ef03ac957930b29b253d202cc2371e2a3f6a025c27508c21ddc40188a70c0a177407a916a8007000c94a804b00b201dc88d8f3b0e9610c488f407781de1d3c2188f4680b3012c0018077252a01c474880ef0e9e162ca43918121ea4ea46b2847f0dd20842025c003252a44848c680ef08623d34215815f22de0164890900504e6219a004d3550c35000e94a804b0b16521c2188d6508fe10ac0049121231a3d348bf916f02be143c299888b11260b5c3e880031a7a09cc80240098096162c215948708fe35942188009223246047a2917722d2057c2878533111622448ed88c328fa151c64540098096521c23f843100ee3a4473e86e900123972025d29500ee012c3b7822117e501de07380770096089207ed191231227148bd4077a52a012c07380fd08fe12cc74880191d96397403b822f07c103f61d38107029e4a541d3803f01fa040409a937d16ce4964a94824102162d844d34101a52a0e9c07e80190ede1b9443284fb0a022db207ec019230e3ff48c282750e9a1ddc6998e5c81df219436b40d7903250b2025c0d70096039ea6f83c481af035c29f8199096614f43c584e71576012c10f8019252a11fc0b740d7829e0e9c025801901ae)) (q (ReplayFast.packedGroup 6 0x1c0068457245647bc5ed4061a002135c7f0404da5a210ec01d8061009a06ac8e6826f0e2e04ec9688099116e1e4c31a806d086610a417a81468133071c030c04d25a20b1404c871101ca00ec9a3922b298e0182072d2d108750266968843b028a04ec02692d1058a168401d8087013a58a4a6382f501ca02641014145a68e043207bcccf1cb900de0ca846d006d007600e8144802b005407b416d802a05b2075c01d01d505de00a8176817b005405e4273802a1042079c01d01e505ce00a817284e30054313411d802a047212ac01d04a909be00a857c84db0074235426b803a1632134c01d06a507b600a81ec84cb00543764263802a0d22037c01500dd098600a94ec84970054125425f802a0f4212ec01d0751096e00e8296812f007404b4257802a28b2121c0150485093e00e8798810f0054043424d803a2f120c0c01d0301092600e873c848300745a5423d803a110a11bc01d11e9031e00e80c6846300541d64147803a051a117c0151a81089e00a83aa843f00544154217803a297a109c0151219084600a8ba8841b00545ce4205802a27b204cc01d013100a600a802883ff005447f41f7802a2a820f5c01d143d07a600a8c0483c7007450b41db803a27da0ecc01517b1075e00a88ec83a700744f441d1803a273a0e7c0151565072e00a8aac8393005455e41c3802a2aba0e0c015155506ee00a8ab48367005452841a7802a29e20d2c0151511068600e856a832700545324185802a2a620b8c0151551058e00a8ae482bb00545584141802a2ae209cc015149d044600a8a6681c7005454240d9802a2bea06ac015156d007600e801599960052068c9870c761db2055c25f02820b52041c69708cd00569a9801480cf24ec16f4015a4de309c3f88789038624cc92d80d10156020c5d984631146078c10381c30032019c0e98b53095a15cc00a80d88157035405580830032019c595913d02224c1456094d116fa15641af824f050e261c8408c2c81a30704041409582724c8499981628107020c06885ab0129034606880830b2608ac071801518f103460e1932f12660aac5358e5281070344041847f227a49c425f83110a1638fa068c0d10b264cbc088815d086205c49a2822711ae236a0aec0150b264cbc0e19305078e088403388d70ba638a2047c59709cd020e9978343010608840b881c302ba064a041c185044e593c068808f010606845e387f111ae1e2c4fd41a185f20ca20aed30502ba018a0c2d32f0309064e0338bcc830b08840c9417183864c142c193530c4a208c9f6813a82bb14242e941458f6a1e1207bc01d0d9a0c7431f850701be16142e081d10d761a0cb0b40df8f6e1b44aa2819b13c60f2c2e3964c81b320040cf891d127e145c0ae80df22a223ca027c2d1088900e601c874b0942013a03dc8b10f3e1a8a030c0610d4500fe7088e9100f600fc745803901ee3a6c06c8e7501fe3a7474b82711092229c2df8e5481ef006473a80d9807e3a2c03d8e9101b23a7401184031d290366057803f1d1607942508e96807f3a4406c80f71d36034401f40f781b2374c03d8e9104ee03dc74e80d1028903de2fc802301fe3954146852d01ed05162fc80d9051a1a4c06c8dd304ee17e43b78e970e96360c54b40d988623a6c4688e911caa19442bd807b085a3a5c7479219115622b4448880901b23a7407f8e75015e05c4aa18df281b322246f992d114620514749850f2d2501ee74c81a5030a069c72a82171d222e840d080d904a23a6c326807b12da3c944378e971d3a0d5c74941a7834a3a440c28ba103420a320d2c0fd1d323a440c28ba103423a6c2e78e54834703f45f741a193ba00fa0c2cba11d22061474d818faa5600fa0c2ce991c7a177c748864d04c651ec4918e5482e3384414d92d11d2a3a5c1d384bd09663a7474986e90e9619d44688da082df046c07e416d812615920b4d0b921761d2c8594133855e32aa03ac9450a960a2a01fc00d007d013e10683c8800f013c00380fd001a01d40f493051cba50cc45885d916ba28dc2d081ff05f6076442f404f809e04b62f880fc809f003472e9433116228dc0038d07001a07a465340079c3203f409981f71bb6003403a8251025a06ec0278511100e05a4003815b1da6129444e4169826604b40278133001a07a49828b8914f104ce0068ed10266386403a827d1d9a391401c80fd00ea094432285df0f8e0c6c24a8ed300463b2a099c67d009e3a8403a827d01fa09440068023150210b4255800702661fbc801413380ea094400686450376574c3ff880310d2229c099916d2326462c2a6917c800f003403a8007165a013c12886451f323d547ce83711c0903be07781a48267486424d9050813f027c75a412d87b2003421d4127801a48aa088c0151cb90416006866a820706cc1b483b681fb003433440e1801a07a2065c0190eca2edc065934f252a0444009868507aa181c17340cb8c1e01dca8740bd80421dfa03bc765017a1d643af815913a628841e0400d8266187403b800d2a1e186430a84d9001a0064065822b027e0cfc07040cbac8e0036305861501960064026802301fa04140b68bf50686003207ec04d055601dc63c40cb8c3a00641098170813f3ac42008ece811b3ae40018dfa80ef01dc026809e80ef032c07e808d0c320064b3a8cef058a4d3ca43800f0026) (q (ReplayFast.packedGroup 6 0x543c2c4800d003214243db80530df6350c65c82951dbe238c4288045026501a66ca805980420034662809f00ed00860c78013001a00846ca80590b0601a44114059801a027c0c78058813f559422d81d680ef063c00c80a911c50086006807f002a004c00c85f9048601dc0108509021a01bc0228df102020c64191809f08b6334c5cc8da717de53ec295837700f233340ec87c8813f004c28387b70a12005400c81c1034e301c367821529f60b6c0f1824908ee2e0a037ccc308b6073a010c00d00ee01fc009801900de310c281812508b6008203fc1c308b632c2037c07700de084c22d8d7c80ef2d0c22d81b280df02441938c43107a232c094845b132606ea031c06301b2115c696406388b611540b14045974a116c0ff4015802a0034139402183ae09c200bc6850eb2096a00ac021008a005c13f8014808b162c2c185530a9e011400c950f19de0ab202bc019043100860068019078e012472e4015802a397400c83c7001a27ac0f44015802e00641e3804500420d94009800d0a1218fc23c8015009e136424940218b121d940374017802e00842c5858300c6003457994a3008a015c173801b07e2543a02bc0210b16160c00c8cef2a1d0086031800d00264cd401084d90862094a010c063001a2bcc02282f7266a0d8400c801319de208ca87401780c6011400b872f0e6a0ba49408021298a094c8f68226802f438c031804500260034342857500ee096c00b84b700ae01dc30791ed0ebe00342ba858904d6097477c80bc80ef00342ba85890026589c413879a80c7018c218828124da005672e800d003207644ec950f002a39f2037c01318fa14243cd406380de2b240bf80130032018c011821904562dda031c04500ee004c00c8e7d268a018a03bc111001a2e645cb84930fba18f45c6406f808a0064037816726f901be310806b008a004c78a84bb0a1201a6128800d003227ac4cb899f03d234ea031c5090f9501564c3839d1e65011600980450b16136409f4045a68a011402a80191cf9016600c88e280ab006464e8cef2a1e02a42ce85a106190116022801309da003400c87b70a124d142a18199037e1f94086813f00aa097c00985090f6e150c0df810d027e0114249806902410156086822f04c62bdc702404580260114284802300321c1c276800d268a150c0cc81bf0fca47c40988ea100aa016487a8df100ba128c12f40558032184c2d3950e808b004c00c804504a201ac02a8fe100b21ec4648888108fe52c47504059803243d40098fe10a8606fc8f8813116190156009802300320afc02a87b111023314ab84045801a00647898557078647b43af8543032e3d641b690d3057e011202ac589001a00643118611198a1ad4136867f193a117c4cf404f9986073c65b89a31955005600984ed001a00640ec81e90082005411081ef1b4e013c102404581220124ab281d7173e18a40528191146a2cfa00bc0cb02e1004e035800d008a012400b80190086015431f800d27f21b2c63887f50b061b244d48a0f008a01ac009824127ea04eca9c898707f1015600b800d0081011600b800d0082010c00c93f90d921b2c0f540178086006438f8016808701ac0a38623001a01142c486b51aa61a040218013003254a429f8c9d032e01fc0fa90d3031e2c4a022c00d008a056463888191971011600c8d9f0f6e16c43a040438026006402240138086004c173855b00321a24ab593f90152005e1e3806e8027010c916800d0032004c074807700aa4964438822b13d6005c0ac88cf269e027a02ac0770036010c10185592cc207f4916813901d2006403189c9062e16a400c805900aa246202cc71f047e130c02c409f8ff204ca03bc01901da006c0098043245a01dc08380d3031e10f427283ef0442035c04f4077803600840098043245a17ac21580770c42093c6e540d381d200640098043245a041c0c7934f174e034c26186850442018c58788e503d501de00c807700c5041e54180ed0036010c9168019020e242c2d18c892841041e021807724b20c5a03bc019044101be00680190456041c740806f11e1010e5db801900ee315c3cd81fb150600640c7804280ef00642c181930d9e1edc9fc896f0d0a01dc5a44193815200642d081fa80b3291c02c410b92c63b3408581e482e300342c486f6828f006403181591a4104ee0c78e5c81d70064a87822301d6511a090c1211d4103de7d580f71ed9020e041926d046904be03685d2810704bc5eb8147027604bc1558083046a0e345f94147825e0aac653838b16ed04ee09782ab046a0dfc5f14083826e1ca419e8147036204bc15e8bef001a01b4048836502e22c240418be914460f1c09d8be7062a241c5f54171828e04bc15e8bef001a0ae45118257000d051e0d3812f86ca01b4155823507160e341bf8091025e0ad40e581c9022206cc39481370f424b6c0d78083041a04ec9f281ba825f0aac11a806d01220dfc1c6838b06ca2e3462f818518da2c9c3948137010604bc106813b18cd020e3d08082828b01b419d413b878e140c5d183368237115c003406d823601b409d832d03d104ee9a28333023504e617182e50036534a08dc3c700da07a204cd26d03d101b63da800d245619a408d806d268a091c15982cb02e236544bc8139032607dc1918c3080db00340369345048d01b60d387b50572) (ReplayFast.packedGroup 6 0x1445ca807f017a32c40e1845900d214ac65a81351d4101a605c8cb50186070c05e8cb100fe11640138ddb150201a2061c07f017a32c40e184591d4102e60138051026a54040868f8c80d3009c6558051172a01fc21e8015017a32c40e184590a5623e2013c07f087a005405e8cb10c52070c0528069196a2ce4027809112923e5443c8a35195a324c63080490a061b4436c82c303a6266401382e880d3070c0288b95036202f4658807f014a01a42948caf017632b497788610fce2ce408c80c309ee056c0954069838602f4658807f08b2029403480df195a4bbc4308853167212d43278ae080ab070c03f80a5017a32c465692ef10c2232c21e84f5032202e402a81d881bf01fc05e8cb1038601445ca81b10f46157c5f28459014a18a41648c250a06037c0488b390a023b6a06fc1c300a22e540d880bd196201fc22c843d2a8a037c0cc81d9085e0f9468f406980fe02f465881c300a22e540d887a30abe2f9422c80a50c520b24612843d002a01a4281919b01ce024406f8b3903b24d5459240e78a022ce2034c07f087a005405e8cb103860d0432d9163016a0762028c051195655040288cab167201fc21e8015017a32c431481c3014a02440df88791f2a252451a8c61192632b40248b730da202746a780f1250205e2028c051195a11fc8f68cb500d232bc29282a90d6e59a4773406980a232b415491ed00a232b423f8b39017a32c403f86290386029404886b710f23e5451a8c6119260124a978b730bea487c493405183862ce403f80bd00d22f940288049096901a605e8cb123da32d43d181c3167206d42af807e80a347b465a8051195e132c23f814d193e1ca41d080bd19621e8c59c84f3023201fc314806908ba039c43f84d081cf11fc59c807f03861b0c363809119260cbc08781ef07a63182034c0bd196247b465a87a302862ce403f8629038614742098bb110c61e1c36186c70122324cb0f81d909690146034809100fe10f428684cb23da06fc3db8cb500a214941f38eb680d32ce405e8cb100fe18a403480e680ff02f403f8ca901da070c0278021017a32c459c80f50b5e16dc5f287b712f232ac27e92e12a02040c63081d9014602dc0338117063a0cbc6494103996a02f46589501021a040420a8c25073a261c2fe911e81eb070c59c80bd1962013c65a87a301ea215445a940318c24f3c4bc83e5195613f420740f58386013c43e88870f6e53ec9708979195e0e245ca8cab08ba13044a58cac81db32a405e8cb1012216d40e18b3910f23e546308c93138207a42e98e64817b070c05e811b1951039e8f68cb4819b2c9459c40c5803a47b454f808b0991013e0278bb680cf32b4a808119016d013e0b7804f23da007428481351cba34bc6d2404f82de017402795890cd9013e0ec8043009e01b400e806702a602d409a801d0b1e08f40f9823680cf007403685c10b8e08da02dc1350b1d013e13f81ad0029010e021801d00321dba021c043003a1eb412a876a808704d4021926d0a1201b400e91ed0ede34bc00c8c771ca5010e00e80130edd00763d686ad0d56013c02d802300860074520876d049a09a4399859f00da039c6598187074e2a04316401d80b6019c35286ab0df220944958023003a013c35691ed026a0434076406780b603fc1e3405b80b6496402d870f078d016e02d86fb00ce00540ed80cc80cf016c387822b083a031435286ab0d5a47b43d680670eda209c0ea892b01e70e9407a8df080cf016c387822b083a031435691ed0eb61cd45b583a51be5016e062801d009e1a9435587ad026a0a8403681d900b608ac112892b0dfa019a076c1d9054103168f686ad0219013e35680f323da2e5c655804f06e60da461493f11941007635286ab126e052c00e404f82de031435680f3009e076c0aa40c58d5a03cc8f6875b0e6a1d643998b97039e32846608cab06d205bc0868cc3045e37cc3d580ed10821f5c41b810302b6116c062410386d204dc9d3851500e2104c09a843881e705bc08e40ed972e040c65040db801a060a00ec00d0039020623f808081b3003450a40d7800e05da056c0ff015900162c2800481a700346b840cb801a199205ec00d144502e622281c2816f06d4318402d807a00b2054c5b5121d01de245846480d7006450e40698f420632030cf1f01b63caa02cc57b24221acc98e405797423c943b7405583de264c18a822080a73a846c9848f1d910086035805900ae014c12880210026006402a85890046220435b847f0a06215c01580f280ab018402b8021002a003402a8e5d0b36076202ac021001a01540298021002a004c00c80b90c824db420a8771279e0a94627842b10de09fc28189170c02434a030c05900ae008400a8013003201849b693cf1576140c4cf86b716ae43ea030c00d004205da02cc057001a006410382ba80af008400a800d003201ac02b936d044205da02bc0210026141c55d806b002a00349e7805583b23972029c013001a014c2c483090aad014e006801310462bcca518021002a006402a8a3f0a0e0854029898b0856083c0858ea080ab0034009882300aa055c6c9800d0026208c02a81570042024400c805700c213b4750950f03ca11fc250848f0616142a02ac00d0026208c010801901224d1402a402180320f1c0104053947e02da010c05900d2004c0108023031e)))) (q (q (ReplayFast.packedGroup 6 0x8e494690cb241e0c1c8e08e3480070034017918f0052580c001896b100a22bc2c083d901f202348c880330456020c4ec80b504c21354025917b00a6322a019c00307b200a400696030076024c8e68053118d00be00183d9001a03e404680292c063b44af7802f004e21bc4518053006500fe01482510076003401f84050ca6009c4518093239a35b47518eab1b1e0d5c753403f805200347748651004e228c006802900723ba43288027012609446c7803f0e96043423f8ce2807f003401480391dd219441288603115a20243bb94b319c100e604e8d6c8053003472e8e67187a3c947058011083a08ac013845b0c9a04d40b480e2801b008c968804100520034705402980824b4421d802325a2010401f820700b200a413e803902ea043417a8503284100e602e837900fa00e40308b8b1d5619443a5877680c33a9c1fb8eb6807339147508ed100723b32014d26d005200fe000812e805300040ec804100461dbc02c8287047201841108093005200043b780ef04ca00fa030c00100461dbc87681ef0052053c64e8bd080b3000402e804100460aac3368059010e05cc0b6826f044247b494981ed11d603bc5e881ef08b6084202cc04101c901463118020808300040a78040809b00042c192e30fea010426a894a801b0034734400b821a11fc25d800b0f89004600c8011114639a2012c04d004a39a494a8023187901362e68e66804b397473385771e0a078440188a7004a19344dd8e62804b00349688e648023000472e800d25a2002c34985ff198628c40a4400d9cae13747338577001a00441ed94b10872212c12882771242099c4579297069a0182006c00d00231284731400d89ba002c733800d002252c413a867304c241fa008c115004a1d2ca58884b0ce2094444792af04de14340a88532801b13747338e63004a00e4a588675207209d4130907a801711fc25c84af1cae137400594a7010d002e733857707b652c4425827711c222bc74f8f26800f00745904001800203f43dd8051001a0414319800b0875000633e80fd0e2e001c0008717078e4d1c0b78051001a0a241ce40078cfa1c5c1e385c3001a01340708979268e05bc3dd8051087650b40088001072e0d34093807b06863704079897e80030f1c0708007268e05bc0048001007e0d6c19189f280ab3c249014051825a19f402887b50a12015401e8a8126ba28fc065405580a2141c070806d058a2aec63c405181c229ac00f404f836e1c9c3d2837701f60592019c05d076100c63a5804e803f39f400f8e77031e3a1c0198e0f003e39dc0c780ad1d1233b47418e870062374402892d11d02125c02c4051803e39dc0c78e8919da3a0c7438df1009f129402c4031803e39dc0c780ad1d1233b47438031000209842168df11cf600d440b944280633a0c00f8e77031e3a1c71d8e0f014e15ec0188dd1009e37c42168e7b00a202b47448a3119da073473f4051803e39dc0c780331d0d013e00f8e77031e3a1c0278e0f006a007c73b818f1d0e15ec71d8e8919da02aa018ce0f003e39dc0c78e871c76177c01880ad1d1233b498e40319c1e00c400f8e77031e3a1c71d85df1d0a19342d6400180a23a2400f8e77031e3a1c0008e7b1d0600fc70788d504ea37c403b8a311cfd014600f8e77031e3a1c027c0ad00673a143268027845610740d14001807e3a0c00f8e77031e3a1c0198df1085a37440008e850c9a009a000ce831ba2057c00f8e77031e3a1c13c875125a202b47408e89092e14d444987d11a4a0002019c01f1cee00cc74280ad085a00fc744801f1cee063c7438e831ba209e469287cc806700fc741801f1cee063c743864d085a009c6e8401f8066007c0108e86806701447448e8309421d0c8f6804f1ba200cc42588af111e355c6f88e0f046639ac0748109019e394a027c01f1d0e01447448e830942004c00a801f1d0e003472983c7009e160c02a81ad1b1a020c28489ea80ab0a0406d80d2803f0f640338e830bf2383c423801f00d20152033ce0f00ce00fc13a94b107b201ca033c0671c1e3a0c2fc83d904c238ec05380391d1202b47428071083a231c203848904363a044378e7e80cf0f6440b8df11c1e39dc03395731d1101ce033831e80d312840344071858a3a147298cd704520372034c343118d019e05688e280ab3a24028c0ad009f3a142028e7c803f37442fc8e0f108e013c729806d01060aac14682890532238c7078e77015a007c74495731be205ac18285d2809f39dc10392ed100e213447180ad1d1200cc74140279a4a2952004c1c300a22e5403f843d002a02f4034807100e630940278009187e0762004c04f196a070c05e8cb100fe18a422c80a50012217445c87d70199002605e8cb1009e32d43d181c300a22e540d8807f014a002405e8cb10b6a024403f81c300a22e540d8804f196a1e8c2af8be5004e1164052843d1672540403380b70cae358a027c051172a070c0348073184a013c048807f017a32c40d887a70abe2f9402a8027195613ec2da8071087a005422c80a5026a4fc421c8413176206a443081d910a6103c1f2847316722dcc7ca8c9280d301a40138051038602f4658807f08b254040868f9880d301a40138cab00a22e5403f843d002a070c05e8cb108b2149c29584a3195e32d451e88e9009e1ce404885b5021a3e6a034c0271956) (ReplayFast.packedGroup 6 0x9428180a9037500360d981b70122016c00380010392073c35b966921f601ac0e5872906d62d6a005c1d703660024048805b000e00b4494400788b6001c04880b5036600043db800303924b84004897929f6044410f81cf01aa013c32883b2800f1b743d3845b0002072400381bb0d8602d42da84f529f6035439393450366002404f87e1073e192446f400788b600040e486dd0042002c0e7800d016a06cc2da94fb01aa14940089319007600240eb8651036e001a008c045021a0202006c45b0002072400581cf2a524964088800910e606ca005c00103921b749a28503017600240eb952901aa14f429f81110f1606640474007812200040e484ed0a062684b3481ce800b06e40d94003838a1efc920833100da0032000c7b123da4d6409a8bb727e6066c00b8011086610ec03280010a0600143b394f3160e392c1eb803308a206b455d8003098e014400d94230449000e21d82510006002c7054005976e00042818135002210ec2198065002e4fcc0cb87b1095a1d6c0898005144a362c2118216800b04d45db80232a1d000609a80110866005c9f9819b032e2edc9ac87b123da000430b9585002a0014011875b2a1e135426d811300de0b7a002d585087610cc032876729e62c1c725872f07ae0a9443581a100ee31942c78005000e088401f4015a3da043409a8011087610cc03293f303362edc3d8801529e61f647258d0b1736114200acbb70002185c8f68135002e4d6401181d5002a00746c3807500190076086805f09aa543a00ac315057d00068f6810d026a00445db87b1000200543b38cb31a15000609a80110876005c00e827d27e6066c5db9359002a53cc152807700023972003ce67016209440868743062a001c103819f123a2b6c0ff9501006a4b5c7048fcc803b00445db91ed005e005600e850a8023005c5db813526b21ec48f680150c461d74a7d8011021a00ac0638507010600c40138c288057188c00c804c8023005c3118bb70a1203640084017a7e6066c0cb8bb7026a4d643d891ed008600dc2818057002a188c01e802b0e6a4a6c7ac876b002e1132015c36d0be600ac0234057976e04d421d876f0046015c09a843b006e23a421980650f621db428c93f3033629042288731176e140c9c5890923da4d6414380d0806f010c5db93590f6247b4086805d1be600dc520876f27162cbc07b8072806f010c30f862301660db431d803704021ae202ed1ed26b200a400640518f6228f4a7984c70d0e0b82026c031010900f62c1808880771adcb34919e806f162400a8641030100d63a58035128a152c0ee403180ba0032017c7b109fd00b62808d26804f2004ac98f70801f06fc9c8897710ee003c0458096804b08ec969878b0f1a07e415182a703e2030412c827d0339004600c822b00a20aac006ce5d001a30f40c7802d0022009c7058025005e063c0268e66804f003472e8c3d031e17fc013402f826a2d4a016ce5d001a00ec732400d805a006473380ff1cba02640068717005e021c103803118f22d54705803703be201c448803d0bee2bf4000403d810e11fc281942100360794848847f1cce423408f82e0806339a4018942d095637b47058e63098a397a018ce69007a00c204cce5d15b20584057402d805a2b642c394df013102be7978e60809b39a4018cded1cc6382c0188dcc805b008c006801f1cd237b405b802d1cae129c705804d1cce079ca5881e51ca2094413a82c1040e082c0578749148502de63c802d9cba008c0068587031e026436e85090a0e3654540942d234a37b4274802d08f201144ab40119e4a0042037c4471aaa545a000c00100dd027e000809e808b000402240b5800209ca058c001198502b60008bee8157000433640a780021482052c001185902760008128813700045d64079800201e204cc0012be1024e000824a811b00042e24089800236c2043c0011aa5020e000823080930004024407f80021b6a03ec0011b4d01ee00081e880ef00046c6407580020762039c0012a6101c60008b9880d3000464d40678002328a031c00118d101860008cba80b700040a0405980022d0a029c0011991012e0008cd28083000466640119cca0164029842d1cba010400c8e670c9a39a47058e63002237b403a820719ae34a40254059808200646cb4053808200642168e5d00b2014c025c1350095016673381690812206a029c53f03365844227404b8002018a020ce65000210741158bef1cba063c684403b88123982017c0012ba9001e1c68007003a0cea003c019000e00bc002805a805f001c00c805b0076001c1c68145013602241c382510b0e00bc19d403b80665352003c391006604341c380410076006437087ad0fb21b74019838d028a0944b2282370b42001c283813508ea20044db404180660e4404d86e107c60e340a28089070e0944086802f8dba00647338743147202c419986cf03a20c4c90f8afd06aa39a410483db005e212c2a58dee807f00042e9403b85f604e2019c033071a00ec2848135018900ee4cf80398676007a019c623000202643b786b108fe0004021825124da0cec4cf8997026a3542017c579242a0f22014c00104c5000e3c180cf0106000c00680ea80070034001803912c5000e0148251001a03e401f9603011a00bc8c7800311462d7c1158027221645ec04189d9016a)) (q (ReplayFast.packedGroup 5 0x1e940dc83af00c601d4051898110821f5c06480b512f253ec0074005840e000c0dc83af0002001459483230f6e01643d5800b000e53ec9708b471682035c57f83b50489002e02c80030abe2cea002c0030596002c00280b50b6e0032002c00b000a1edc00182cb29f64b844bc85b7001f0004008400b800a1edc00182cb0002002ca7d92e112f2003c008c04b00b201c402083b30161003e00182cb040e06e41d780070f560a4406b400b80060b2c05a800b001b000c000804b10220182005c003059606e44c187ab12b653fc2298c63043a028497f4005840e0ebc01c4003800a000c00481b3001600340d38323003d00360068d950009003600081c90222003c00681cf03fe04342958f6a801f00143db8939000a000c03a800b000200a408682710202081404986a08017002c006c9790009002e18a8005000600240d987b7000207240e784fd09524b84088400583660014048805b000207243d1800b0026496400481d7073e00340078111042614ac5198529039e20f441c80d5119602ec0dd84f90d8659449e9841f224d003e006800500164964004801300020724969800f06ea0dac3a881a503964dac03a8e66801f002c969878d0f1206fc006925903ae00240098091000207241938839105a00440248075050e2b1435e822d03964c94007865f01aa06ec28f817d02f654b40914011801649640eb809100b6001c016400d801654a4006400f864e20f4465899300b500360488005001649640048365064e20f443d8001039204441cb852b0a52073c06a80bb0021002e00280910002072402d800d001604442958529039e035428194fb0376057449780a8801706f4005400d8122016c2da8001004213b40028007039200243e9804900ea00341b2836b050e08e40e5400d8b6a1e8c3f683270f0220fc52c8654800b016c0028015003200fc1634005801e003400287bf0122016c00081c90f4649b450181c1002e06142208031062a06cc0d281bd06fe04440e58729026e16d4280967d07461fdc0c588c8802f02440028a0303821b14936805b000207243d1862b006206cc0d2837f039622344f34015878e0012008cad50375003eb298004801b001400581bd022206bc0d9400b80620692002c05b000e00040e480090016069402485fd06ea0eec0db80048017002c00480010222024402d8007039206cc0eb8a33001a0cd4016811100ea01ec0f780010392002443981cf11b206ec2818055275a024c4ec400d8002072443981cf0a02236474085030375002e00480910366075c005807b00ea00342808011038206cc0db805b001e0d944b940118366016c4e081ef02ba) (q (ReplayFast.packedGroup 3 0x53ec02040058016024402c850100060ebc03f800100961e9400280ad037202d4030800d2c0e02ac03a8053001e01c400880b12cd20c84034807916e601ac169847300ce029c4ec8729011a0c9c1168189069620e2008c1bf0002140c36893b11d0204f41748d86801f01641d7807f0002012c43983772bc602c404688410a0602ec08b8837008201a4561845d2405002e3db800100961e9400280ad000601646ca80710016003c32c80a512720ebc086809b0162040427e823909521a8403e400f8016365403880010096000c0dc80b50ee2104c21089790082003c04d8529017e0252005c0010096365403883770006) (ReplayFast.packedGroup 2 0x24d1400440018006000416880071cb900061d780010096002c0488059000a0034029809d11b2004c038400d80b214041d7807f0002012c00780710026003434b8014801b000402580030372004400680158aaa02c2009c00100960ebc1ba80a71a9e0292008cd4b29790036000804b0a4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34001 : (runProg 6 (evenMask 217) (s34001,get4 s34001 0) p34001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h36 h68 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34001 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R (R Z7275 u82 82) u104 104),(R u1 Z4 1)⟩,⟨Z966,Z4522,Z966,Z966⟩,⟨(R u36 Z1826 36),Z5262,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2776 u38 38),(R (R Z6745 u4 4) u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z276,Z3724,(R Z7519 u88 88),Z276⟩,⟨Z1112,Z4781,Z1112,Z1112⟩,⟨Z2137,Z5461,Z2137,Z2137⟩,⟨(R u113 Z2943 113),(R (R Z6824 u4 4) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3998,Z7677,(R Z484 u26 26)⟩,⟨Z1375,(R Z4908 u76 76),Z1375,Z1375⟩,⟨(R u36 Z2262 36),Z5735,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3106,(R Z6906 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R Z723 u110 110),Z4282,(R (R Z7823 u104 104) u110 110),(R Z723 u110 110)⟩,⟨Z1529,Z5072,Z1529,Z1529⟩,⟨(R u49 Z2551 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3241 63),Z7120,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7325 u104 104),(R u65 Z28 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4654,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1899 102),(R (R Z5327 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2798 102),(R (R (R Z6761 u4 4) u68 68) u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z300,Z3774,(R (R Z7549 u88 88) u104 104),Z300⟩,⟨(R Z1176 u88 88),Z4806,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,(R (R Z5525 u26 26) u90 90),Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R (R (R Z6841 u4 4) u68 68) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4064 u76 76),(R Z7717 u104 104),(R u79 Z555 79)⟩,⟨Z1404,(R Z4945 u76 76),Z1404,Z1404⟩,⟨(R (R Z2345 u110 110) u111 111),Z5826,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3122,(R Z6947 u88 88),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z748 79),Z4348,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5125,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6539,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3265 63),Z7158,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3618,Z7412,(R (R Z87 u68 68) u82 82)⟩,⟨Z1058,Z4708,Z1058,Z1058⟩,⟨Z1989,Z5352,Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R (R Z6784 u4 4) u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z374 u4 4),Z3847,(R Z7571 u104 104),(R Z374 u4 4)⟩,⟨Z1194,Z4831,Z1194,Z1194⟩,⟨(R Z2184 u110 110),(R (R Z5567 u26 26) u90 90),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u63 Z3019 63),(R (R Z6857 u4 4) u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4116 u76 76),(R Z7755 u110 110),(R u79 Z647 79)⟩,⟨Z1464,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1464,Z1464⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z5856,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3175,Z7006,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4409 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1654 u88 88),Z5192,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2682,(R Z6691 u110 110),Z2682,Z2682⟩,⟨Z3317,(R Z7199 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3683,(R Z7501 u88 88),(R u65 Z221 65)⟩,⟨Z1084,Z4751,Z1084,Z1084⟩,⟨Z2104,(R (R Z5420 u26 26) u90 90),Z2104,Z2104⟩,⟨Z2886,(R (R (R Z6801 u4 4) u68 68) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z420 1),Z3883,Z7646,(R u1 Z420 1)⟩,⟨Z1280,Z4878,Z1280,Z1280⟩,⟨Z2230,Z5607,Z2230,Z2230⟩,⟨Z3082,(R (R Z6877 u4 4) u68 68),Z3082,Z3082⟩⟩,⟨⟨Z692,Z4178,Z7788,Z692⟩,⟨Z1497,(R Z5031 u76 76),Z1497,Z1497⟩,⟨(R u113 Z2534 113),(R (R Z6027 u4 4) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3216,(R Z7084 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z889 u26 26),Z4450,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1757 102),(R (R Z5222 u26 26) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2712 49),(R (R Z6728 u4 4) u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3420,(R (R Z7231 u82 82) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R (R Z7287 u82 82) u110 110),(R u1 Z9 1)⟩,⟨Z971,Z4534,Z971,Z971⟩,⟨(R u36 Z1835 36),Z5285,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2781,(R (R (R Z6749 u4 4) u68 68) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z283 102),Z3739,(R Z7525 u88 88),(R u102 Z283 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4785 u26 26) u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2141,Z5491,Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R (R Z6828 u4 4) u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4006,(R Z7684 u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1387,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1387,Z1387⟩,⟨(R u112 Z2280 112),Z5740,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3110,(R Z6914 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z731 15),Z4294,(R (R Z7827 u104 104) u110 110),(R u15 Z731 15)⟩,⟨Z1536,Z5081,Z1536,Z1536⟩,⟨(R u113 Z2572 113),Z6311,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),Z7131,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7378 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4670,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1923,(R (R Z5333 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R (R Z6767 u4 4) u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R (R Z7553 u88 88) u110 110),(R u79 Z328 79)⟩,⟨Z1181,Z4812,Z1181,Z1181⟩,⟨Z2159,(R (R Z5534 u26 26) u90 90),Z2159,Z2159⟩,⟨Z2997,(R (R Z6845 u4 4) u68 68),Z2997,Z2997⟩⟩,⟨⟨Z581,(R Z4072 u76 76),Z7730,Z581⟩,⟨Z1414,(R Z4953 u76 76),Z1414,Z1414⟩,⟨Z2358,Z5831,Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R Z6954 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4370 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5137,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6559,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3271 63),(R Z7168 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,Z7434,(R u1 Z104 1)⟩,⟨Z1071,(R Z4733 u76 76),Z1071,Z1071⟩,⟨Z2016,Z5371,Z2016,Z2016⟩,⟨Z2869,(R (R (R Z6789 u4 4) u68 68) u110 110),Z2869,Z2869⟩⟩,⟨⟨(R Z378 u4 4),Z3858,(R (R Z7614 u104 104) u110 110),(R Z378 u4 4)⟩,⟨Z1198,Z4837,Z1198,Z1198⟩,⟨(R Z2188 u110 110),(R (R Z5574 u26 26) u90 90),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3045 127),(R (R (R Z6863 u4 4) u68 68) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4136 u26 26) u90 90),(R Z7763 u110 110),(R u79 Z658 79)⟩,⟨Z1471,(R Z4980 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R (R (R Z5963 u4 4) u68 68) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3188,(R Z7019 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4414 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2691,(R (R (R Z6714 u4 4) u68 68) u82 82),Z2691,Z2691⟩,⟨Z3372,(R (R Z7203 u82 82) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3697,(R Z7507 u88 88),(R u65 Z233 65)⟩,⟨Z1088,Z4755,Z1088,Z1088⟩,⟨Z2110,(R (R Z5428 u26 26) u90 90),Z2110,Z2110⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z6805 u4 4) u68 68) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3899 u76 76),Z7651,(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),Z4886,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u111 111),Z5660,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3087,(R (R Z6881 u4 4) u68 68),Z3087,Z3087⟩⟩,⟨⟨Z702,(R (R Z4198 u26 26) u90 90),(R Z7798 u104 104),Z702⟩,⟨Z1503,(R Z5037 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6059,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3225,(R Z7090 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z935,Z4468,Z935,Z935⟩,⟨(R u36 Z1773 36),(R (R Z5228 u26 26) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2731 113),(R (R Z6732 u4 4) u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3436,(R Z7245 u82 82),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7292 u82 82),(R u65 Z20 65)⟩,⟨Z977,Z4550,Z977,Z977⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5301,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u102 Z2789 102),(R (R (R Z6753 u4 4) u68 68) u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z287,Z3747,(R Z7530 u88 88),Z287⟩,⟨Z1130,Z4792,Z1130,Z1130⟩,⟨Z2145,Z5506,Z2145,Z2145⟩,⟨Z2961,(R (R (R Z6832 u4 4) u68 68) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z510 u90 90),Z4028,(R Z7693 u110 110),(R Z510 u90 90)⟩,⟨Z1392,(R Z4930 u76 76),Z1392,Z1392⟩,⟨Z2312,Z5752,Z2312,Z2312⟩,⟨Z3114,(R Z6925 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z735 15),Z4310,(R Z7831 u104 104),(R u15 Z735 15)⟩,⟨Z1546,(R (R Z5102 u26 26) u90 90),Z1546,Z1546⟩,⟨Z2594,(R Z6371 u88 88),Z2594,Z2594⟩,⟨(R u127 Z3253 127),Z7139,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R Z7399 u88 88),(R u1 Z41 1)⟩,⟨Z1027,Z4684,Z1027,Z1027⟩,⟨(R u102 Z1969 102),(R (R Z5339 u26 26) u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z6772 u4 4) u68 68) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R Z7560 u88 88),(R u79 Z340 79)⟩,⟨Z1186,(R (R Z4818 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2170,(R (R Z5539 u26 26) u90 90),Z2170,Z2170⟩,⟨Z3008,(R (R (R Z6849 u4 4) u68 68) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R Z590 u4 4),(R Z4080 u76 76),Z7738,(R Z590 u4 4)⟩,⟨Z1438,(R Z4963 u76 76),Z1438,Z1438⟩,⟨(R (R Z2372 u38 38) u48 48),Z5838,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3152 127),(R Z6964 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4380 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1617,Z5147,Z1617,Z1617⟩,⟨(R u36 Z2655 36),Z6607,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7181 u82 82) u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3652,(R Z7461 u104 104),(R u65 Z129 65)⟩,⟨Z1076,(R (R (R Z4737 u26 26) u76 76) u90 90),Z1076,Z1076⟩,⟨(R (R Z2028 u104 104) u111 111),Z5400,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2875,(R (R (R Z6793 u4 4) u68 68) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3864,Z7635,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1202,Z4852,Z1202,Z1202⟩,⟨Z2212,(R (R Z5584 u26 26) u90 90),Z2212,Z2212⟩,⟨(R u127 Z3056 127),(R (R (R Z6867 u4 4) u68 68) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,Z4146,Z7767,Z671⟩,⟨Z1480,(R Z4990 u76 76),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R (R (R Z6003 u4 4) u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3197,(R Z7042 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4422,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5205,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u100 100),(R (R Z6719 u4 4) u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3380,(R (R Z7209 u82 82) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z247,Z3706,(R Z7511 u88 88),Z247⟩,⟨Z1092,Z4763,Z1092,Z1092⟩,⟨Z2121,Z5435,Z2121,Z2121⟩,⟨Z2912,(R (R (R Z6814 u4 4) u68 68) u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R Z7667 u104 104),(R u65 Z449 65)⟩,⟨Z1355,Z4891,Z1355,Z1355⟩,⟨Z2245,Z5706,Z2245,Z2245⟩,⟨Z3094,(R Z6887 u88 88),Z3094,Z3094⟩⟩,⟨⟨Z709,Z4250,(R Z7804 u110 110),Z709⟩,⟨Z1510,(R Z5045 u76 76),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6079,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3229 u110 110),(R Z7094 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z949,Z4488,Z949,Z949⟩,⟨(R Z1814 u100 100),(R (R Z5233 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z6736 u4 4) u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3452,(R Z7254 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7309 u88 88),(R u65 Z24 65)⟩,⟨Z985,Z4632,Z985,Z985⟩,⟨(R Z1893 u38 38),Z5316,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),(R (R (R (R Z6757 u4 4) u68 68) u82 82) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,(R (R Z7539 u88 88) u104 104),(R u102 Z291 102)⟩,⟨Z1167,(R (R Z4799 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2149,(R (R Z5515 u26 26) u90 90),Z2149,Z2149⟩,⟨Z2986,(R (R Z6836 u4 4) u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z519 15),Z4046,(R Z7713 u104 104),(R u15 Z519 15)⟩,⟨Z1400,(R Z4936 u76 76),Z1400,Z1400⟩,⟨Z2340,Z5821,Z2340,Z2340⟩,⟨Z3118,(R Z6939 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z743 79),Z4320,Z7842,(R u79 Z743 79)⟩,⟨Z1550,(R (R Z5112 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3259 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R Z7405 u88 88),(R u1 Z45 1)⟩,⟨Z1051,Z4698,Z1051,Z1051⟩,⟨(R (R u102 Z1975 102) u110 110),Z5346,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z2846 127),(R (R Z6780 u4 4) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,(R Z7564 u88 88),(R u79 Z346 79)⟩,⟨Z1190,(R (R Z4823 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2177,(R (R Z5560 u26 26) u90 90),Z2177,Z2177⟩,⟨(R Z3015 u90 90),(R (R Z6853 u4 4) u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4098 u76 76),(R Z7749 u104 104),(R u15 Z622 15)⟩,⟨(R Z1445 u76 76),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5850,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6980,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4398 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1631,Z5175,Z1631,Z1631⟩,⟨(R u36 Z2667 36),(R Z6659 u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨(R u127 Z3297 127),(R Z7192 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3665,(R Z7489 u88 88),(R u1 Z201 1)⟩,⟨Z1080,(R Z4744 u76 76),Z1080,Z1080⟩,⟨Z2040,Z5411,Z2040,Z2040⟩,⟨Z2882,(R (R (R Z6797 u4 4) u68 68) u88 88),Z2882,Z2882⟩⟩,⟨⟨Z406,Z3879,Z7641,Z406⟩,⟨(R Z1260 u26 26),Z4857,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2219,Z5601,Z2219,Z2219⟩,⟨(R u127 Z3063 127),(R (R Z6873 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,Z4166,(R (R Z7778 u104 104) u110 110),Z688⟩,⟨Z1491,(R Z5010 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R (R Z6013 u4 4) u68 68) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3208,(R (R Z7049 u82 82) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R Z885 u26 26),Z4440,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1712,Z5211,Z1712,Z1712⟩,⟨(R u49 Z2701 49),(R (R Z6723 u4 4) u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3399,(R Z7216 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3718,(R (R Z7515 u88 88) u104 104),(R Z271 u38 38)⟩,⟨Z1096,(R (R Z4770 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2133,Z5442,Z2133,Z2133⟩,⟨(R u49 Z2929 49),(R (R Z6820 u4 4) u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z3990,(R Z7671 u104 104),Z459⟩,⟨Z1366,Z4901,Z1366,Z1366⟩,⟨Z2252,Z5727,Z2252,Z2252⟩,⟨Z3099,Z6899,Z3099,Z3099⟩⟩,⟨⟨(R Z719 u110 110),Z4262,(R (R Z7819 u104 104) u110 110),(R Z719 u110 110)⟩,⟨Z1520,Z5062,Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z6147,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3235 63),Z7112,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z960,Z4502,Z960,Z960⟩,⟨(R u36 Z1820 36),Z5245,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2753,(R (R Z6740 u4 4) u68 68),Z2753,Z2753⟩,⟨Z3464,(R (R Z7265 u82 82) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R (R Z7276 u82 82) u104 104),(R u1 Z5 1)⟩,⟨Z967,Z4524,Z967,Z967⟩,⟨(R u36 Z1829 36),Z5265,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2777 u38 38),(R (R Z6746 u4 4) u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3733,(R Z7520 u88 88),(R u102 Z277 102)⟩,⟨Z1122,Z4782,Z1122,Z1122⟩,⟨Z2138,Z5462,Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R (R (R Z6825 u4 4) u68 68) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4000,Z7679,(R Z485 u26 26)⟩,⟨Z1376,(R Z4910 u76 76),Z1376,Z1376⟩,⟨(R u112 Z2269 112),Z5736,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3107,(R (R Z6910 u82 82) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z727 15),Z4286,(R Z7824 u104 104),(R u15 Z727 15)⟩,⟨Z1530,Z5073,Z1530,Z1530⟩,⟨(R u113 Z2568 113),(R Z6190 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3242 63),(R Z7121 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7336 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4656,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1900 102),(R (R Z5328 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z6762 u4 4) u68 68) u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3794,(R (R Z7550 u88 88) u104 104),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z4807,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,(R (R Z5529 u26 26) u90 90),Z2154,Z2154⟩,⟨(R Z2991 u26 26),(R (R Z6842 u4 4) u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4066 u26 26) u76 76) u90 90),Z7718,(R u79 Z556 79)⟩,⟨Z1411,(R Z4949 u76 76),Z1411,Z1411⟩,⟨(R Z2347 u111 111),Z5827,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3123,(R Z6948 u88 88),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z749 79),Z4362,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5127,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3266 63),(R Z7159 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,Z7423,(R u1 Z100 1)⟩,⟨Z1064,Z4722,Z1064,Z1064⟩,⟨Z2001,Z5362,Z2001,Z2001⟩,⟨Z2855,(R (R Z6785 u4 4) u68 68),Z2855,Z2855⟩⟩,⟨⟨(R Z375 u4 4),Z3848,Z7572,(R Z375 u4 4)⟩,⟨Z1195,Z4832,Z1195,Z1195⟩,⟨(R Z2185 u110 110),(R (R Z5569 u26 26) u90 90),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3024 63),(R (R (R Z6859 u4 4) u68 68) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4120 u76 76),Z7758,(R u79 Z648 79)⟩,⟨Z1465,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1465,Z1465⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z5866,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3177,(R Z7016 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4410 u26 26) u90 90),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1655,Z5193,Z1655,Z1655⟩,⟨Z2684,Z6703,Z2684,Z2684⟩,⟨Z3320,(R Z7200 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3684,(R Z7502 u88 88),(R u65 Z226 65)⟩,⟨Z1085,Z4752,Z1085,Z1085⟩,⟨Z2107,(R (R Z5423 u26 26) u90 90),Z2107,Z2107⟩,⟨Z2896,(R (R (R (R Z6802 u4 4) u68 68) u88 88) u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z426 1),Z3884,Z7647,(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),Z4881,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u111 111),Z5626,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3084,(R (R (R Z6878 u4 4) u68 68) u110 110),Z3084,Z3084⟩⟩,⟨⟨Z693,Z4188,(R Z7792 u110 110),Z693⟩,⟨Z1499,(R Z5034 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3218,(R Z7085 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z917,Z4452,Z917,Z917⟩,⟨(R Z1762 u100 100),(R (R Z5223 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2717 49),(R (R Z6729 u4 4) u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3432,(R Z7236 u82 82),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R (R Z7288 u82 82) u110 110),(R u1 Z12 1)⟩,⟨Z972,Z4542,Z972,Z972⟩,⟨(R u36 (R Z1840 u4 4) 36),Z5292,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u102 Z2782 102),(R (R (R (R Z6750 u4 4) u68 68) u82 82) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z284,Z3742,(R Z7526 u88 88),Z284⟩,⟨(R Z1126 u88 88),Z4786,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2142,Z5492,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R Z6829 u4 4) u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4008,Z7685,(R Z507 u76 76)⟩,⟨Z1388,(R Z4924 u76 76),Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u100 100),Z5741,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3111,(R Z6915 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z732 15),Z4302,(R (R Z7828 u104 104) u110 110),(R u15 Z732 15)⟩,⟨Z1540,Z5087,Z1540,Z1540⟩,⟨(R u113 Z2573 113),Z6339,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3249 127),Z7132,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R Z7379 u104 104) u110 110),(R u65 Z34 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4672,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1956 102),(R (R Z5334 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),(R (R Z6769 u4 4) u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3816,(R Z7556 u88 88),(R u79 Z331 79)⟩,⟨Z1183,(R (R Z4813 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2164,(R (R Z5535 u26 26) u90 90),Z2164,Z2164⟩,⟨Z3002,(R (R Z6846 u4 4) u68 68),Z3002,Z3002⟩⟩,⟨⟨(R Z587 u4 4),(R Z4074 u76 76),(R Z7734 u104 104),(R Z587 u4 4)⟩,⟨Z1425,(R Z4955 u76 76),Z1425,Z1425⟩,⟨Z2367,Z5835,Z2367,Z2367⟩,⟨(R u63 Z3137 63),(R (R Z6955 u88 88) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4372 u26 26) u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5141,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6583,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3273 63),Z7170,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7437 u104 104),(R u65 Z126 65)⟩,⟨Z1072,(R Z4734 u76 76),Z1072,Z1072⟩,⟨(R (R Z2024 u104 104) u111 111),Z5372,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2870,(R (R Z6790 u4 4) u68 68),Z2870,Z2870⟩⟩,⟨⟨(R Z379 u4 4),Z3860,(R Z7615 u104 104),(R Z379 u4 4)⟩,⟨Z1199,Z4838,Z1199,Z1199⟩,⟨Z2189,(R (R Z5575 u26 26) u90 90),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R (R Z6864 u4 4) u68 68) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4140,(R Z7764 u110 110),(R u79 Z659 79)⟩,⟨Z1473,(R Z4984 u76 76),Z1473,Z1473⟩,⟨(R u49 Z2518 49),(R (R Z5991 u4 4) u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3194,(R Z7020 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4416 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5197,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),(R (R Z6716 u4 4) u68 68),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3375,(R (R Z7204 u82 82) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3701,(R (R Z7508 u88 88) u110 110),(R u65 Z237 65)⟩,⟨Z1089,Z4756,Z1089,Z1089⟩,⟨Z2112,(R (R Z5429 u26 26) u90 90),Z2112,Z2112⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6806 u4 4) u68 68),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3919 u26 26) u90 90),(R Z7653 u104 104),(R u65 Z441 65)⟩,⟨Z1287,Z4887,Z1287,Z1287⟩,⟨(R Z2241 u111 111),Z5661,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3091,(R (R Z6882 u4 4) u68 68),Z3091,Z3091⟩⟩,⟨⟨Z703,(R (R Z4200 u26 26) u90 90),(R Z7800 u104 104),Z703⟩,⟨Z1504,(R Z5040 u76 76),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6063,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3226 u110 110),(R (R Z7091 u88 88) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z940,Z4470,Z940,Z940⟩,⟨Z1808,(R (R Z5229 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R (R Z6733 u4 4) u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3437,(R Z7246 u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7293 u88 88),(R u65 Z21 65)⟩,⟨Z979,Z4624,Z979,Z979⟩,⟨Z1871,Z5304,Z1871,Z1871⟩,⟨Z2790,(R (R (R Z6754 u4 4) u68 68) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z288 102),Z3749,(R (R Z7532 u88 88) u104 104),(R u102 Z288 102)⟩,⟨Z1142,Z4796,Z1142,Z1142⟩,⟨Z2146,(R (R Z5510 u26 26) u90 90),Z2146,Z2146⟩,⟨Z2965,(R (R Z6833 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4038,Z7694,(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R Z4931 u76 76),Z1393,Z1393⟩,⟨Z2318,Z5817,Z2318,Z2318⟩,⟨Z3115,(R Z6932 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4314 u26 26) u90 90),(R Z7832 u104 104),(R u15 Z737 15)⟩,⟨(R Z1547 u90 90),(R (R Z5103 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2597 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3254 127),Z7144,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R Z7400 u88 88),(R u1 Z42 1)⟩,⟨Z1038,Z4688,Z1038,Z1038⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5341,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2837 127),(R (R Z6776 u4 4) u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R (R Z7561 u88 88) u110 110),(R u79 Z341 79)⟩,⟨Z1187,(R (R Z4819 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2171,(R (R Z5540 u26 26) u90 90),Z2171,Z2171⟩,⟨Z3012,(R (R Z6850 u4 4) u68 68),Z3012,Z3012⟩⟩,⟨⟨(R Z591 u4 4),(R Z4090 u76 76),Z7740,(R Z591 u4 4)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4964 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2373 u38 38),Z5841,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3153 127),Z6971,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4390 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1627,Z5166,Z1627,Z1627⟩,⟨(R u36 Z2661 36),(R Z6615 u110 110),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 Z3294 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R Z7469 u104 104),(R u65 Z130 65)⟩,⟨Z1077,(R Z4738 u76 76),Z1077,Z1077⟩,⟨(R Z2029 u111 111),Z5401,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2878,(R (R (R Z6794 u4 4) u68 68) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3866,(R Z7636 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,Z4853,Z1235,Z1235⟩,⟨Z2214,(R (R Z5585 u26 26) u90 90),Z2214,Z2214⟩,⟨(R u127 Z3057 127),(R (R (R Z6868 u4 4) u68 68) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z676,Z4158,Z7768,Z676⟩,⟨Z1481,(R Z5005 u76 76),Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R (R Z6007 u4 4) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3199,(R Z7043 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4424,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5206,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u100 100),(R (R Z6720 u4 4) u68 68),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3392,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z261,Z3708,(R Z7512 u88 88),Z261⟩,⟨Z1093,Z4767,Z1093,Z1093⟩,⟨Z2125,Z5436,Z2125,Z2125⟩,⟨(R u49 Z2914 49),(R (R Z6817 u4 4) u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3982,(R Z7668 u104 104),(R u65 Z450 65)⟩,⟨Z1356,Z4892,Z1356,Z1356⟩,⟨Z2246,Z5707,Z2246,Z2246⟩,⟨Z3095,Z6889,Z3095,Z3095⟩⟩,⟨⟨Z711,Z4254,Z7807,Z711⟩,⟨Z1514,(R Z5054 u76 76),Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R Z6087 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3232 63),Z7107,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z950,Z4490,Z950,Z950⟩,⟨(R Z1815 u100 100),(R (R Z5234 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R (R Z6737 u4 4) u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,(R Z7255 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R Z7318 u88 88),(R u65 Z25 65)⟩,⟨Z988,Z4646,Z988,Z988⟩,⟨(R Z1894 u38 38),Z5320,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2794,(R (R (R Z6758 u4 4) u68 68) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u102 Z292 102),Z3769,(R (R Z7546 u88 88) u104 104),(R u102 Z292 102)⟩,⟨Z1168,Z4800,Z1168,Z1168⟩,⟨Z2150,(R (R Z5518 u26 26) u90 90),Z2150,Z2150⟩,⟨(R Z2987 u26 26),(R (R Z6837 u4 4) u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4048,(R (R Z7714 u104 104) u110 110),(R u15 Z531 15)⟩,⟨Z1401,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1401,Z1401⟩,⟨(R (R Z2342 u110 110) u111 111),Z5822,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3119,Z6941,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z744 79),Z4324,(R Z7844 u110 110),(R u79 Z744 79)⟩,⟨(R Z1551 u90 90),(R (R Z5113 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2621 113),Z6439,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3261 127),(R Z7155 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7406 u88 88),(R u65 Z66 65)⟩,⟨Z1052,Z4699,Z1052,Z1052⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5349,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u127 Z2847 127),(R (R Z6781 u4 4) u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3832,(R Z7565 u88 88),Z349⟩,⟨Z1191,(R (R Z4824 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2178,(R (R Z5563 u26 26) u90 90),Z2178,Z2178⟩,⟨(R Z3016 u90 90),(R (R Z6854 u4 4) u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4100 u76 76),(R Z7751 u104 104),(R u15 Z634 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z4971 u26 26) u76 76) u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5851,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6985 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4400 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1644,Z5177,Z1644,Z1644⟩,⟨Z2669,Z6663,Z2669,Z2669⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7195 u82 82) u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3666,(R Z7490 u88 88),(R u1 Z207 1)⟩,⟨Z1081,(R Z4745 u76 76),Z1081,Z1081⟩,⟨(R u36 Z2049 36),Z5415,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2883,(R (R (R Z6798 u4 4) u68 68) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z411 1),Z3880,Z7642,(R u1 Z411 1)⟩,⟨Z1273,Z4858,Z1273,Z1273⟩,⟨Z2223,Z5602,Z2223,Z2223⟩,⟨Z3068,(R (R (R Z6874 u4 4) u68 68) u110 110),Z3068,Z3068⟩⟩,⟨⟨Z689,Z4168,(R Z7779 u104 104),Z689⟩,⟨Z1494,(R Z5011 u76 76),Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R (R (R Z6015 u4 4) u68 68) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3210,(R Z7051 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z886 u26 26),Z4444,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1737 u38 38),Z5214,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2705 49),(R (R (R Z6724 u4 4) u68 68) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3412,(R (R Z7220 u82 82) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3719,(R Z7516 u88 88),(R Z272 u38 38)⟩,⟨Z1100,Z4773,Z1100,Z1100⟩,⟨Z2134,Z5456,Z2134,Z2134⟩,⟨(R u49 Z2930 49),(R (R Z6821 u4 4) u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z472,Z3992,(R Z7672 u104 104),Z472⟩,⟨Z1369,Z4902,Z1369,Z1369⟩,⟨(R u36 Z2256 36),Z5730,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3100,(R Z6902 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R Z720 u110 110),Z4264,(R Z7820 u104 104),(R Z720 u110 110)⟩,⟨(R Z1525 u26 26),Z5065,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2548 49),Z6159,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3237 63),Z7113,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z961,Z4504,Z961,Z961⟩,⟨(R u36 Z1821 36),Z5246,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2755,(R (R (R Z6741 u4 4) u68 68) u104 104),Z2755,Z2755⟩,⟨Z3465,(R (R Z7272 u82 82) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,(R (R Z7277 u82 82) u104 104),(R u1 Z6 1)⟩,⟨Z969,Z4526,Z969,Z969⟩,⟨(R u36 Z1830 36),Z5266,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2778 u38 38),(R (R Z6747 u4 4) u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z281,Z3735,(R Z7522 u88 88),Z281⟩,⟨(R (R Z1123 u82 82) u88 88),Z4783,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2139,Z5463,Z2139,Z2139⟩,⟨(R u113 Z2947 113),(R (R Z6826 u4 4) u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z492,Z4002,Z7681,Z492⟩,⟨Z1381,(R Z4919 u76 76),Z1381,Z1381⟩,⟨Z2271,Z5737,Z2271,Z2271⟩,⟨Z3108,(R Z6912 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z728 15),Z4290,(R Z7825 u104 104),(R u15 Z728 15)⟩,⟨Z1534,(R (R Z5074 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u113 Z2569 113),(R Z6226 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3244 63),Z7125,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,(R Z7346 u104 104),(R u65 Z30 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4664,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1905 102),(R (R Z5329 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2801,(R (R (R Z6763 u4 4) u68 68) u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R (R Z7551 u88 88) u104 104),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z4810,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,(R (R Z5530 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2992,(R (R Z6843 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4068 u26 26) u76 76) u90 90),Z7724,(R u79 Z557 79)⟩,⟨Z1412,(R Z4950 u76 76),Z1412,Z1412⟩,⟨Z2354,Z5829,Z2354,Z2354⟩,⟨Z3124,(R (R Z6952 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z751 79),Z4364,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5135,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6551,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3268 63),Z7162,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z7427 u104 104),(R u1 Z101 1)⟩,⟨Z1069,Z4728,Z1069,Z1069⟩,⟨Z2002,Z5366,Z2002,Z2002⟩,⟨Z2859,(R (R (R Z6786 u4 4) u68 68) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z376 u4 4),Z3849,Z7586,(R Z376 u4 4)⟩,⟨Z1196,Z4835,Z1196,Z1196⟩,⟨Z2186,(R (R Z5570 u26 26) u90 90),Z2186,Z2186⟩,⟨(R u63 Z3025 63),(R (R Z6861 u4 4) u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4126,Z7760,(R u79 Z656 79)⟩,⟨Z1468,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1468,Z1468⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z5955 u4 4) u68 68),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3182,(R Z7017 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4411 u26 26) u90 90),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1656 u88 88),(R (R Z5194 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2686,Z6705,Z2686,Z2686⟩,⟨Z3324,(R Z7201 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3686,(R Z7504 u88 88),(R u65 Z227 65)⟩,⟨Z1086,Z4753,Z1086,Z1086⟩,⟨Z2108,(R (R Z5424 u26 26) u90 90),Z2108,Z2108⟩,⟨(R Z2906 u104 104),(R (R (R Z6803 u4 4) u68 68) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R Z7648 u110 110),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),Z4882,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u111 111),Z5636,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3085,(R (R (R Z6879 u4 4) u68 68) u110 110),Z3085,Z3085⟩⟩,⟨⟨Z694,Z4190,(R Z7793 u110 110),Z694⟩,⟨Z1500,(R Z5035 u76 76),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6043,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3221,(R (R Z7088 u88 88) u104 104),Z3221,Z3221⟩⟩,⟨⟨Z922,Z4458,Z922,Z922⟩,⟨Z1765,(R (R Z5224 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R (R Z6730 u4 4) u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3433,(R Z7238 u82 82),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,(R Z7290 u82 82),(R u1 Z18 1)⟩,⟨Z974,Z4546,Z974,Z974⟩,⟨(R u36 (R Z1842 u4 4) 36),Z5295,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨Z2783,(R (R (R Z6751 u4 4) u68 68) u82 82),Z2783,Z2783⟩⟩,⟨⟨Z285,Z3745,(R (R Z7527 u88 88) u110 110),Z285⟩,⟨(R (R Z1128 u82 82) u88 88),Z4788,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2143,Z5496,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R (R Z6830 u4 4) u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4020,Z7687,(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z4926 u76 76),Z1389,Z1389⟩,⟨Z2295,Z5750,Z2295,Z2295⟩,⟨Z3112,(R Z6916 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z733 15),Z4306,(R (R Z7829 u104 104) u110 110),(R u15 Z733 15)⟩,⟨Z1541,(R (R Z5088 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u113 Z2575 113),(R Z6354 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3250 127),(R Z7133 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7380 u104 104),Z35⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R (R Z5337 u26 26) u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2824 63),(R (R Z6770 u4 4) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3817,(R (R Z7557 u88 88) u110 110),(R u79 Z334 79)⟩,⟨Z1184,(R (R Z4814 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2165,(R (R Z5536 u26 26) u90 90),Z2165,Z2165⟩,⟨Z3003,(R (R Z6847 u4 4) u68 68),Z3003,Z3003⟩⟩,⟨⟨Z588,(R Z4076 u76 76),Z7736,Z588⟩,⟨Z1427,(R Z4959 u76 76),Z1427,Z1427⟩,⟨(R (R Z2369 u38 38) u48 48),Z5836,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3140 63),(R Z6957 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z758,(R (R Z4374 u26 26) u90 90),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5145,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,(R Z6587 u110 110),Z2645,Z2645⟩,⟨(R u127 Z3291 127),Z7172,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7441,(R u65 Z127 65)⟩,⟨Z1074,(R Z4735 u76 76),Z1074,Z1074⟩,⟨(R (R Z2025 u104 104) u111 111),Z5392,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2871,(R (R Z6791 u4 4) u68 68),Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3861,(R Z7616 u104 104),(R (R Z400 u68 68) u88 88)⟩,⟨Z1200,Z4848,Z1200,Z1200⟩,⟨Z2191,(R (R Z5578 u26 26) u90 90),Z2191,Z2191⟩,⟨(R u127 Z3050 127),(R (R (R (R Z6865 u4 4) u68 68) u104 104) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4142,(R Z7765 u110 110),(R u79 Z660 79)⟩,⟨Z1478,(R Z4988 u76 76),Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R (R Z5995 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,(R Z7021 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4418 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5201,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2695,(R (R (R Z6717 u4 4) u68 68) u88 88),Z2695,Z2695⟩,⟨Z3376,(R (R Z7205 u82 82) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3703,(R Z7509 u88 88),(R u65 Z239 65)⟩,⟨Z1090,Z4757,Z1090,Z1090⟩,⟨Z2113,(R (R Z5430 u26 26) u90 90),Z2113,Z2113⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6810 u4 4) u68 68),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3974 u76 76),Z7657,(R u65 Z446 65)⟩,⟨Z1341,Z4888,Z1341,Z1341⟩,⟨Z2242,Z5662,Z2242,Z2242⟩,⟨Z3092,(R (R Z6883 u4 4) u68 68),Z3092,Z3092⟩⟩,⟨⟨Z705,Z4206,(R Z7801 u104 104),Z705⟩,⟨Z1508,(R Z5041 u76 76),Z1508,Z1508⟩,⟨Z2541,Z6067,Z2541,Z2541⟩,⟨(R Z3227 u110 110),(R Z7092 u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z941,Z4482,Z941,Z941⟩,⟨(R Z1812 u100 100),(R (R Z5230 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3439,(R Z7251 u82 82),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R Z7307 u88 88),(R u65 Z22 65)⟩,⟨Z981,Z4626,Z981,Z981⟩,⟨Z1885,Z5310,Z1885,Z1885⟩,⟨(R u102 Z2791 102),(R (R (R Z6755 u4 4) u68 68) u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3756,(R Z7534 u88 88),(R u102 Z289 102)⟩,⟨Z1153,Z4797,Z1153,Z1153⟩,⟨Z2147,(R (R Z5513 u26 26) u90 90),Z2147,Z2147⟩,⟨Z2976,(R (R Z6834 u4 4) u68 68),Z2976,Z2976⟩⟩,⟨⟨Z512,Z4042,(R Z7701 u110 110),Z512⟩,⟨Z1394,(R Z4934 u76 76),Z1394,Z1394⟩,⟨Z2319,Z5818,Z2319,Z2319⟩,⟨Z3116,Z6934,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4316 u26 26) u90 90),Z7836,(R u15 Z741 15)⟩,⟨(R Z1548 u90 90),(R (R Z5104 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2598 49),(R (R Z6387 u88 88) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3256 127),Z7146,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3604,(R Z7403 u88 88),(R u1 Z43 1)⟩,⟨Z1046,Z4692,Z1046,Z1046⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5344,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u127 Z2840 127),(R (R Z6777 u4 4) u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R (R Z7562 u88 88) u110 110),(R u79 Z343 79)⟩,⟨Z1188,(R (R Z4820 u26 26) u90 90),Z1188,Z1188⟩,⟨Z2172,(R (R Z5541 u26 26) u90 90),Z2172,Z2172⟩,⟨(R Z3013 u90 90),(R (R Z6851 u4 4) u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,(R Z4092 u76 76),(R Z7744 u110 110),Z618⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4965 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2374 u38 38) u48 48),Z5844,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3154 127),(R Z6975 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4392 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1629,Z5167,Z1629,Z1629⟩,⟨(R u36 Z2664 36),Z6619,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3295 127),(R Z7190 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z194,Z3656,(R (R Z7470 u104 104) u110 110),Z194⟩,⟨Z1078,(R Z4740 u76 76),Z1078,Z1078⟩,⟨(R u36 Z2036 36),Z5402,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2880,(R (R (R Z6795 u4 4) u68 68) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3874,Z7637,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1257 u26 26),Z4854,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2217,(R (R Z5586 u26 26) u90 90),Z2217,Z2217⟩,⟨(R u127 Z3061 127),(R (R (R Z6870 u4 4) u68 68) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z682,Z4160,(R Z7776 u104 104),Z682⟩,⟨Z1482,(R Z5006 u76 76),Z1482,Z1482⟩,⟨(R u113 Z2528 113),(R (R Z6009 u4 4) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3200,(R (R Z7046 u82 82) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4426,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5207,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u100 100),(R (R Z6721 u4 4) u68 68),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3394,(R (R Z7213 u82 82) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3715,(R Z7513 u88 88),(R Z269 u38 38)⟩,⟨Z1094,Z4768,Z1094,Z1094⟩,⟨Z2130,Z5437,Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R (R Z6818 u4 4) u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3986,(R (R Z7669 u104 104) u110 110),(R u65 Z452 65)⟩,⟨Z1361,Z4893,Z1361,Z1361⟩,⟨(R u36 Z2250 36),Z5725,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3096,Z6890,Z3096,Z3096⟩⟩,⟨⟨Z714,(R (R Z4258 u26 26) u90 90),(R Z7814 u110 110),Z714⟩,⟨Z1515,Z5057,Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z6091,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3233 63),Z7108,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z951,Z4494,Z951,Z951⟩,⟨Z1817,Z5236,Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R (R Z6738 u4 4) u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,(R Z7256 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7319 u88 88),(R u65 Z26 65)⟩,⟨(R Z995 u4 4),Z4648,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R Z1896 u38 38),Z5324,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2795 102),(R (R (R Z6759 u4 4) u68 68) u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3771,(R (R Z7547 u88 88) u104 104),(R u102 Z293 102)⟩,⟨Z1171,Z4802,Z1171,Z1171⟩,⟨Z2151,(R (R Z5519 u26 26) u90 90),Z2151,Z2151⟩,⟨(R Z2988 u26 26),(R (R Z6838 u4 4) u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4058 u76 76),(R Z7715 u104 104),(R u79 Z550 79)⟩,⟨Z1402,(R Z4939 u76 76),Z1402,Z1402⟩,⟨(R (R Z2343 u110 110) u111 111),Z5823,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3120,Z6944,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z745 79),Z4340,Z7846,(R u79 Z745 79)⟩,⟨(R Z1552 u90 90),(R (R Z5114 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2622 113),(R Z6465 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7156 u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R (R Z7407 u88 88) u110 110),(R u65 Z68 65)⟩,⟨Z1053,Z4700,Z1053,Z1053⟩,⟨Z1977,Z5350,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R (R Z6782 u4 4) u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3842,(R Z7566 u88 88),Z353⟩,⟨Z1192,(R (R Z4825 u26 26) u90 90),Z1192,Z1192⟩,⟨Z2182,(R (R Z5564 u26 26) u90 90),Z2182,Z2182⟩,⟨(R Z3017 u90 90),(R (R Z6855 u4 4) u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4104 u76 76),(R Z7753 u104 104),(R u79 Z645 79)⟩,⟨Z1447,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1447,Z1447⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z5854,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3165 127),(R Z6988 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4402 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1645,Z5178,Z1645,Z1645⟩,⟨Z2678,(R Z6675 u110 110),Z2678,Z2678⟩,⟨(R u127 Z3299 127),(R Z7196 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3668,(R Z7491 u88 88),(R u1 Z212 1)⟩,⟨Z1082,(R Z4748 u76 76),Z1082,Z1082⟩,⟨Z2083,Z5416,Z2083,Z2083⟩,⟨Z2884,(R (R (R (R Z6799 u4 4) u68 68) u88 88) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z414 1),Z3881,Z7643,(R u1 Z414 1)⟩,⟨Z1274,Z4876,Z1274,Z1274⟩,⟨Z2224,Z5605,Z2224,Z2224⟩,⟨Z3071,(R (R Z6875 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z690,Z4170,(R Z7781 u104 104),Z690⟩,⟨Z1495,(R Z5029 u76 76),Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R (R Z6019 u4 4) u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3212,(R Z7052 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z887,Z4446,Z887,Z887⟩,⟨(R u102 Z1755 102),Z5215,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2706 49),(R (R Z6725 u4 4) u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,(R Z7227 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),Z3721,(R Z7517 u88 88),(R Z273 u38 38)⟩,⟨Z1110,Z4776,Z1110,Z1110⟩,⟨Z2135,Z5457,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R (R Z6822 u4 4) u68 68) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z3994 u26 26) u90 90),Z7673,(R Z482 u26 26)⟩,⟨Z1370,(R Z4906 u76 76),Z1370,Z1370⟩,⟨(R u36 Z2257 36),Z5731,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3101,(R (R Z6903 u82 82) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z721 u110 110),Z4266,(R Z7821 u104 104),(R Z721 u110 110)⟩,⟨(R Z1526 u26 26),Z5067,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2549 49),Z6165,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3238 63),(R Z7114 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z964,Z4506,Z964,Z964⟩,⟨(R u36 Z1823 36),Z5260,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2768,(R (R Z6742 u4 4) u68 68),Z2768,Z2768⟩,⟨Z3467,(R (R Z7273 u82 82) u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R (R Z7279 u82 82) u110 110),(R u1 Z8 1)⟩,⟨Z970,Z4532,Z970,Z970⟩,⟨(R u36 Z1832 36),Z5267,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2779 u38 38),(R (R (R Z6748 u4 4) u68 68) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3738,(R (R Z7524 u88 88) u104 104),(R u102 Z282 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4784,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2140,Z5486,Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R (R Z6827 u4 4) u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z503,Z4004,(R Z7683 u110 110),Z503⟩,⟨Z1382,(R Z4921 u76 76),Z1382,Z1382⟩,⟨(R u112 Z2274 112),Z5738,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,(R (R Z6913 u82 82) u110 110),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z730 15),Z4292,(R Z7826 u104 104),(R u15 Z730 15)⟩,⟨Z1535,Z5075,Z1535,Z1535⟩,⟨(R u113 Z2570 113),(R Z6294 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3247 63),(R Z7130 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z7377 u104 104),(R u65 Z31 65)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4668,(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R u102 Z1906 102),(R (R Z5332 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,(R (R (R Z6765 u4 4) u68 68) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R Z7552 u88 88),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z4811,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,(R (R Z5531 u26 26) u90 90),Z2156,Z2156⟩,⟨Z2994,(R (R (R Z6844 u4 4) u68 68) u110 110),Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),(R Z4070 u76 76),Z7725,(R Z562 u76 76)⟩,⟨Z1413,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1413,Z1413⟩,⟨Z2355,Z5830,Z2355,Z2355⟩,⟨(R u63 Z3127 63),(R Z6953 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4368,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5136,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6555 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3269 63),Z7166,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7432,(R u1 Z103 1)⟩,⟨Z1070,Z4732,Z1070,Z1070⟩,⟨Z2015,Z5370,Z2015,Z2015⟩,⟨Z2860,(R (R Z6787 u4 4) u68 68),Z2860,Z2860⟩⟩,⟨⟨Z377,Z3854,(R Z7612 u104 104),Z377⟩,⟨Z1197,Z4836,Z1197,Z1197⟩,⟨(R Z2187 u110 110),(R (R Z5571 u26 26) u90 90),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3037 63),(R (R Z6862 u4 4) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4134 u26 26) u90 90),Z7762,(R u79 Z657 79)⟩,⟨Z1470,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R (R Z5959 u4 4) u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3185,(R (R Z7018 u104 104) u110 110),Z3185,Z3185⟩⟩,⟨⟨Z811,(R (R Z4412 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1657 u88 88),Z5195,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2688,(R (R Z6713 u4 4) u68 68),Z2688,Z2688⟩,⟨Z3326,(R (R Z7202 u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3688,(R Z7506 u88 88),(R u65 Z232 65)⟩,⟨Z1087,(R (R Z4754 u26 26) u90 90),Z1087,Z1087⟩,⟨Z2109,(R (R Z5425 u26 26) u90 90),Z2109,Z2109⟩,⟨(R Z2907 u88 88),(R (R (R Z6804 u4 4) u68 68) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,Z7649,(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),Z4884,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u111 111),Z5650,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3086,(R (R (R Z6880 u4 4) u68 68) u110 110),Z3086,Z3086⟩⟩,⟨⟨Z695,Z4194,Z7795,Z695⟩,⟨Z1502,(R Z5036 u76 76),Z1502,Z1502⟩,⟨(R u113 Z2537 113),(R Z6046 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3224 u110 110),(R Z7089 u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z924,Z4460,Z924,Z924⟩,⟨(R u36 Z1770 36),(R (R Z5227 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z6731 u4 4) u68 68) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3434,(R (R Z7241 u82 82) u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7291 u82 82),(R u65 Z19 65)⟩,⟨Z975,Z4548,Z975,Z975⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5296,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u102 Z2787 102),(R (R (R Z6752 u4 4) u68 68) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3746,(R Z7528 u88 88),(R u102 Z286 102)⟩,⟨Z1129,Z4791,Z1129,Z1129⟩,⟨Z2144,Z5497,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z6831 u4 4) u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4024,Z7692,(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R Z4929 u76 76),Z1390,Z1390⟩,⟨Z2300,Z5751,Z2300,Z2300⟩,⟨Z3113,(R Z6918 u88 88),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z734 15),Z4308,(R Z7830 u104 104),(R u15 Z734 15)⟩,⟨Z1542,Z5089,Z1542,Z1542⟩,⟨(R Z2593 u82 82),(R Z6359 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3252 127),Z7136,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7381 u104 104),(R u1 Z40 1)⟩,⟨Z1025,Z4682,Z1025,Z1025⟩,⟨(R u102 Z1960 102),(R (R Z5338 u26 26) u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2826 63),(R (R Z6771 u4 4) u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R Z7558 u88 88),(R u79 Z335 79)⟩,⟨Z1185,(R (R Z4815 u26 26) u90 90),Z1185,Z1185⟩,⟨Z2166,(R (R Z5537 u26 26) u90 90),Z2166,Z2166⟩,⟨Z3005,(R (R Z6848 u4 4) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R Z589 u4 4),(R Z4078 u76 76),(R Z7737 u110 110),(R Z589 u4 4)⟩,⟨Z1429,(R Z4960 u76 76),Z1429,Z1429⟩,⟨(R (R Z2370 u38 38) u48 48),Z5837,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3151 127),(R Z6958 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4378 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1606,Z5146,Z1606,Z1606⟩,⟨Z2647,Z6591,Z2647,Z2647⟩,⟨(R u127 Z3292 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7442,(R u65 Z128 65)⟩,⟨Z1075,(R Z4736 u76 76),Z1075,Z1075⟩,⟨(R (R Z2027 u104 104) u111 111),Z5398,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2872,(R (R Z6792 u4 4) u68 68),Z2872,Z2872⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3863,Z7634,(R (R Z401 u68 68) u104 104)⟩,⟨Z1201,Z4851,Z1201,Z1201⟩,⟨Z2211,(R (R Z5579 u26 26) u90 90),Z2211,Z2211⟩,⟨(R u127 Z3051 127),(R (R (R Z6866 u4 4) u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,Z4144,Z7766,Z669⟩,⟨Z1479,(R Z4989 u76 76),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R (R Z5999 u4 4) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3196,(R (R Z7039 u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4420 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5203,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u100 100),(R (R Z6718 u4 4) u68 68),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3378,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z244,Z3704,(R Z7510 u88 88),Z244⟩,⟨Z1091,Z4761,Z1091,Z1091⟩,⟨Z2115,Z5432,Z2115,Z2115⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z6811 u4 4) u68 68) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3976 u76 76),(R Z7660 u104 104),(R u65 Z447 65)⟩,⟨Z1343,Z4889,Z1343,Z1343⟩,⟨(R u36 Z2244 36),Z5693,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3093,(R Z6884 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z708,Z4210,(R Z7802 u104 104),Z708⟩,⟨Z1509,(R Z5042 u76 76),Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z6071,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3228 u110 110),(R Z7093 u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z948,Z4484,Z948,Z948⟩,⟨(R Z1813 u100 100),(R (R Z5232 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6735 u4 4) u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3451,(R (R Z7253 u82 82) u110 110),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7308 u88 88),(R u65 Z23 65)⟩,⟨Z983,Z4628,Z983,Z983⟩,⟨(R Z1892 u38 38),(R (R Z5313 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2792,(R (R (R Z6756 u4 4) u68 68) u82 82),Z2792,Z2792⟩⟩,⟨⟨Z290,Z3763,(R Z7536 u88 88),Z290⟩,⟨Z1154,Z4798,Z1154,Z1154⟩,⟨Z2148,(R (R Z5514 u26 26) u90 90),Z2148,Z2148⟩,⟨Z2977,(R (R (R Z6835 u4 4) u68 68) u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z518 15),Z4044,(R Z7705 u104 104),(R u15 Z518 15)⟩,⟨Z1399,(R Z4935 u76 76),Z1399,Z1399⟩,⟨Z2338,Z5820,Z2338,Z2338⟩,⟨Z3117,Z6935,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z742 79),Z4318,(R Z7838 u110 110),(R u79 Z742 79)⟩,⟨(R Z1549 u90 90),(R (R Z5108 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2608 49),(R Z6395 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3257 127),(R Z7152 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R Z7404 u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1048,Z4697,Z1048,Z1048⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5345,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u127 Z2841 127),(R (R (R Z6779 u4 4) u68 68) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R (R Z7563 u88 88) u110 110),(R u79 Z344 79)⟩,⟨Z1189,(R (R Z4821 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2176,(R (R Z5559 u26 26) u90 90),Z2176,Z2176⟩,⟨(R Z3014 u90 90),(R (R (R Z6852 u4 4) u68 68) u110 110),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4096 u76 76),Z7747,(R u15 Z621 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z4966 u26 26) u76 76) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5845,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R Z6978 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4396 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1630,Z5170,Z1630,Z1630⟩,⟨(R u36 Z2666 36),(R Z6629 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7191 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,(R Z7472 u104 104),(R u1 Z200 1)⟩,⟨Z1079,(R Z4743 u76 76),Z1079,Z1079⟩,⟨(R u36 Z2037 36),Z5403,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2881,(R (R (R Z6796 u4 4) u68 68) u88 88),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3875,(R Z7639 u110 110),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1259 u26 26),Z4856,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,Z5600,Z2218,Z2218⟩,⟨(R u127 Z3062 127),(R (R Z6872 u4 4) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z686,Z4162,(R Z7777 u104 104),Z686⟩,⟨Z1490,(R Z5009 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R Z6011 u4 4) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3201,(R Z7047 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z877,Z4428,Z877,Z877⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5208 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R (R Z6722 u4 4) u68 68),Z2700,Z2700⟩,⟨Z3397,(R (R Z7214 u82 82) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3716,(R Z7514 u88 88),(R Z270 u38 38)⟩,⟨Z1095,Z4769,Z1095,Z1095⟩,⟨Z2131,Z5440,Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R (R Z6819 u4 4) u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3988,(R Z7670 u104 104),Z455⟩,⟨Z1364,Z4897,Z1364,Z1364⟩,⟨(R u36 Z2251 36),Z5726,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3097,(R Z6894 u104 104),Z3097,Z3097⟩⟩,⟨⟨Z718,(R (R Z4260 u26 26) u90 90),(R Z7818 u104 104),Z718⟩,⟨Z1516,(R (R Z5059 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6139,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3234 63),(R Z7111 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z952,Z4496,Z952,Z952⟩,⟨(R u36 Z1819 36),Z5240,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2745 113),(R (R Z6739 u4 4) u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,(R (R Z7258 u82 82) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z7321,(R u65 Z27 65)⟩,⟨Z1005,Z4652,Z1005,Z1005⟩,⟨Z1897,Z5326,Z1897,Z1897⟩,⟨(R u102 Z2796 102),(R (R (R (R Z6760 u4 4) u68 68) u82 82) u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z294,Z3773,(R (R (R Z7548 u88 88) u104 104) u110 110),Z294⟩,⟨Z1174,Z4805,Z1174,Z1174⟩,⟨Z2152,(R (R Z5521 u26 26) u90 90),Z2152,Z2152⟩,⟨(R Z2989 u26 26),(R (R Z6839 u4 4) u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4062 u76 76),(R Z7716 u104 104),(R u79 Z551 79)⟩,⟨Z1403,(R Z4941 u76 76),Z1403,Z1403⟩,⟨(R (R Z2344 u110 110) u111 111),Z5825,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3121,(R Z6946 u88 88),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z747 79),Z4344,(R Z7851 u110 110),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5116,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6535,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3264,(R Z7157 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z7409 u88 88),(R u65 Z70 65)⟩,⟨Z1057,Z4702,Z1057,Z1057⟩,⟨Z1978,Z5351,Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R (R Z6783 u4 4) u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z369,Z3845,Z7568,Z369⟩,⟨Z1193,Z4827,Z1193,Z1193⟩,⟨(R Z2183 u110 110),(R (R Z5566 u26 26) u90 90),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3018,(R (R (R Z6856 u4 4) u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),(R Z4110 u76 76),Z7754,(R u79 Z646 79)⟩,⟨Z1452,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1452,Z1452⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z5855,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3166 127),Z6998,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4404 u26 26) u90 90),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1653 u88 88),Z5191,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2680,Z6679,Z2680,Z2680⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7197 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3680,(R Z7499 u88 88),(R u1 Z213 1)⟩,⟨Z1083,(R Z4749 u76 76),Z1083,Z1083⟩,⟨Z2084,(R (R Z5419 u26 26) u90 90),Z2084,Z2084⟩,⟨Z2885,(R (R (R Z6800 u4 4) u68 68) u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R Z7645 u104 104),(R u1 Z415 1)⟩,⟨Z1277,Z4877,Z1277,Z1277⟩,⟨Z2225,Z5606,Z2225,Z2225⟩,⟨Z3075,(R (R Z6876 u4 4) u68 68),Z3075,Z3075⟩⟩,⟨⟨Z691,Z4172,Z7786,Z691⟩,⟨Z1496,(R Z5030 u76 76),Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R (R Z6023 u4 4) u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3214,(R Z7083 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z888 u26 26),Z4448,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1756 102),Z5219,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2707 49),(R (R (R Z6727 u4 4) u68 68) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3418,(R Z7228 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z275,Z3722,(R (R Z7518 u88 88) u110 110),Z275⟩,⟨Z1111,Z4777,Z1111,Z1111⟩,⟨Z2136,Z5458,Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R (R Z6823 u4 4) u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z3996 u26 26) u90 90),(R Z7674 u110 110),(R Z483 u26 26)⟩,⟨Z1371,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1371,Z1371⟩,⟨Z2258,Z5733,Z2258,Z2258⟩,⟨Z3105,(R Z6905 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z722 u110 110),Z4270,(R Z7822 u104 104),(R Z722 u110 110)⟩,⟨Z1528,Z5070,Z1528,Z1528⟩,⟨(R u49 Z2550 49),Z6167,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3239 63),Z7117,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z965,Z4512,Z965,Z965⟩,⟨(R u36 Z1824 36),Z5261,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2774 u38 38),(R (R (R Z6744 u4 4) u68 68) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3488,(R (R (R Z7274 u82 82) u104 104) u110 110),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34001 ok34001)
