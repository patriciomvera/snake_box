import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 108864469696582) (lf 57349)) (node (lf 270351) (lf 13086818328) (lf 882798991627550762) (lf 270351)) (node (lf 16980091067) (lf 6641611578635998052380) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 9298276037806919712880) (lf 7315693637) (lf 7315693637))) (node (node (lf 9739988966106397196292) (lf 3522833) (lf 5460866824533992112136) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 1008906383028650038) (lf 1062950674377670712) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 123157382692916) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 882782499154460684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 18143082815497) (lf 3178821) (lf 909801897425715208) (lf 18143082815497)) (node (lf 8929043885775664726162) (lf 1008885487810838544) (lf 127550328897624) (lf 8929043885775664726162)) (node (lf 1974417) (lf 927837185985019950) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 1004406082137194534) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 3260781) (lf 7453250299084138692628) (lf 14429642899)) (node (lf 66524816023607) (lf 837768490630152216) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 7896134307331279798330) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 1098976173398679602) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1204359) (lf 8658067577) (lf 111057050501194) (lf 1204359)) (node (lf 1269903) (lf 878307490923020316) (lf 9002839868166017318962) (lf 1269903)) (node (lf 516151) (lf 8855274910680699322396) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 801715506838388744) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3522847) (lf 9002677715489687502856) (lf 2885804043)) (node (lf 1400973) (lf 927847087293972544) (lf 909830484996472892) (lf 1400973)) (node (lf 12101532535098123534404) (lf 123157785346106) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1941733) (lf 1044940126306500620) (lf 1941733) (lf 1941733))) (node (node (lf 1812111379) (lf 3260747) (lf 7231790286609372577804) (lf 1812111379)) (node (lf 7852204085) (lf 123154966773776) (lf 7852204085) (lf 7852204085)) (node (lf 133605361344659) (lf 9297978767246163886132) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980582645) (lf 1098983323579875366) (lf 16980582645) (lf 16980582645))) (node (node (lf 84628054144109948558278664) (lf 3375481) (lf 7305757411287486660628) (lf 84628054144109948558278664)) (node (lf 136351858475188) (lf 864793387331960856) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826911) (lf 9298086860234290741312) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1098983324787834936) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 172037) (lf 17249018049) (lf 1044957723190165586) (lf 172037)) (node (lf 6509830169) (lf 12886237248) (lf 945853784188928050) (lf 6509830169)) (node (lf 17248559289) (lf 8043708243428550230044) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642341) (lf 945830694914506760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1206973497100812292) (lf 3326251) (lf 8560090965708674318344) (lf 1206973497100812292)) (node (lf 11745452199) (lf 123156241842248) (lf 891820484265033796) (lf 11745452199)) (node (lf 129207314800843) (lf 16107044936) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1004403881905946644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 3211609) (lf 7453313345080875483148) (lf 14161436819)) (node (lf 134702859460757) (lf 8265123208911926280208) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 1135006070465953844) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798647) (lf 122606955757610) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 3473791) (lf 1044916484390486036) (lf 12550627475)) (node (lf 138001394393259) (lf 963883575726948376) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450662432) (lf 1117012562409111624) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70926889558077) (lf 1099000917242314812) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 134148203995224) (lf 9597689991)) (node (lf 19596607492) (lf 16643981379) (lf 882806687940509752) (lf 19596607492)) (node (lf 1876165) (lf 105564793733166) (lf 1876165) (lf 1876165)) (node (lf 7315742763) (lf 860268902083624972) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973579) (lf 3522871) (lf 846751502642413576) (lf 1140973579)) (node (lf 32439150206995) (lf 1080983768276009050) (lf 909835982286176326) (lf 32439150206995)) (node (lf 12322920488879339946054) (lf 136354072559706) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952553) (lf 122605479329812) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147925139) (lf 3490145) (lf 891789697939456012) (lf 12147925139)) (node (lf 101717107957927) (lf 11677319192) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1116992771199664182) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 909832140035276850) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85835946946058649289785356) (lf 963859940119330832) (lf 7453286339975785627690) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 1117024657037197336) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 8855446074954330406990) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975724) (lf 1044942878508122180) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 90119) (lf 2056439) (lf 1062958376529264710) (lf 90119)) (node (lf 778267) (lf 119859854393368) (lf 7748542331546732412970) (lf 778267)) (node (lf 139101174472885) (lf 6862999529118679597084) (lf 139101174472885) (lf 139101174472885)) (node (lf 827461) (lf 14965997631) (lf 827461) (lf 827461))) (node (node (lf 9740205143287027277830) (lf 3293461) (lf 7305541231908302716936) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 864793393975787578) (lf 8707908139066776682552) (lf 58827831894059)) (node (lf 1035945575395639430) (lf 102266795671606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441399517284) (lf 1004411577950584844) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1224996691971784712) (lf 3293509) (lf 945830694713180168) (lf 1224996691971784712)) (node (lf 3825639475) (lf 7084252365015470014480) (lf 1099008059235991640) (lf 3825639475)) (node (lf 63227757748243) (lf 1080959575597318190) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 1004411579695415334) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 3375473) (lf 7231925398996240449556) (lf 963870385950048390)) (node (lf 66524279119897) (lf 963869282075574296) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126021967331868826) (lf 8855446063959214129210) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1121531563521933496) (lf 882806688410271800) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335435) (lf 8658034801) (lf 1062960575552520266) (lf 1335435)) (node (lf 1564823) (lf 981891931620196380) (lf 8560136024794692288562) (lf 1564823)) (node (lf 1564855) (lf 7600923335263932383260) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1004403881100640264) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3260709) (lf 7231889363602151653384) (lf 5033517067)) (node (lf 15906201741) (lf 981891934036115520) (lf 945859281747066940) (lf 15906201741)) (node (lf 1663051) (lf 12885491776) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1062926485121916940) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570224147) (lf 3457359) (lf 8707529812508821061644) (lf 5570224147)) (node (lf 64325524299797) (lf 810727102596153360) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443400341) (lf 8855274923874838855732) (lf 16443400341) (lf 16443400341)) (node (lf 16980549861) (lf 882810541734133802) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252200188107194376) (lf 3539321) (lf 8560136008302017871892) (lf 84628054252200188107194376)) (node (lf 33539064487979) (lf 963875879145439256) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 9298167925027583557696) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 1004410481660166204) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 1098993770618060882) (lf 10000343173)) (node (lf 10805813393) (lf 589891) (lf 1098976173398655026) (lf 10805813393)) (node (lf 614467) (lf 8265105201110486532124) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 122604674023432) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731940491) (lf 3506479) (lf 7305739390291907379208) (lf 9731940491)) (node (lf 16040452263) (lf 136352529055816) (lf 9002902928456405270596) (lf 16040452263)) (node (lf 1663117) (lf 119860592590926) (lf 1663117) (lf 1663117)) (node (lf 13577380161132323242088) (lf 882786897200971796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 29138736029715) (lf 3391835) (lf 8707691942095406694412) (lf 29138736029715)) (node (lf 1098981675520925844) (lf 810733698323546136) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 103367511432038939215151126) (lf 8265123228703135580212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1062942977796333610) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 89620667195420) (lf 9003074038853966594068) (lf 14698373275)) (node (lf 138001260109979) (lf 1135020364117164056) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 1135030259721961544) (lf 942181) (lf 942181)) (node (lf 68727329235005) (lf 909834889686761540) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 129755190755420) (lf 11208351879)) (node (lf 30239724199943) (lf 1116999921649516590) (lf 9002893914660080746552) (lf 30239724199943)) (node (lf 56630151028807) (lf 119858445107246) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960235) (lf 747674510333100044) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239495) (lf 3440955) (lf 9002857859474782650376) (lf 3154239495)) (node (lf 63225878437907) (lf 1080987066810892384) (lf 1062958370959065158) (lf 63225878437907)) (node (lf 16040714439) (lf 138553498501216) (lf 16040714439) (lf 16040714439)) (node (lf 7986913395) (lf 1044916484390510612) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 3195235) (lf 909804096448970764) (lf 12147925125)) (node (lf 135802102669479) (lf 12885426200) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 8855446061760190873654) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 122607492595762) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914386186389) (lf 1134996725959720976) (lf 7453313361573549899818) (lf 103914386186389)) (node (lf 68723839311901) (lf 98966515908636) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 9150566962934502342742) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703804) (lf 1062957271447494724) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 548883) (lf 2023663) (lf 1098987168514957382) (lf 548883)) (node (lf 778255) (lf 136350381572120) (lf 8707773023381373927466) (lf 778255)) (node (lf 12685058205) (lf 8855247889082935050268) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 630578720997998600) (lf 16443613413) (lf 16443613413))) (node (node (lf 79174032212100) (lf 3490073) (lf 8707493781512778776584) (lf 79174032212100)) (node (lf 1342130966965346314) (lf 1008908582051905594) (lf 7748515319844572790844) (lf 1342130966965346314)) (node (lf 40136939708425) (lf 123157516910646) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484331) (lf 945832893937762316) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940489) (lf 3227975) (lf 1098953083654438920) (lf 9731940489)) (node (lf 64325524299827) (lf 95667175669776) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470512453668770955282) (lf 9298086850338686091310) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 1004418176765280294) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143619751945) (lf 3506545) (lf 7231952420594004721684) (lf 18143619751945)) (node (lf 11511308769138242387992) (lf 1116991671687872536) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 53332555816989) (lf 981890277923422272) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 909828286174543928) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1089541) (lf 8657969217) (lf 1098989367538212938) (lf 1089541)) (node (lf 8191210140627507527822) (lf 1116982328255512604) (lf 882803389405626418) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 9298023790048298139676) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 882780300131205128) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3211559) (lf 765686709618032648) (lf 11476885643)) (node (lf 15906349197) (lf 1080971125838446656) (lf 1044938474623008828) (lf 15906349197)) (node (lf 12175256455500754599946) (lf 123158187999296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 860278798225293332) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 3227987) (lf 7453250294686092181516) (lf 10134659219)) (node (lf 101716973740181) (lf 864770298124697616) (lf 101716973740181) (lf 101716973740181)) (node (lf 16376283284) (lf 8855301945472603127860) (lf 16376283284) (lf 16376283284)) (node (lf 9298276040563618513076) (lf 909820588183773226) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107144219) (lf 3391869) (lf 882786896999645204) (lf 6107144219)) (node (lf 67623924949035) (lf 1135012667535654936) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 981897974504865864) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 1004418178241675324) (lf 2072701) (lf 2072701)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 14966030424) (lf 882786900221427845)) (node (lf 15100813457) (lf 14362632278) (lf 7305757431078695960632) (lf 15100813457)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 1044909887320743944) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537279629) (lf 3277107) (lf 828737104401334280) (lf 10537279629)) (node (lf 1974447) (lf 1117005970372755534) (lf 945863680062013508) (lf 1974447)) (node (lf 1941701) (lf 138552290541646) (lf 1941701) (lf 1941701)) (node (lf 1657395039200706664) (lf 1004411578487455764) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 83417800140907063963435012) (lf 3277149) (lf 7748479264659274694668) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 85766739034136) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 9298239976024551850036) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 1004403883919212594) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069837) (lf 734172510832263184) (lf 6936804525309719674918) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 1117010363385823256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 8265105228598277226574) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 945863680263340100) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 134155384815708) (lf 13356032135)) (node (lf 1324114369164140550) (lf 981883685752750132) (lf 9002902921859335503928) (lf 1324114369164140550)) (node (lf 98531217821735768226848834) (lf 138550143057966) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 860285394758287372) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3350935) (lf 8560172030501967134728) (lf 11745222795)) (node (lf 11289920815357093109778) (lf 1135030264486920288) (lf 8707908146763358076998) (lf 11289920815357093109778)) (node (lf 8781650092016033906830) (lf 6715425586424339398702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 1099000914557960212) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910023) (lf 3178857) (lf 1098955282677694476) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 14630469656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438467608) (lf 8265006138411358617658) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643749955258445145505848) (lf 1044940128856637490) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6936696433977169445004) (lf 107214061027352) (lf 9002839863767970807850) (lf 6936696433977169445004)) (node (lf 11658900734477227950108) (lf 10469572636) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990819) (lf 9298167937122211463254) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 1099000917779185732) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1204357) (lf 1958079) (lf 111063492919370) (lf 1204357)) (node (lf 1319055) (lf 10469531676) (lf 7231952437086679138354) (lf 1319055)) (node (lf 9298023808194401697948) (lf 8043600157037493141532) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 1004393985495842824) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3359007) (lf 7305577260705321746440) (lf 1138699)) (node (lf 12550758539) (lf 1116999922454822970) (lf 9002893916859104002108) (lf 12550758539)) (node (lf 57730333745221) (lf 105565599039546) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980517101) (lf 122604942458892) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187977) (lf 3424585) (lf 9003056017858387312648) (lf 1187977)) (node (lf 4094107701) (lf 105562780467216) (lf 4094107701) (lf 4094107701)) (node (lf 16309248211) (lf 7084369478396991160372) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250566708) (lf 122606687322150) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 48932092846101) (lf 3277173) (lf 8560117993903508357140) (lf 48932092846101)) (node (lf 136902151184565) (lf 981884780365135896) (lf 136902151184565) (lf 136902151184565)) (node (lf 1567305453124927516) (lf 1135012667535720512) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8255332411) (lf 101161445818424) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630585349) (lf 17249050849) (lf 115455097012306) (lf 4630585349)) (node (lf 4362346525) (lf 11677491246) (lf 8560181060790966075442) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 1008892084880998428) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1004411577682149384) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 3326247) (lf 7231925392399170682888) (lf 15944059559947)) (node (lf 61026049810471) (lf 113260637044808) (lf 1062952873400959036) (lf 61026049810471)) (node (lf 14698537163) (lf 13825065032) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 860285395295158292) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3424599) (lf 801717705660317708) (lf 12013723795)) (node (lf 134702322573461) (lf 7896134284241535614992) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 963869282075738164) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1004418177033715754) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 3359103) (lf 8707754996888236507156) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 123151745351704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695256) (lf 1008923970718318664) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732019293) (lf 1044940129527726140) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 129755190755416) (lf 4764803079)) (node (lf 1400995) (lf 15033172035) (lf 846777891189915704) (lf 1400995)) (node (lf 1459205866317692932) (lf 9298275991627431346204) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136355549880548) (lf 1062972116733624328) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10537246853) (lf 3359031) (lf 7231970428395444469768) (lf 10537246853)) (node (lf 131954281660560) (lf 1117010368419266646) (lf 1044942872669552708) (lf 131954281660560)) (node (lf 129755929673868) (lf 136353804124246) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177961) (lf 945837291984273428) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931262867980292) (lf 3375457) (lf 7305793435686459179020) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 1008892084880637976) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 9150449851752004452406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 882803389875388466) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537050976269) (lf 837759150552727568) (lf 7453331373773036159014) (lf 33537050976269)) (node (lf 35738222026805) (lf 1135026961187029016) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 8265123242996786741326) (lf 1925349) (lf 1925349)) (node (lf 139105067245757) (lf 122608700555332) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 40133315338247) (lf 3375377) (lf 1099005865245966440) (lf 40133315338247)) (node (lf 127005875298439) (lf 1135006073083625524) (lf 9002920936257845018680) (lf 127005875298439)) (node (lf 98531217821735768159698950) (lf 12080185396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 828739303625916428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892968591) (lf 3473729) (lf 891787499184635912) (lf 13892968591)) (node (lf 102816619585683) (lf 9663873040) (lf 1098989367538155594) (lf 102816619585683)) (node (lf 16175079631) (lf 8264961095818015064110) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 1004400584578973734) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838659603) (lf 3342697) (lf 8707908114877520871436) (lf 5838659603)) (node (lf 35737953558581) (lf 16912449560) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978131) (lf 981886979388538938) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775456441) (lf 1062947375842844722) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 846763051944411276) (lf 107214866432024) (lf 8707709972986590625834) (lf 846763051944411276)) (node (lf 139101174472891) (lf 123155772080156) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 9298239996915272777818) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 945864779774967878) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 122608834805830) (lf 90117)) (node (lf 778273) (lf 113262784528408) (lf 8560172049193664806954) (lf 778273)) (node (lf 139100906021021) (lf 7084333436405832597532) (lf 139100906021021) (lf 139100906021021)) (node (lf 893029) (lf 105012756471820) (lf 893029) (lf 893029))) (node (node (lf 79791760533807327459983364) (lf 3178773) (lf 6789032397843495747592) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 1008913531129298998) (lf 1098979471933505592) (lf 8486322024707295297670)) (node (lf 1035945575865442498) (lf 131953475846196) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1004410478438940684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035172900632860393480) (lf 3195205) (lf 909801897694150664) (lf 10035172900632860393480)) (node (lf 8929061900174174208146) (lf 1134986279256260624) (lf 129749620588632) (lf 8929061900174174208146)) (node (lf 131956429406352) (lf 963865983540854830) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315699) (lf 882810541465698342) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 3309933) (lf 9002776801278559600660) (lf 12282159239)) (node (lf 66524279136281) (lf 864790088797028376) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 8265069188806141919290) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284712) (lf 1099000916571226162) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335431) (lf 8658067569) (lf 122609103241290) (lf 1335431)) (node (lf 1564827) (lf 927831143905607708) (lf 7231970451485188653106) (lf 1564827)) (node (lf 516143) (lf 9150422815860589019164) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 1004400582565707784) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033287691) (lf 3178789) (lf 6789149491433807593480) (lf 5033287691)) (node (lf 1941675) (lf 927848738507571264) (lf 8560199080687033729084) (lf 1941675)) (node (lf 12101460469257547055112) (lf 131953878499386) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2072813) (lf 1044912086343999500) (lf 2072813) (lf 2072813))) (node (node (lf 3422724115) (lf 3293515) (lf 666609716570521612) (lf 3422724115)) (node (lf 64325255864341) (lf 131951059927056) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 7084387492795500675124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 1098969576328912934) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210772) (lf 3424633) (lf 7453331363877431509012) (lf 84628054252200188107210772)) (node (lf 136352328261814) (lf 102259413696536) (lf 136352328261814) (lf 136352328261814)) (node (lf 794719) (lf 8265105220901695832128) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 1099000916973879352) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630683653) (lf 17248821441) (lf 1062964973599031378) (lf 4630683653)) (node (lf 4362346513) (lf 12885450816) (lf 97862709608498) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 8265069172313467502620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642313) (lf 1004418174752014344) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1206980094371930122) (lf 3359023) (lf 9002812823478508863496) (lf 1206980094371930122)) (node (lf 11745452175) (lf 123158389325896) (lf 891820484533469252) (lf 11745452175)) (node (lf 8634058124478159274122) (lf 16643981384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 860290892853379092) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 828739303156154380) (lf 7748434236364146507923)) (node (lf 846777897163571348) (lf 9298140877041540218896) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48934106488855) (lf 8265069185507607035956) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1044940128319766570) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 3506559) (lf 1062930883168403476) (lf 14698111123)) (node (lf 138001394393243) (lf 981897974504865816) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668512) (lf 1135026961187029064) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889492573) (lf 891820491177246788) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 134155384815704) (lf 10134560903)) (node (lf 160535408967684) (lf 16912769148) (lf 882806688208945208) (lf 160535408967684)) (node (lf 1613957) (lf 11677532206) (lf 1613957) (lf 1613957)) (node (lf 7449960491) (lf 666609717040283660) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973575) (lf 3277113) (lf 846751502910849032) (lf 1140973575)) (node (lf 63225878454323) (lf 1117012567442522202) (lf 945864779305205830) (lf 63225878454323)) (node (lf 12322920488879339945998) (lf 138553095848026) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 81370236551188) (lf 1974505) (lf 1974505))) (node (node (lf 99516339626117) (lf 3514795) (lf 891789698207891468) (lf 99516339626117)) (node (lf 101717107957911) (lf 12080021528) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 8043708257722201391158) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077753) (lf 1004413779524010034) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280084) (lf 981874338628845584) (lf 801734198066298922) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 1135039055815114776) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 9150593980134220103758) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131196) (lf 1044942872669577284) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 155655) (lf 2056431) (lf 1062958370959122502) (lf 155655)) (node (lf 188431) (lf 123156241842200) (lf 909820589123387434) (lf 188431)) (node (lf 12953559197) (lf 7084360458003596869660) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 12818571352) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143287027277828) (lf 3326229) (lf 630578720528236552) (lf 9740205143287027277828)) (node (lf 1342104577880973322) (lf 878307492936286266) (lf 9003056044246666379320) (lf 1342104577880973322)) (node (lf 8486466157489704943750) (lf 105565330604086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868452) (lf 909832137485139980) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1224996691971768328) (lf 3342661) (lf 74772965425160) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 8043483056850111528976) (lf 1062977062656868444) (lf 31339638579221)) (node (lf 12470512453668972421186) (lf 1116988373153153070) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 909832139229970470) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 3441009) (lf 801722103438393364) (lf 13745439023113)) (node (lf 66524816023577) (lf 981883680853491736) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126021967331803290) (lf 9298167921729048674362) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153058410315186360) (lf 1004410481391730744) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597579) (lf 8658034785) (lf 1062960569982378058) (lf 1597579)) (node (lf 1826967) (lf 1008895937198424092) (lf 8707709977384637136946) (lf 1826967)) (node (lf 1564847) (lf 8265006121918684200988) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 860290892048072712) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3309861) (lf 7305676339897124077576) (lf 11476770955)) (node (lf 1548429) (lf 1008911880586788928) (lf 8560235109484052758588) (lf 1548429)) (node (lf 58829979639883) (lf 113262583201856) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1098983321835044876) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 3490127) (lf 9002677717688710758412) (lf 3422773267)) (node (lf 7852171285) (lf 8855247882485865283600) (lf 7852171285) (lf 7852171285)) (node (lf 16443285653) (lf 9297996781644673400884) (lf 16443285653) (lf 16443285653)) (node (lf 139104664461493) (lf 882798991828877354) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269787) (lf 3187075) (lf 8707709960891962720276) (lf 1269787)) (node (lf 33539064422427) (lf 981890277923356696) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843423) (lf 9298239982621621616704) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 891817742196850748) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 1099000918718709842) (lf 13221568645)) (node (lf 12953329821) (lf 1597512) (lf 9003056040948131495986) (lf 12953329821)) (node (lf 680003) (lf 9298122869240100470812) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 105012488011784) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246859) (lf 3522863) (lf 7453313342881852227592) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 963883583041880142) (lf 909834882774548548) (lf 8781505959233624260750)) (node (lf 15906463941) (lf 123159127523406) (lf 15906463941) (lf 15906463941)) (node (lf 1657386792662171752) (lf 1004410478975811604) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 29139004465171) (lf 3490139) (lf 9002839847275296391180) (lf 29139004465171)) (node (lf 1499191) (lf 819740897712504856) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8855419039062914973748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1062972119015325738) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 1335363) (lf 7453250308979743342630) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 981902372551442456) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1117024657037197384) (lf 876647) (lf 876647)) (node (lf 68726792364093) (lf 909834883244310596) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 129749620613212) (lf 13355835527)) (node (lf 56628540203047) (lf 837768497676632116) (lf 7748524324844804292664) (lf 56628540203047)) (node (lf 47833655336967) (lf 123156980039726) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846266603) (lf 1004393985764278284) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301985295) (lf 3506491) (lf 7305793433487435923464) (lf 5301985295)) (node (lf 11289668611578937106450) (lf 1117015863829921888) (lf 1098987168514900038) (lf 11289668611578937106450)) (node (lf 13893165199) (lf 136355548954736) (lf 13893165199) (lf 13893165199)) (node (lf 7852679251) (lf 1044957719029415956) (lf 7852679251) (lf 7852679251))) (node (node (lf 810733704834072708) (lf 3228003) (lf 76971988680716) (lf 810733704834072708)) (node (lf 100617327796375) (lf 589848) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 9298239977124063477814) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 105015306584114) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 85766403489816) (lf 828755795830571050) (lf 88521223348365)) (node (lf 68723570810909) (lf 100066027552796) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 9298140915524447191126) (lf 1925315) (lf 1925315)) (node (lf 1153060609204256956) (lf 1062972120760156228) (lf 1153060609204256956) (lf 1153060609204256956))))) (node (node (node (node (lf 9518817189505810874372) (lf 2023647) (lf 1099000917913403462) (lf 9518817189505810874372)) (node (lf 86441664369572614215221262) (lf 136352529055768) (lf 9002920928561263624234) (lf 86441664369572614215221262)) (node (lf 16980091061) (lf 9297969746852769595420) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 1004379691844468744) (lf 15906676933) (lf 15906676933))) (node (node (lf 9195012228) (lf 3391773) (lf 6567707497755597504520) (lf 9195012228)) (node (lf 12550791339) (lf 1008913531397734458) (lf 882808886963765308) (lf 12550791339)) (node (lf 57730333745223) (lf 131953610063926) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941739) (lf 1004418175020449804) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 3260743) (lf 1044909887320719368) (lf 9731940489)) (node (lf 3557187605) (lf 98965710602256) (lf 3557187605) (lf 3557187605)) (node (lf 14698602707) (lf 8265123225404600696878) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681396) (lf 91265841168422) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 31338296188949) (lf 3539313) (lf 7453313349478921994260) (lf 31338296188949)) (node (lf 106115288719541) (lf 1135006070465789976) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718605853) (lf 1008911876090298432) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1004418177973239864) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 8657838145) (lf 1099000918181838922) (lf 872488965)) (node (lf 1318945) (lf 1134996726765027356) (lf 882803389674061874) (lf 1318945)) (node (lf 11806492703664705601592) (lf 927827290380369948) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 1004410478170505224) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3227943) (lf 8560054936911655288840) (lf 13624500363)) (node (lf 129754989936780) (lf 1116999922857476160) (lf 1062952873400926268) (lf 129754989936780)) (node (lf 12175328513094792527882) (lf 131954281152576) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 747678908379611156) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403094675) (lf 3277139) (lf 6789203536828359393292) (lf 10403094675)) (node (lf 134702591025331) (lf 963849490866438160) (lf 134702591025331) (lf 134702591025331)) (node (lf 134154513055892) (lf 9150449850652492824628) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023543) (lf 909832139498405930) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 3416479) (lf 8560172037099036901396) (lf 3959644179)) (node (lf 67623924949019) (lf 113254932742168) (lf 67623924949019) (lf 67623924949019)) (node (lf 1843297) (lf 1008919572671742024) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 105015977639996) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1105927) (lf 3260675) (lf 127556167467096) (lf 1105927)) (node (lf 15101075617) (lf 14362001475) (lf 7453331383668640809016) (lf 15101075617)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 1044957718224109576) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10537279629) (lf 3309875) (lf 8560117987306438590472) (lf 10537279629)) (node (lf 1581201) (lf 1135020366734786638) (lf 107758314258500) (lf 1581201)) (node (lf 1613965) (lf 119861129461846) (lf 1613965) (lf 1613965)) (node (lf 16175194345) (lf 909832138022010900) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182728842672787832836) (lf 3293533) (lf 846753701934104588) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 927827290380009496) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 7084387493895012302902) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 860290894866645042) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 10939924496) (lf 7231952430489609371686) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 1135024762163740696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942147) (lf 8855401038958056620110) (lf 942147) (lf 942147)) (node (lf 114852675792889672121417788) (lf 1004418178778546244) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7305658333200028598407) (lf 3260685) (lf 1062977068226936936) (lf 7305658333200028598407)) (node (lf 10847144912193109417990) (lf 1008905283517022260) (lf 909828285704781880) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 100067638165556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 801717705861644300) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3375425) (lf 8707745983091911983112) (lf 13892706443)) (node (lf 102816619602099) (lf 1117024659922944112) (lf 9003056051943247773766) (lf 102816619602099)) (node (lf 1843407) (lf 7084360467899201519662) (lf 1843407) (lf 1843407)) (node (lf 7718199347) (lf 860280998456541222) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691192343) (lf 3211625) (lf 1044912086343974924) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 15033171992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987498008) (lf 8855301948771138011194) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 113643749955257345633878072) (lf 1044932977064927282) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 720662262378037388) (lf 107214463729688) (lf 7231970447087142141994) (lf 720662262378037388)) (node (lf 106115557187765) (lf 113260167282716) (lf 106115557187765) (lf 106115557187765)) (node (lf 8929278100447367282850) (lf 9298276023513268551766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 909835989198389318) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1335429) (lf 1827007) (lf 111057050468426) (lf 1335429)) (node (lf 1564833) (lf 810737553593761820) (lf 828760193877082162) (lf 1564833)) (node (lf 1564735) (lf 7084387479601361141788) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 860280996443275272) (lf 7449944167) (lf 7449944167))) (node (node (lf 1812045835) (lf 3440927) (lf 666607517815701512) (lf 1812045835)) (node (lf 15772115115) (lf 1135009371618508858) (lf 891816086218522684) (lf 15772115115)) (node (lf 48933166948361) (lf 12482838586) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974509) (lf 105012756447244) (lf 1974509) (lf 1974509))) (node (node (lf 1319057) (lf 3162443) (lf 9003074032256896827400) (lf 1319057)) (node (lf 33538930286613) (lf 9664266256) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 819754093060210740) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 1044957720237375526) (lf 16712114419) (lf 16712114419))) (node (node (lf 48930482233353) (lf 3309941) (lf 8707691946493453205524) (lf 48930482233353)) (node (lf 105565532897460) (lf 1008906378532012056) (lf 105565532897460) (lf 105565532897460)) (node (lf 12839492374438441861148) (lf 7896134310629814681664) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8255135803) (lf 122607895248952) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1409392645) (lf 17249050817) (lf 122609640112210) (lf 1409392645)) (node (lf 6509830173) (lf 12080930868) (lf 9002902918560800620594) (lf 6509830173)) (node (lf 12953559225) (lf 1116978477548503068) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266164902) (lf 909832137216704520) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3162411) (lf 7305712368694143107080) (lf 15944059559941)) (node (lf 61026049810447) (lf 117658683621448) (lf 1098981670956793916) (lf 61026049810447)) (node (lf 13893197963) (lf 14362001480) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 801722103908155412) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3490135) (lf 9002812825677532119052) (lf 14161207443)) (node (lf 103916265447573) (lf 8043708236831480463376) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 981883680853655604) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 105014769680426) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 3383707) (lf 9002920916466635718676) (lf 10537361547)) (node (lf 103916399648939) (lf 131948912115736) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600517664) (lf 1117010363385823304) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727732019261) (lf 1044957721713770556) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2617434119) (lf 3326211) (lf 129749620613208) (lf 2617434119)) (node (lf 1466531) (lf 16107462768) (lf 8560136028093227171896) (lf 1466531)) (node (lf 11953940559313576148996) (lf 98967723868206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 1098983321566609416) (lf 1925227) (lf 1925227))) (node (node (lf 1155205) (lf 3408183) (lf 7305757404690416893960) (lf 1155205)) (node (lf 1466419) (lf 1135024766928781398) (lf 8707908145663846449220) (lf 1466419)) (node (lf 1695823) (lf 138552827412566) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 1004418175557320724) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182836931263069331460) (lf 3408225) (lf 882782498684698636) (lf 10182836931263069331460)) (node (lf 93696104730989123407855654) (lf 1080949679992307736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 9298023804341949300790) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440393785) (lf 1004410480989077554) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129237020685) (lf 864780748316999696) (lf 8707709970787567370278) (lf 51129237020685)) (node (lf 35738222026781) (lf 1080987063388209176) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 8855419053356566134862) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 107764958068804) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13745036271621) (lf 3440913) (lf 1099005867393450088) (lf 13745036271621)) (node (lf 819750800901554310) (lf 864791194952532022) (lf 945857082723811384) (lf 819750800901554310)) (node (lf 127008023109831) (lf 113261777895476) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1004403881369075724) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3506497) (lf 8560181037701221892104) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 864770297587499024) (lf 8707908148962381332554) (lf 133603213631667)) (node (lf 15101190289) (lf 9297978763947629002798) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 860288695038050342) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659591) (lf 3178861) (lf 6936723450620822208532) (lf 5838659591)) (node (lf 31339772813337) (lf 1008901980485435416) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626206978123) (lf 1008908577555415098) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 1062972119552196658) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 846764701413179532) (lf 105564055535640) (lf 7305793452179133595690) (lf 846764701413179532)) (node (lf 12685107381) (lf 131951865233436) (lf 12685107381) (lf 12685107381)) (node (lf 7047258181) (lf 9150666047623862812768) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 1004418178912763974) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 155653) (lf 2105567) (lf 1044943978019749958) (lf 155653)) (node (lf 221207) (lf 117658683621400) (lf 7453376411968333201450) (lf 221207)) (node (lf 12953559221) (lf 7600842270470639566876) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 122606687084582) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205138888510980100) (lf 3227925) (lf 6936606350433440595976) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1080963977066709046) (lf 1062950674377703480) (lf 1400875)) (node (lf 963883583311200390) (lf 136351522422836) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639371844329750628) (lf 891817738975625228) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1224988445433233416) (lf 3227973) (lf 8707773004689676255240) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 85771570872336) (lf 1062977062656868440) (lf 8929061901273685835922)) (node (lf 1728595) (lf 981880382318772270) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 882796792805621798) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 3342701) (lf 6789203541226405904404) (lf 14429642887)) (node (lf 35737953542169) (lf 98960878764056) (lf 35737953542169) (lf 35737953542169)) (node (lf 1126021967331868874) (lf 8265105217603160948794) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445854497302812360888) (lf 860290895269298232) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597575) (lf 8658067553) (lf 1044946177043005514) (lf 1597575)) (node (lf 1826971) (lf 963877533110681628) (lf 846774592386596914) (lf 1826971)) (node (lf 1581247) (lf 9297996768450533867548) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 860288693024784392) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885902347) (lf 3195173) (lf 8560036922513145774088) (lf 2885902347)) (node (lf 12684976269) (lf 963877535526600768) (lf 8707773033276978577468) (lf 12684976269)) (node (lf 12101532526851584983048) (lf 136351925076026) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1957999) (lf 1044957718492545036) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3342667) (lf 666609716838957068) (lf 5570207763)) (node (lf 4094074901) (lf 136349106503696) (lf 4094074901) (lf 4094074901)) (node (lf 16443400389) (lf 837768491569725492) (lf 16443400389) (lf 16443400389)) (node (lf 16712114405) (lf 1099000915765919782) (lf 16712114405) (lf 16712114405))) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 846758099712180244) (lf 84628054252196339615170568)) (node (lf 136352328261812) (lf 1135009369000722456) (lf 136352328261812) (lf 136352328261812)) (node (lf 778331) (lf 8855446067257749012544) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 882810542942093372) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 565253) (lf 9482761497348356702400) (lf 1062964968028889170) (lf 565253)) (node (lf 6509830161) (lf 13087801408) (lf 1044932977064869938) (lf 6509830161)) (node (lf 565315) (lf 9298086840443081441308) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 105012487979016) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1206980094170578948) (lf 3440943) (lf 6936804508817045258248) (lf 1206980094170578948)) (node (lf 16040452267) (lf 131952334995528) (lf 8560181070686570725444) (lf 16040452267)) (node (lf 1663173) (lf 16912449608) (lf 1663173) (lf 1663173)) (node (lf 62129856946281) (lf 1004406080929234964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 3342681) (lf 828739303424589836) (lf 1220629)) (node (lf 1098981675520925874) (lf 9298167898639304491024) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003847) (lf 8265105214304626065460) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 1044957720505810986) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 3539327) (lf 1098959680724238356) (lf 12550627467)) (node (lf 102816351084699) (lf 1008919572671741976) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 1080987063388209224) (lf 843877) (lf 843877)) (node (lf 68727329366109) (lf 891820484734795844) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 127556167467100) (lf 11208302727)) (node (lf 160535408967684) (lf 16912449603) (lf 8560172056890246201400) (lf 160535408967684)) (node (lf 1630279) (lf 113261375242286) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 1004384090159480844) (lf 8255266859) (lf 8255266859))) (node (node (lf 3154255887) (lf 3359035) (lf 8560136001704948105224) (lf 3154255887)) (node (lf 32439284424723) (lf 1135026963804553306) (lf 108857825886278) (lf 32439284424723)) (node (lf 12322920488879339913230) (lf 131956428636256) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 122605479362580) (lf 2105585) (lf 2105585))) (node (node (lf 10537312389) (lf 3539297) (lf 8560181039900245147660) (lf 10537312389)) (node (lf 135802102669491) (lf 12214255640) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882073) (lf 8265069186607118663734) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 1004418177570586674) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280076) (lf 1008895936393117712) (lf 9002812842170206535722) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 1135043453861691416) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 9298167932724164952142) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975676) (lf 1044957722250641476) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 548871) (lf 2056415) (lf 1062972120894373958) (lf 548871)) (node (lf 516119) (lf 123158389325848) (lf 909820589391822890) (lf 516119)) (node (lf 16980123837) (lf 810733699665920028) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 127558314950719) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174032212100) (lf 3375385) (lf 630578720796672008) (lf 79174032212100)) (node (lf 1342130966965370923) (lf 927843788759089210) (lf 9003074058645175894072) (lf 1342130966965370923)) (node (lf 48933166964805) (lf 12214403126) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 909804096918732812) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956877) (lf 3162439) (lf 1044909887320686600) (lf 9731956877)) (node (lf 4094074931) (lf 8264843985735028801552) (lf 1099005860212703324) (lf 4094074931)) (node (lf 12470404365078690807826) (lf 1135002771931070510) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329415221) (lf 909818390569893926) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48929945346069) (lf 3457393) (lf 9002812830075578630164) (lf 48929945346069)) (node (lf 11511056563710617616408) (lf 1008905279020367896) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956382669815962) (lf 9298239979323086733370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410180968632) (lf 891813887665029176) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1597587) (lf 8658034753) (lf 1062972121162809418) (lf 1597587)) (node (lf 1564815) (lf 1008913529384468508) (lf 9002857882564526833714) (lf 1564815)) (node (lf 1581121) (lf 8855301932278463594524) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 846751503112175624) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3326245) (lf 7453250292487068925960) (lf 13624254603)) (node (lf 1941693) (lf 1008913531800387648) (lf 9002956967253887303740) (lf 1941693)) (node (lf 50033081278475) (lf 117660629778496) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 1098955282677751820) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570256915) (lf 3539279) (lf 747674509863337996) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 819734301850910736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16376283332) (lf 864790089333997620) (lf 16376283332) (lf 16376283332)) (node (lf 16980549813) (lf 1004410480452206634) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946378259) (lf 3219847) (lf 9002857866071852417044) (lf 1946378259)) (node (lf 67624059232299) (lf 1008911876090232856) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 9298276011418640646208) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 1004411581171810364) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 12818546776) (lf 10000375941)) (node (lf 15100813469) (lf 13825761358) (lf 9003074055346641010738) (lf 15100813469)) (node (lf 1614019) (lf 8855419025868775440412) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 122604674056200) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155211) (lf 3162419) (lf 7748461248061741924360) (lf 1155211)) (node (lf 1581231) (lf 1008919579315667022) (lf 909834883042984004) (lf 1581231)) (node (lf 13624713357) (lf 131955220676686) (lf 13624713357) (lf 13624713357)) (node (lf 1657395039200723052) (lf 891817739512496148) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944596496389) (lf 3178845) (lf 7231970430594467725324) (lf 15944596496389)) (node (lf 31339772796967) (lf 837755296490422296) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 8855446060660679245876) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 1099000916034355242) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 105564055560256) (lf 6936777503711955402790) (lf 1286173)) (node (lf 7010609527555859234970) (lf 1008923970718318616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1135043453861691464) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419804) (lf 1004413780731969604) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208417415) (lf 3178765) (lf 129757338239068) (lf 11208417415)) (node (lf 56628003266567) (lf 864790095440904244) (lf 891813887195267128) (lf 56628003266567)) (node (lf 47834057990151) (lf 131953073193006) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 860280996711710732) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 3522875) (lf 882780299661443080) (lf 9731956875)) (node (lf 11289920815357227335731) (lf 1117015865977405536) (lf 1044943972181180486) (lf 11289920815357227335731)) (node (lf 16040714383) (lf 138554572243056) (lf 16040714383) (lf 16040714383)) (node (lf 7852679219) (lf 1062930883168428052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 3309923) (lf 1044912086343942156) (lf 1237015)) (node (lf 7010591510958326464662) (lf 13825064984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 864793387868880954) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 97862910967858) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638229) (lf 1335320) (lf 828755796099006506) (lf 103914654638229)) (node (lf 11658630518499585720348) (lf 102265050841116) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925283) (lf 8855446079352376918102) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 1098986074036666436) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 2023615) (lf 945866978798223434) (lf 1106053)) (node (lf 1319067) (lf 138546787147800) (lf 1044928579018358826) (lf 1319067)) (node (lf 139100905971869) (lf 6863008536317934354460) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547845) (lf 666607518017028104) (lf 16443547845) (lf 16443547845))) (node (node (lf 9664798854) (lf 3490077) (lf 6936642379230459625480) (lf 9664798854)) (node (lf 11745452171) (lf 1080966176089964602) (lf 882808887232200764) (lf 11745452171)) (node (lf 48933166964745) (lf 136351656640566) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 105012756414476) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 3293511) (lf 1062924286098636808) (lf 10805715085)) (node (lf 7852171315) (lf 100065222246416) (lf 7852171315) (lf 7852171315)) (node (lf 16309215443) (lf 9150593962542034059310) (lf 16309215443) (lf 16309215443)) (node (lf 13724918087124272316468) (lf 122606687289382) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759285257) (lf 3178869) (lf 828743701202665492) (lf 31337759285257)) (node (lf 136901614297269) (lf 864791188308672536) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057693) (lf 1080969471201968192) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 101160975851576) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 17249050873) (lf 115461539430482) (lf 1409359877)) (node (lf 2214830105) (lf 1135014318951071772) (lf 9002893911361545863218) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 963856087936204828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 891817738707189768) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3260711) (lf 6789203534629336137736) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1135012670153392192) (lf 1098981670956761148) (lf 1433647)) (node (lf 12175328519691862294538) (lf 136352327729216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1004393986301149204) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 3293523) (lf 6936777489418304241676) (lf 12013707411)) (node (lf 103915996995733) (lf 981863889644355600) (lf 103915996995733) (lf 103915996995733)) (node (lf 134154513055892) (lf 9298023803242437673012) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147507) (lf 909820589593149482) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107127827) (lf 3506557) (lf 9002893894868871446548) (lf 6107127827)) (node (lf 67623924883483) (lf 117653516124184) (lf 67623924883483) (lf 67623924883483)) (node (lf 70925010313305) (lf 1117005965339246664) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727732084829) (lf 122608163684412) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 127550328922200) (lf 1543577607)) (node (lf 1008911880453062800) (lf 14631067738) (lf 7748479288848530505784) (lf 1008911880453062800)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 1062954524547579912) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187981) (lf 3375413) (lf 8707691939896383438856) (lf 1187981)) (node (lf 1974465) (lf 1008923977362178134) (lf 1044942872669519940) (lf 1974465)) (node (lf 1941645) (lf 123159664394326) (lf 1941645) (lf 1941645)) (node (lf 16175194345) (lf 909808494965243924) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836931263069331474) (lf 3342685) (lf 8560136003903971360780) (lf 10182836931263069331474)) (node (lf 65424633258023) (lf 963856087935844376) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 9297996782744185028662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 1004406082942500914) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129505521685) (lf 9664225296) (lf 828753596807315494) (lf 51129505521685)) (node (lf 9224227823600260169882) (lf 1008926169741606936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13060808272824844976194) (lf 9150548944137946316878) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 114852675792886373586534460) (lf 107764958036036) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1122313) (lf 3293453) (lf 1062977062656868447) (lf 1122313)) (node (lf 100617059360903) (lf 1008913530995081268) (lf 909828285973217336) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 102266661453876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 1004400582834143244) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3408193) (lf 9002893888271801679880) (lf 11745222791)) (node (lf 102816485367955) (lf 1135039058432458864) (lf 111056849141834) (lf 102816485367955)) (node (lf 1974479) (lf 810743595270570030) (lf 1974479) (lf 1974479)) (node (lf 16577896691) (lf 1004396186532397094) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838675991) (lf 3228009) (lf 1062926485121892364) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 16107044888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 9150449853951027707962) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 1044957721042681906) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 846764701413228692) (lf 100066497314840) (lf 7453331375972059414570) (lf 846764701413228692)) (node (lf 12953559227) (lf 117658213859356) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 8855446081551400173658) (lf 1876069) (lf 1876069)) (node (lf 1007735) (lf 909835982755938374) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1597573) (lf 9445859000902036996286) (lf 122609103208522) (lf 1597573)) (node (lf 1826977) (lf 837759151358033948) (lf 8560118010396182773810) (lf 1826977)) (node (lf 532543) (lf 837755297430192156) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 765686709819359240) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885787659) (lf 3473695) (lf 8559955857719852957704) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 105564055601216) (lf 8560181066288524214332) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 113262180548666) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484325) (lf 76972190040076) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 3195211) (lf 6789068428839538032652) (lf 1204243)) (node (lf 64325524332597) (lf 117657408552976) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361377491) (lf 7896026217641687826484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 1062954526560845862) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846089) (lf 3342709) (lf 9002839851673342902292) (lf 48932092846089)) (node (lf 1116998273120780468) (lf 1116992771199516696) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1567320846287716380) (lf 8043708263219759530048) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599027) (lf 1044940129259290680) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 106501) (lf 17249018097) (lf 1044950575089516626) (lf 106501)) (node (lf 2214797329) (lf 12215148598) (lf 909824987169898546) (lf 2214797329)) (node (lf 12953559201) (lf 1134992876326420508) (lf 12953559201) (lf 12953559201)) (node (lf 1908841) (lf 909801897895477256) (lf 1908841) (lf 1908841))) (node (node (lf 9887580933094851559428) (lf 3244331) (lf 801715506368626696) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 117660831105096) (lf 8707908141265799938108) (lf 11142328850567594852366)) (node (lf 15772377291) (lf 14630469704) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 1004400583371014164) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3539287) (lf 6936804511016068513804) (lf 12013756563)) (node (lf 134702859493557) (lf 8265069165716397735952) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254355) (lf 1008905279020531764) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986896983) (lf 122606955724842) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550643867) (lf 3408255) (lf 1062930883168370708) (lf 12550643867)) (node (lf 103916399648923) (lf 136347495497752) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095537184) (lf 1135024762163740744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889558125) (lf 1062952873400983612) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 129757338239064) (lf 4765048839)) (node (lf 19596214276) (lf 16107044931) (lf 9002857885863061717048) (lf 19596214276)) (node (lf 11953940559313576148996) (lf 100067235512366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 1098953083654496264) (lf 8255283307) (lf 8255283307))) (node (node (lf 1286285) (lf 3424567) (lf 7453331357280361742344) (lf 1286285)) (node (lf 32439284441139) (lf 1008926174237950042) (lf 9003056050843736145988) (lf 32439284441139)) (node (lf 61028197556295) (lf 123159932829786) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974509) (lf 105013293285396) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626131) (lf 3440993) (lf 882782498953134092) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1116978477548142616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 963870381587365942) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 891817741525762098) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 51131384569877) (lf 878307490117713936) (lf 909818390100131878) (lf 51131384569877)) (node (lf 68723839311931) (lf 1117015860944044056) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 9150566958536455831630) (lf 1876163) (lf 1876163)) (node (lf 141304224719037) (lf 107758515617860) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 40133852209157) (lf 3457297) (lf 1099008059235991647) (lf 40133852209157)) (node (lf 1035927981531652258) (lf 878307492667850806) (lf 101161244491832) (lf 1035927981531652258)) (node (lf 118211393151111) (lf 117659824472116) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 846753702135431180) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 3522881) (lf 8707754990291166740488) (lf 1187857)) (node (lf 6863008549520194945170) (lf 79169669234704) (lf 1044950569250914386) (lf 6863008549520194945170)) (node (lf 1974497) (lf 7084387489496965791790) (lf 1974497) (lf 1974497)) (node (lf 16577880275) (lf 1004403883113906214) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 3195245) (lf 6567806583544469602324) (lf 5838921751)) (node (lf 66524279136309) (lf 1116988373152940056) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398212635) (lf 1116994970222919738) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283577) (lf 1098976173398417458) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270363) (lf 107215269134360) (lf 7453367404769078444074) (lf 270363)) (node (lf 139100906021045) (lf 136349911810076) (lf 139100906021045) (lf 139100906021045)) (node (lf 860261) (lf 9298240000213807661152) (lf 860261) (lf 860261)) (node (lf 115457138689183988937637950) (lf 108858027212870) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 548869) (lf 2105535) (lf 1044957722384859206) (lf 548869)) (node (lf 221199) (lf 117660831105048) (lf 8560181056392919564330) (lf 221199)) (node (lf 106115557138589) (lf 6715425576528734748700) (lf 106115557138589) (lf 106115557138589)) (node (lf 958565) (lf 107764958093380) (lf 958565) (lf 958565))) (node (node (lf 9740205143286557491204) (lf 3277077) (lf 7231754255613330292744) (lf 9740205143286557491204)) (node (lf 32438747488267) (lf 1116999922186387510) (lf 1098979471933538360) (lf 32438747488267)) (node (lf 1035941177349128326) (lf 138550545711156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868458) (lf 891789698409218060) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1224996691971784716) (lf 3260741) (lf 945830694444744712) (lf 1224996691971784716)) (node (lf 1482805) (lf 6641530507245635469328) (lf 1099005860212703320) (lf 1482805)) (node (lf 50033618214931) (lf 1008901980485648430) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 1004410480183771174) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 3285391) (lf 6936777493816350752788) (lf 14429905047)) (node (lf 66524816023605) (lf 927840484519739416) (lf 66524816023605) (lf 66524816023605)) (node (lf 999919527894007962) (lf 8265123232001670463546) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153058410315284664) (lf 882810542673657912) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1204363) (lf 8658067521) (lf 1044957722653294666) (lf 1204363)) (node (lf 1237135) (lf 981874339434151964) (lf 846774592655032370) (lf 1237135)) (node (lf 1564859) (lf 864776895194464284) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 828737104602660872) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033385995) (lf 3227941) (lf 6789167505832317108232) (lf 5033385995)) (node (lf 15906349227) (lf 981890282822516800) (lf 9002920938456868274236) (lf 15906349227)) (node (lf 12101532535098123517960) (lf 138550948364346) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584211051) (lf 1062954524816015372) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422740499) (lf 3359055) (lf 8559955859918876213260) (lf 3422740499)) (node (lf 7852236853) (lf 138548129792016) (lf 7852236853) (lf 7852236853)) (node (lf 14161584277) (lf 8264979113515059462196) (lf 14161584277) (lf 14161584277)) (node (lf 16712114357) (lf 1004400584847409194) (lf 16712114357) (lf 16712114357))) (node (node (lf 84628054252200188107210760) (lf 3506553) (lf 846758099980615700) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 105557948629016) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 9150593972437638709312) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 882808887433527356) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 1062972121699680338) (lf 9463472261)) (node (lf 6510092321) (lf 1335368) (lf 1098976173398622258) (lf 6510092321)) (node (lf 581699) (lf 8043744272225569259548) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 74773166751752) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1206980094371930116) (lf 3457327) (lf 7231952413996934955016) (lf 1206980094371930116)) (node (lf 11745419407) (lf 136350381572168) (lf 8707755023276515573828) (lf 11745419407)) (node (lf 1941707) (lf 117661569302606) (lf 1941707) (lf 1941707)) (node (lf 70926084186217) (lf 882810540257738772) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944596496403) (lf 3359067) (lf 8560117989505461846028) (lf 15944596496403)) (node (lf 1098981675319574676) (lf 10469212184) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 47834326425623) (lf 8855401024664405458996) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 1062954526829281322) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 89619861889040) (lf 8707908119275567382548) (lf 14698111115)) (node (lf 138001260109995) (lf 1117005965339246616) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 1117015860944044104) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 1004411581708681284) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3260681) (lf 127558314950748) (lf 13355786375)) (node (lf 1368103) (lf 878307492130979886) (lf 8707746009480191049784) (lf 1368103)) (node (lf 47834058006599) (lf 117659421818926) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 860278797688422412) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3391803) (lf 8707709954294892953608) (lf 5301739535)) (node (lf 63225878470707) (lf 1135026965952036954) (lf 1044943972181147718) (lf 63225878470707)) (node (lf 13893198023) (lf 136354475212896) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 1044940126843371540) (lf 1990771) (lf 1990771))) (node (node (lf 12147990677) (lf 3162467) (lf 8707754992490189996044) (lf 12147990677)) (node (lf 101717107859607) (lf 12482723864) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 8265123229802647207990) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 105015306551346) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86322065875085) (lf 1080953530431176720) (lf 7231952432688632627242) (lf 86322065875085)) (node (lf 68723839311925) (lf 95667980976156) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 8265123247394833252438) (lf 1892515) (lf 1892515)) (node (lf 1153060609606910140) (lf 1062957277017636932) (lf 1153060609606910140) (lf 1153060609606910140))))) (node (node (node (node (lf 155659) (lf 2056383) (lf 1098987173548294214) (lf 155659)) (node (lf 778263) (lf 131952334995480) (lf 8560199070791429079082) (lf 778263)) (node (lf 139101174472861) (lf 8264952078723155656732) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 860264503768612872) (lf 15638241477) (lf 15638241477))) (node (node (lf 79174032212100) (lf 3424537) (lf 8559919828922833928200) (lf 79174032212100)) (node (lf 1342130966160039946) (lf 981886984287633466) (lf 7305793462074738245692) (lf 1342130966160039946)) (node (lf 57729259987013) (lf 113261912113206) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 945860934504169484) (lf 16980484331) (lf 16980484331))) (node (node (lf 1187983) (lf 3211591) (lf 1062924286098604040) (lf 1187983)) (node (lf 33538661834773) (lf 9297861653864642740240) (lf 9003074085033454960744) (lf 33538661834773)) (node (lf 12470512451469747699730) (lf 8265069182209072152622) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867061) (lf 1004413778718703654) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48929945346057) (lf 3482023) (lf 6936804515414115024916) (lf 48929945346057)) (node (lf 11511308769138242404404) (lf 1080962874132037656) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725987057755) (lf 9298276008120105762874) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 1004411580903374904) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 1098989372571549770) (lf 7158066364012550996100)) (node (lf 1826959) (lf 1080953531236483100) (lf 7305793456577180106802) (lf 1826959)) (node (lf 70922862567481) (lf 9150449837458353291292) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257831) (lf 882810539452432392) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3162407) (lf 765686709349597192) (lf 11476787339)) (node (lf 1941645) (lf 1080969474624847936) (lf 103360267747388) (lf 1941645)) (node (lf 12175328519692063694914) (lf 119859653066816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 1099000914021089292) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570453523) (lf 3162451) (lf 6789167508031340363788) (lf 5570453523)) (node (lf 103916265447603) (lf 9297978747454954586128) (lf 103916265447603) (lf 103916265447603)) (node (lf 14094467220) (lf 8265006135112823734324) (lf 14094467220) (lf 14094467220)) (node (lf 16443547829) (lf 1004411579963850794) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959660571) (lf 3375485) (lf 7305793440084505690132) (lf 3959660571)) (node (lf 32439015923739) (lf 1116998268757737496) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 963883575726948424) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 909830485197799484) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221666949) (lf 3227907) (lf 6376095832) (lf 13221666949)) (node (lf 12953329809) (lf 13825065027) (lf 7231970454783723536440) (lf 12953329809)) (node (lf 1630403) (lf 9150566931048665137180) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 1044940126038065160) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731940485) (lf 3227955) (lf 828737104132898824) (lf 9731940485)) (node (lf 1433745) (lf 1080977171206242382) (lf 945863679793578052) (lf 1433745)) (node (lf 15906463885) (lf 136353267253326) (lf 15906463885) (lf 15906463885)) (node (lf 1657395039200723048) (lf 891794096455729172) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 29139004497941) (lf 3244381) (lf 7453331359479384997900) (lf 29139004497941)) (node (lf 31339772698647) (lf 864776894657298456) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 9298167918430513791028) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 860288695843356722) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237069845) (lf 131952334995523) (lf 9002812839971183280166) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 1080981565829988376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843843) (lf 8043744299713359953998) (lf 843843) (lf 843843)) (node (lf 114852675792889672658419772) (lf 945863686705791044) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355901063) (lf 3195149) (lf 134148203995228) (lf 13355901063)) (node (lf 1324114368627269638) (lf 878307492533633076) (lf 8560181064089500958776) (lf 1324114368627269638)) (node (lf 56630687883271) (lf 136351119769646) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 765688908842614796) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3277117) (lf 882780299929878536) (lf 9731956871)) (node (lf 11289920813158069854226) (lf 1135030262339436640) (lf 1062958370959097926) (lf 11289920813158069854226)) (node (lf 131405532717255) (lf 138555109113976) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 1062972117538930708) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910035) (lf 3342691) (lf 1062926485121859596) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 14362001432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498056) (lf 7600923351756606799930) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643491687329514818043960) (lf 122607492628530) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386137229) (lf 548888) (lf 8560118005998136262698) (lf 103914386137229)) (node (lf 11658900736126696767540) (lf 105563585773596) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990851) (lf 9150593984532266614870) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 1098986069003329604) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1138821) (lf 1958111) (lf 1004418179181199434) (lf 1138821)) (node (lf 1319063) (lf 10940022812) (lf 6936804531906789441586) (lf 1319063)) (node (lf 16980091037) (lf 7084369465202851627036) (lf 16980091037) (lf 16980091037)) (node (lf 1099008067021611204) (lf 1004384089891045384) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9664798852) (lf 3522845) (lf 7231790284410349322248) (lf 9664798852)) (node (lf 15772016811) (lf 1116994973108994106) (lf 8560172059089269456956) (lf 15772016811)) (node (lf 57729259986953) (lf 138550679928886) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517101) (lf 76972190007308) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187981) (lf 3342663) (lf 8707908112678497615880) (lf 1187981)) (node (lf 64324987412501) (lf 102264245534736) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 6863008549512073887796) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 105014501277734) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48929945329673) (lf 3228021) (lf 828743701471100948) (lf 48929945329673)) (node (lf 136902151184567) (lf 100060390408216) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567320846489067610) (lf 1116998268757803072) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255332443) (lf 105015709204536) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 73733) (lf 17249050865) (lf 122609640079442) (lf 73733)) (node (lf 2214830097) (lf 11678277678) (lf 891810588660383794) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 981870486714122268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 891787499385962504) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3309863) (lf 6936777487219280986120) (lf 1155085)) (node (lf 25841409253391) (lf 1135014321366990912) (lf 1044938474623041596) (lf 25841409253391)) (node (lf 99740291233317385788735498) (lf 138551351017536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1004396185324437524) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3359063) (lf 801717705391882252) (lf 14161191059)) (node (lf 134702859460787) (lf 1116971880478736400) (lf 134702859460787) (lf 134702859460787)) (node (lf 16376168596) (lf 927840484519903284) (lf 16376168596) (lf 16376168596)) (node (lf 8121147495) (lf 1004413778987139114) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 3539325) (lf 8560181044298291658772) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 119852807815192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800609) (lf 981902372551442504) (lf 53332555800609) (lf 53332555800609)) (node (lf 68727732084797) (lf 103360469106748) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 127558314950744) (lf 2617319431)) (node (lf 1368227) (lf 15033720928) (lf 846777890921480248) (lf 1368227)) (node (lf 1459221259681833026) (lf 9298239962830412316700) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136355549880550) (lf 1062924286098661384) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10537246853) (lf 3391797) (lf 9002839845076273135624) (lf 10537246853)) (node (lf 1974417) (lf 1080981569252753494) (lf 1098986069003272260) (lf 1974417)) (node (lf 15906414733) (lf 131955757547606) (lf 15906414733) (lf 15906414733)) (node (lf 1974511) (lf 1004413777510744084) (lf 1974511) (lf 1974511))) (node (node (lf 10182836929063844724740) (lf 3318163) (lf 8707709956493916209164) (lf 10182836929063844724740)) (node (lf 65424633258007) (lf 981870486713761816) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 864791188845625398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 882810542271004722) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 810737552788455440) (lf 7231970444888118886438) (lf 33537319477261)) (node (lf 1548349) (lf 1117012562409111576) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 9298122896727891165262) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 107758515585092) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13745036271623) (lf 3326221) (lf 1062977070374420584) (lf 13745036271623)) (node (lf 127005875364007) (lf 1080962877555081268) (lf 8560199078488010473528) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 105565196386356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 860288693293219852) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3440961) (lf 891787498916200456) (lf 13892706439)) (node (lf 133603213615283) (lf 702640708586242064) (lf 1044946171204403274) (lf 133603213615283)) (node (lf 1695889) (lf 8855247898978539700270) (lf 1695889) (lf 1695889)) (node (lf 16846332147) (lf 860285396503117862) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691175955) (lf 3309929) (lf 1098955282677727244) (lf 3691175955)) (node (lf 1515577) (lf 16643981336) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 9298023806540972556346) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 1062954527366152242) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 846764701413228684) (lf 107214597963800) (lf 846770194608521258) (lf 846764701413228684)) (node (lf 106115557187741) (lf 119857237147676) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 9150593986731289870426) (lf 7315726437) (lf 7315726437)) (node (lf 1007727) (lf 1004413780866187334) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 111063492952138) (lf 1138823)) (node (lf 1269911) (lf 864780749122306076) (lf 8707691962986127622194) (lf 1269911)) (node (lf 516155) (lf 8264979100320919928860) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 860285394489851912) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3490079) (lf 8707529810309797806088) (lf 5033271307)) (node (lf 1548459) (lf 107215269199936) (lf 909830484728037436) (lf 1548459)) (node (lf 57730333745161) (lf 117660227125306) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484325) (lf 122604942491660) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3244363) (lf 6936642381429482881036) (lf 1543675923)) (node (lf 3825639445) (lf 119856431841296) (lf 3825639445) (lf 3825639445)) (node (lf 133605092909203) (lf 9150404814656219037748) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662517) (lf 1062972118746890278) (lf 16443662517) (lf 16443662517))) (node (node (lf 84626873552489231146975240) (lf 3252619) (lf 7231970434992514236436) (lf 84626873552489231146975240)) (node (lf 1116998273120780468) (lf 1135007169977434136) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1567320846489067548) (lf 8265069192104676802624) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16980599019) (lf 1044957721445335096) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630618117) (lf 17249018081) (lf 1044950569250971730) (lf 4630618117)) (node (lf 4362346521) (lf 12483584058) (lf 9002920932959310135346) (lf 4362346521)) (node (lf 12953526433) (lf 7896134290838605381660) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642343) (lf 1004413776705437704) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887580933094851559428) (lf 3309867) (lf 801715506637062152) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 119857706909768) (lf 9003056046445689634876) (lf 11142328850567594819598)) (node (lf 14698504331) (lf 15033172040) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 828743701672427540) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3178841) (lf 7305739392490930634764) (lf 14161240211)) (node (lf 134702591025301) (lf 8265105194513416765456) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587159) (lf 1080962874132201524) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 93464864456746) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698127515) (lf 3441023) (lf 1098959680724205588) (lf 14698127515)) (node (lf 138001394393267) (lf 138546787188760) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 1008926169741606984) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889558109) (lf 1062972120223285308) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 79187223900077411688054791) (lf 3408135) (lf 134153237332056) (lf 79187223900077411688054791)) (node (lf 19596607540) (lf 16644333688) (lf 7305793459875714990136) (lf 19596607540)) (node (lf 1459221259480481796) (lf 102266258800686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 1099000913752653832) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3506487) (lf 7748479262460251439112) (lf 1171471)) (node (lf 63225610018867) (lf 1008926176385433690) (lf 9003074065242245660740) (lf 63225610018867)) (node (lf 43435743043599) (lf 131956025983066) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952553) (lf 81370236518420) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312403) (lf 3473761) (lf 8560172032700990390284) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 1134992876326060056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 1008906378532159542) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122665) (lf 1004411580500721714) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569869) (lf 927831143100301328) (lf 6936777505910978658346) (lf 51131384569869)) (node (lf 33539064504349) (lf 1135030259721961496) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 9298140911126400680014) (lf 1876131) (lf 1876131)) (node (lf 139104664527037) (lf 122608700588100) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 40133852274697) (lf 3490065) (lf 1099008066416705644) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 963870386754863158) (lf 1044936275599753272) (lf 1035923583015338118)) (node (lf 127007486173319) (lf 119858847760436) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930661) (lf 882810539720867852) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9346855575561) (lf 3547567) (lf 9002902895471056437256) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 963849490866044944) (lf 1062964968028864594) (lf 8929061901273753084066)) (node (lf 1843345) (lf 864786790799114286) (lf 1843345) (lf 1843345)) (node (lf 16577880243) (lf 860290894061338662) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 3244397) (lf 6789167512429386874900) (lf 12282159251)) (node (lf 35737953558553) (lf 819754091852234776) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 1135009369000837178) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 1098983324385181746) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270359) (lf 10939334680) (lf 882798991359115306) (lf 270359)) (node (lf 12685107357) (lf 138548935098396) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 9298276029010826690656) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 122608834773062) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p35586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e4c4534457a70a115431e84c70c2d0c463e2868880574e1494185df0bba176c2eb8f970622007c013809910aa17342e886eb0dda49ec90d802b24c2184c940845724e602cc05691eb228600f448d88a3109222bc45d829126fa0e9c8ea8305069609c402e926d0912153c2a6837288af0c44015936324c100ae9c2928310aa174c18885f508aa00ac22b890910b222ac8ca9143274a4e349cbd39d272d4eae4868900a74b4e1431e8616a32b11549c2863d232a185a42ac8552502184c930938d06224e1494185f500564e8c4848859115646548a1939d0562495a8cac5f5270a4a0c188861324c200ac9d1890910b222ac482885110e24e3404c8027002e03149b68265039a4654183816aa747111422b539f8f8e1a2242ac67b06224e1431e861726c621529cdc97b1356259a42ac31124e602b48a1803d10aa47549be88bb1092228c48d537d862249cc05991eb0cc2026400f85df0bae0a3c15a827e90ab0c440569143007a02cc8f58661003e17d42ee85d70c420984451884912ce1754223937d24d90c469c292830622177c2ee939b24c2012c01788550dd61bb493d8141243521569d2919500824e149418311273e17d413188a910aa26649cd92610c264e8c94053a98f8a1c5a9d2d38525060c449cf85df0bba4e6c930804b005e04d490d86ed0bea184c94093a504bd4e9e01e8264a74b22a442a899927471c5c9d0c7c524f94e7e2ef85dd06560c548ca921b009204d4017539b808a11149c29283273601248ca937312122164455936ca73701141889385250617d42ef85dd005e4e64484885911560114132936d062a4e6c8ca539d864e09929cdc13524354e66222845ea72319843424311a72200f48a1938d25020c449cbc2ab24ad4e36309804524c10c469c691eb2722019c936861f00ca475402980210cc2000c9c292830bea177c2ed832704be228c42488af11762334138829106220d2c1d3830524354e369c89385250617d4022832724c2184c940938d04bd4e469c8891aa72b24149c9c99f12fd4e46010805300ce49b49c992610c264a04451884912ce22ec457806523aa187c2239385250617d42ef85db04e20d2c9c891eb0cc21754376921b060a0e9c148809d0152450c2669272a72722ac42c8909088e17d4247845ca7234e343509280a71b17642ef806724da187c03291d511462124457805304de0ad414e8271069622a442a8999270a4a0c31e85f50cf6185c9c6938f053e495a9c7c3270f8e1c5a9c6c0212506177c2ed86eb0dda49ec90d83bb0602149c1a453858c2a498402285f5270a09829c5c90910b24e1e4558260a70b22ac42c89090c2a4e0e9308045270d4dfe42a89990e2d246e2fa82608e1b19ec01e92830bea177c2ed844508aa185c48d870d26da099490d9195060e0c9c09a830324ae0e9c1dd91eb013a198414888bb1092240422f491b888a17d445588591212117a386c5f50c1a4a0c18a826488d31d540c38370805700ac93993851212216445585f526fd00ae9c184450bea175c04c802b003e4e1c48089051212212442888591236259c4bf88ab271649fc305860d25024a0c32f868904ca12cc38684db0baa121c234926ca717007c00b849d219e4e2608c8090a70700fc01c938322854e1e22285f508bd4e1622285f5015a450c01f845ea7074ddc8675381923626ac480537f815a450c01f8260a6fb139c243536381324d8c8ca86132502197c2248615250617d4293927d24f61f142bb931d266a12d29b1d36309a6450a9b1c6132502197c04c9362a6f7246c4d588a2a6f300fc3048260a6ef007c00b93758226023a9b9c6050086117a9b8c7030f5a0c0a9b7c12502b14db6303832b04c94dae3aa81870aa94da611d82130b7a22644dd8958a6cf09940ac93659152221e4c38886a6c7180c01e844926c64a0c19582651146229c4248851123621c44bf84b5018a1a242c9927ca6c71124292927b24fa15dc0ed84b526c303149afc91b135621b29aec7750ef620729adc1db018d4d660ba8739034e4d5e3b880979122258c4d34095812e005404a468b8c5e0d9c03682808d0f1a2c2e38686a6ab04c40b5531d8cbe1a22098c133026208c23f5c5b10d7e13c23f4c7e90ffe1faa45cc25b06724c7242ec85d117124564ab8914a6674ccc45d53538ffa1b3c4dc9351937626229a1c9ab12352436424890c862300141889342a69f26ac45d534d921e24729a5c43b07494cf6330933ca693000c9a3c661051d24ce42a8932a68b187c23a49738c9221364268972a6870ea437682f0a6831b6432948d190aa2342487c84d121d4cfe48f899f12614cf64bd8688a67712cc99cc923117d4cde344933592364cce4d5897aa663208c36748b1935a22c2997c6e30ca5248e42c8922a65b26ac45748cf919e4cae4cf88bca653257c993c98f10f94c960c08185005d4c8e0c1817f005d4c863d081bf0b114c7e07281089ab301c41404437883a10da161c0af05860a725cec331026a0c025cacb9d1ab20e241be8b949ab32e746ac837b175d2e761c38379070a2e7298ec1350df60c0298dc217043e07da98cc1bd05f60f3298bc219044207da87bc48f093a126487b531584ae178c17d8282a6274c549898321061248b298ac31926294c4e9899315864e0c349105313a42e0c5492e4459888a1162988c2470869) (ReplayFast.packedGroup 6 0x238a4a7c99f129d247e4cf891e90e3267c4384941935a2502450c9ab1141211e4d58846925f26ac49747fd93821ff24dcc9c50ff925be4de87fc92db270c3fe4969937e1ff24b3c9b90ff917564b485d49143259c2ea489f92de175244ec96d0ba9084e44f82129137227410948999142084a42fc89b0425216e44c821280bf217c02f401390b6004a42bc8570025214e4298012909f213c009484b9096004a423c8470025224e11d85a30b7e256c4d98893035e078c4d887950fa225644dd88e5062e0ede20f83b68773107c1dc457f8b4a15fa2a4c5a70a91152e2d3854a89c316a427044e58b521392258c449096112d622484b4895f11242574511889614422dec5a30b7916e62d185b88b77168c2dd5413848e504aa04c42728114fa621293e8a7e3095c9f853ed884e4fb29cdc639273550a612293b890c720cc43153cb8cce4f2a9d2c70527494dce2229372a74f180c9d35427849a170a9b8c25b26e1216620f88588f13111c3c4497f8b5a25fa165c42b059513c62d884f08b0b16b42c244c388a2130a5cec25b17390dbe214836e86e710a41b9437588520dd21eac42707a90f3e21383ce879b109c1e6428184ae0a0213ec25704f90a0e12b82828587096416142fd84b60bf2180c25b0601148e229852284f7095c13d4489889e12222acc5af0ab1155e2d785568aab16bc2aa436d88520db21b8c42906e10c1612d830485ff096c17f430384b60c0a14ec2590539121e22784868907113c2414485889e12122a8c5af0aa1154e2d7855288871094221458d8b5a16322c4c5ad0b11161e2d685868b1716b42c5448b889e122a9b5c5af26d507ee12d81fa88d310a4234468b84ae1a2a9f9c04927e605aaa12c60d0e61508e0d1942192ba223e4d2888ea83f178c398493b92c624ea46ec9a511b9505ea0b8714a83b0a4c1e6541b837a07c2a0cc71508ba505e484899aa82b22244cd448b80e218e424540f181ea03c4017445d888a1172012c5e5004a09faa09c5a3106616f2a08cca916d60dfc646540f835e078aa06c60b0ca9502e11d896503c6225e47f8896a7f7091c9fd54098f460f3a2e0c5a30b811ad631786548d671ad435985f2a80f1da4a02c95d134726944d15403a8062da41c08b64a8070e2c1c18c8aa137500c84d81dd03be420284dd09b03b24232a01d095210a076c871540180ca4ffe024808ca7fb200440487e0a78711140218157278611729fbd3f716ed4fee2d188330b7a22ec21b43d1884e0f429fcc661013a1754147896f118323c446053f7996a0dfc64a53f5803a009404653f3804202329f8c06505014fbe31b863310394fb63d183d0a7d7198442453e99076110a9f3c97710d3255c43453e584ae18bc13e53518d9e230e9a888c2a7c7039415f485d8c4a1bbc1aa85d504e221744b743d3884e0f4a9f0c1bd03ed4f7e410870f0fa14f762fd8648916722cc5b953db8d7a1ae42f953d9813a0a42960d3d925aa125c96053d9893a124497353d78ada36e29eac5650abe158c6e34d339a6606740cb911c9a67450c0ca91229a3f12742fd845c972b429c8bf819723d52dfe5ca8b7f1a6634641c58d1e9a670dfc1c18d3296ff2e545c88b7f07022e0a9e9c8090ffe1e2a9e8c8230fa14cee224866726764f2a9e7c03f08bd4f3621386f70df60f3a9e5c0a90521117e300845e9213255c48453c9a6ca055a444c95711114f1e37086d510394f1630887df0e614f0e485888b91e2222a9e0c5e10bc61eba6acc6391ab14efe407880b101209dc1ba8227059525ae212884304a6110a459c2cd16c20b4c57c82d516ea0fd421289ef0b4620bc122887d0b7e22cc0de81c9168e16445b848b38b460b4c57c824505aa2dd441789ef084a0fd41668b6110fa16fc45983d305420a8c45e8b790b2a2d1c12581f6917b20ec3f348b38f461eb45bc858f16e121f6122882f0b461ab421180e5074e25644af89bb131e226446189b910fa26349de82bf020e042436686cf050a188402b809d006619842fb8291117e22f44ab899f10ae25ac45980130baa09c40bb873f04261ff40d5878f07a54ef6356842301ca0af29ddc82708694ee62d1882f0b7d4e7e2ff939ea76f180c330809d274e0a3c9a788a2a76b4df441a881ca767113c2d885af09154ec63bc878110394ebe0cb8156a75b02a414748cd9356233296fc6070c064b7a9d2c1410a450d76210835ca743115c4814863883a218a22dc03908b54e6e1b08d58a72f23cc9c6c9bb11854e164ad93839366224a9bec79f0f3a17ca9b1c66f0d8109fe12b827e9ab3095c6ac521b884a0ab422151d58c1a1dfc32851958d5a1b3a4bfc7a50a3216224b0c4170fd1246e2d1824710c616fc45dc8fb115f258c4b04863848e10e242cc79b036e0eda2e1c5ab0b8521562d684270f5a2072428c7210fc907ee3828141060107e60fc821503f521262ea939b0d111e362fe82628f13189c02e84768e1b0984309c0850beb229422bc9ad10c500ae2fa802b24fe182c307860d2502498494180450e1a450c9cb88ab10b22424015927f0c1e4e0a015c02b219e00dc22b92730bea1e2430992810cbe0984453885112fe1a243c4861325024e149d092828f1300ac8679261093a00dc22b9273089217d43c488ab10b2242422e47898056433c01b891a8a9f1e34400878888af115c26292608a9b)) (q (ReplayFast.packedGroup 6 0x6f4118555b837a0f4aa7ac07f29e953be5f2858f17ad4c5698a94eeaab3528ca9c802ea8cb03cca32552382fa548aaabc3072a664c4aaaac3b92aa7239c47a5551a72e0af2a2cc24728b153b60de93ec8cb3259ca7646578cae175c32c554f81ce08dca5e954da652041aaa5c17d0e86084c46f835c9137226c083418d848a168c0848879264e216c4af818d0b8153a611b814f00fe53a40d455498a2615529f1c5a30abe05d49f185c0aa8f1844398554580ae09c2aa1c07f034d55060a7823503c554fe11d94bcaa7b1e4c3e949299252257aa9dc0dd07fe4f82a9cc1b902be07caa9bc2dd076d54ae0be952aaa6b26443665533826a0bf2a98c1870aad54be2de952da8661f42a95c5a7083e1d0c16e952986ba23844dc5479904a51e2a93c2dd244d5486a90851310121622a92c45308a2161aa91c74306b9548628985870aaa12fc99254f38d5621e443f8927132253caa8fc02102d5510ea21810891271654449551d883e239442d83b702da0b6c1b845d5909a1752a8dc4e509c6187ca6684b4aa33144c9b5551783660edaa8ac0c12a2721dc48555118522015c0a5c857117d033e0a580ceaa1f247c427550d909a240aa85c7ab05360f4aa84c88f11ee10e229fc8f103621e4c109853f0afd541e41c944aaa0b25244ad5503825e4ebaa80c43703ca225447d54ff81ce041aa7ec6c305b153eea50845c90a705c40b782ef11a2214aa5ac1af296953e646186cca9ef06e40dd802ea96b0f8ca5a54f582e6069aa79c4e509261b3aa78c1bf03ed53be1b5830091374c9c44d54ed93121b32a75c8430b8553a643d8108a9cf1704a1081a8a9cb200440487e6a9c721dc4c254e181ba1a8c9f081f70fce06ec3cf829d0565537e3a6881ca9bb1ac427154db8dfe2072a6cc6b10579535e12593e0a9ab1924a69c84d1149534647d94cf915e1702a66c9231139532e01f80c4a993019c04754c78a2616244048554a98b094ca61c8390b854ea607286ad275151d61f49474a91b0f8ca4654c181ca041aa5fc811059552f62ca94bb904a16faa5cc3e928f952de0d794b58f2a0ee2a59c827296310dc3e994af933223d2a56c9691272152aa55c07f021121be0628649109a21baa54c24728555126a2486cca94f091403f8569294b1704a1081a6a94703640b281f2a86b20bca1a9428a90720c4a41487b911e21eaa50c8ad1215527e03f85690216527699485c0a9374e3443c4297852e19e2a4cc4351122069aa4bd32306e5525607584e4a8fb08e4a3e54938f5a1632067c1ad03c5032606780c9005d5246233948f8e8605f42a5548d8f2a06bc20f8595104a08ec2d1895912b623949c1899907720edc0f181e50fa61f4498f809d0cc21bb4091868512f64d3c46688a1051e0bbc3a086af12cd514e3559452a917039c27284970d9d52260729487886e516c08354858d5a520ea2f9481a89a1b3244bc897136d51fe38e87e0a8fb1654a15547b80ca09faa3cd4350b7d51de317827ea8eb209c21b54738c721222a38c1b10b2651be3c98580a8db12e42c5546b8c0651a69d394678a9a1a22a2ac23b28a9519625d80b4a8c72644367546189721b460e487ad0b151b2e36887f10d95517e11c945d906210daa2dc87f11f551664198436a8af1a7439487e0a8ab50a49c281e4a85720cca15545381ce138aa28d3270211513e4c686cea89b23f44c9544b84a2170aa24d4450b81224644888faa88f16fca22c8af13214e769ce8108a887249c43c544182320252a1fc6b1057d50f631793f0a87704249ce86cea87324cc48354378f2615faa1ac7d3286726644ad5431a85250be9948108a85b034c0f9541da83a10d2a15c437283b23ec45785bea7ef230444f53e390b625629ddc06100c608c29d7c85711394eb6109896ca753041c366939d9102264a9c7c60528314db60738108a6d320949adc5950b794d664768964a68b0a141dc533b82821c14181531f8fa217fc3e9487d884e21f298cc5a326d11c3601b870ca62315949ac4d1f806a4eba4e2c03b26b5270e2ff93a89383181c9c743118bfe0c4248dc41d123526fe213941c937b00e468f49bb81524cea4d9c42327c526c6a0193f6935b10749dd445f888a117a22dc44508b526ae33393ac934b111c9a2499f80824db24c7c6072739214641a88508873107421c42bd88460af225bc449096d258e121931e8b7f168c2df495788524c62238c44708e111de223847686bf10841af42bf88460afa259c44909650d6e210835a929710749884435883a10d2219c41d086510c620e843091ff010c22c450f8896143a239c44708e511d6223847488f3111c23c450b8896142a286c44b0a1916062d2858089c716a4271489991fe226247ec8ff11f923b647f88ec91c323fc47048cb91fe232a440c8ff1101084e4b18212912b258c44a492b92c624aa478c963129521fe4b1887e9123258c448401391e2004a456c8f1115921de478887690d723c4435485792ae215a4a9c95712a521d64ab8874926b255c49a498d931e2632494c98f1251231e4c788c69273269449c4919934a24624ccc9b3136125264d9894891cf26cc47348d79366235a4b3c9bb12cd216e4dd885a928f26ec4a34937937624da493c9bb124d23964dd88e491b326ec46c4987930e26624a8c98712a1250e4c3894291df261c47748e3930e) (q (ReplayFast.packedGroup 6 0x4e4c14780c10d0a1a24356882326a226cab36c6610cbe3d0cb1b9024acd7187c3235669818a538c98e56679c5e01647e156659c5e125c7e148bf917e21d4af756639e0633c478b849d09224012b2cc65f2cb159863e58e66a093049421384292bf60c1437d9048acbf027404f8f292c6e3f229d0c03908ba4e84042565d8cce4fdc9e5565b88521094a014e35891e127471a56598d861a12b2bc5fd0c123f82b2ac8dd10bd594e2138429026a0c12b28c175027e58e604b81a29187570c46189b2ac371c9c3c255cfab9e31ca807c059010d3eae02081952b513d3e3ab8b7f073e3e1a2accf17084e109418396470ab23f0c7ab9651088e0c341898fed1f4a3b1c3ef95c5083238bc29481ef054e00dc02c8fcf1cfe586c7944559860e3d3c2ac830d055a011478b8fb91f56123c22e96392b8a38aa2acd6471e2e403c2ac8f709c3f571470f4559808a15627a7c3072c8e1c2418a83211e9e572e21484252b95594618a8f56ac9f22ac4528869109a0214a7e8646ac9b109c214842b04f6008418285e304f9592e78b842908563d5c7ae827b008a019470f9649ac760982b23c427085210ac17f82fd0bc600841415645884e10a47f695f11ead403e21384291eba57c4807563d891e1274b1e5643813a0302b20d5c51c5d58feae28e548ab3123c2ac563dab8a38d2b1dc4971156242422d5639806e4e2ab1bc427085658d633b80b30539576eaed850eac6700dc18a878cac632284451825e8bab1754324562f8cc22282781cf0319e158b633384b2a99f533c46f4ecd9d0a3b340ed9000ac5715ac6f356018bf20c5cb00562988ee143cb13c933122553562fe94d50f1957b63e495ecac4b157c6fb561d900e10a440a84252c39588e2d480eb04255886487884aac3f021c22b88a504c158761d1839b0e4e1e0aaf1c1230626578ab00c6ed2c01586e04e812f1e3a0982aedc93511553c7642b88aa9e2f10a4215863900e20a0a785cf0b1e2e417c3b190529e2f1d9c3b290789e173e5c7ce87611f413c0e214842b27c93bce020831f032a578a733c60304ca153498e4cf1ac363c0c78b961d1cce00f467888a31156229c9a18875272613442628f1d1e16180c779931d2ac3027cab080c499e35874733961b1e0633c418393a72bb55876b0d84d31e05586e022860919e20c1cb0cd3992ba2242ab0bc19d010d585604f9613915621d406256118bfa53ee022849929f60992b07c61f08e158360338488ac1702a433384b4ac13027c06256078efe0e8ab02c8ab04c9580e4849398ac031d8438a55ff87c63262afec757074557ee2138429028305043828304abdb4dfc4544ef38cc257b477955f984ba57deaf380c0abeb000c0028291119e0bc2af9c42b084a5722af8c6fb05fd34ae1ed8d2aabdf027406255ed884e10ac32d865f053a02cc78555eb875257a633093d8abcf21c445355c7884e1094ae34c1389361172604cc0b18120f7460955e58ec23212af1c15726ca1e32af0c4970c3e016423b55df80825762aeec807102a1e2a790c04508b13bfe31684889df71bcc097850e9def06640ab4eb1971a2e2c2c78b929a33346c5c2837f1a5933c62148efb19e23bdc7588c729a2f261c4544cf18852109479084291df610ac67884271a2e577468c8eff05560ab414f8e671e3a3bcc01e93a705120a1c45588a710ea34869c98427084a1a2406287b1039a106268cc429084a34642138d17101e201c1eb83a907ba3bcc69082a30fcd572eae5839cabbb18243018f032bb7134478e4efb885210941cd8efaabb3055c44388a904c9575e30386ed2bab1c54ae9c99d2ba322b413254fd81fa53f2ae4c6e305b13beeae484251df6573e5b1837f18ed573621484250735572e40388150f0557267588ef708521094790c3091e41571e39084189e430e6c77d4eb1884e10a417f95330df63ac41958f20ab8b10a4215806504f5570e35686ccab0f1594ac355c187ce26b2adfc41f0f2a259aaded5bd1a5a0f7469255bd87c20f9c6b655bb91b223caadcc8310486521aadbcc0d1a820f8c69255b5808a15669c593a28a3f178c243851f0ab1536e38194daab671e543e955b180820972ad7c71d0e524f6aa96c7390ac21da2a6ec0eb29b952f62c78793104a08eca5e83eb2a5956b6069824903ed56ae24c93dcab53021c2fac5f504c5569e12081a3111e25742e055a583921eb42c455a3906a1c843c3552f904a54baad0c83f0f0d539e120807f29cd567e07680ef005d567641f9426ab37516c21c5599835e1e541db559790721a8c20087e6ab2b1d4c1ba5593904a163c2df5591906624b449388fd12b2218c0ce85c0ab1f20fc2e1558d90665622ac5c24529fd562612285c0ab0f05d439c8548ab0b22b444f558385b61c241a355818d9226343fe47d5a8661f52abfc8e112c955f635586ccaaf70e0c0b9873b06bd55e6abc92890eca4c3aabcc7610ece4a32ab5c64319c94f5e6f78bdd177215845e64defa7aa4f5c6f75567aace55aaabbc5690ace2d72abac64319dd559e2b49566aae7061c2ac54a584825292ab8c58f16bd55be3c99478aadb09040d3556baad236ec2b58bb4aad315742af8bbcaacf159c2ad8bd0827f1ce43b6413b827e04ec11854b7994633b4a5b8bfaaacb012c04955638a261542ab0c5930969557e11f83e7104e0e1421a555d884e) (ReplayFast.packedGroup 6 0x28e4d3804513820a0cafd81171c063a3c7308e77014639b47554e9b8b4e143a051c32b0146098a736c42708521bec19982fe934f270416d8e7f1d8e3a6c73640a38dd6049422580a70836228c45588a9125e22244c3850f0a224dbc0ab87150e2e159439c81750f26164c0d8823510421dc498889a700ae23c4109884701461602750c057032a020274dc30706565912736ce6d05563e92736c0412bf63f3c13288ab11124dbc0ee8fda93830a0c21384291172594ca9986e7060e0cd47368e7f04be22a44c38fa51fda0abc4e08fe69d170b5c3294e858cc21a0a736c429084e54cc18380452ba610a42139533060e594c2ed86e70bc622e47368715265e41e2736c429084e54cc19896530bb6178c3ab86552cb63e7270fc7630e290a0e1418cf1808a24f6130960311550a0e16d842708520a0c18395332c8a0cac7634283abf63f3c2258e7f014e1884213842908560a0c17e953305fe009c76386e70bd2010414e878d1e52228c45086610cce3f9c2678fc885070a0c12f4559808e4dd2141ce7f05060abc7f34283814e1884452884d1152261c73f82830c8a1b0c08b8e34850710a421282831fda0ccca018f86850757ec7e787630dd63e1c19789c11f49029e6788ea10bfa387c01b82830ab224f4b2383070f1a22ac4848f43014e39fa49ec283127a3a842fe964b19e115661418e1f127a3a842fe8cf11e2e15647ae8f572c764de22acc5591d0a131cb1b82831c3e00dc03a8ea10bfa33c478b95fb2c8e0c1c3c688a3115624344848f431f86599cb32965f1fce3f3c79484470c3e11dc42b86611cd93a161418e1f006e24f475085fd19e23f247b0849d08b6591c4858307115a1e322acc2831c3e00dc49e8ea10bfa33c478b809f0ab23a147ae96491ead3a1622482831c3e00dc03a8ea10bfa33c478b95fb2c8e0c1c3c688a3115624344848f431f86599cb328fe71f9e187c23b88470cbe39b628488a08ab3027c22482831c3e00dc03a893d1d4217f47818cf11e2e106c33d85590f1a228c45588a5121a21a4484884d1e863d5c7e18e072cce5994afd861f08ee11d48078847010a191c3248fcf02f21aac26f823d025a20a410995348507387c01b893d1d4217f426884d3098a0a0c7bb8e711ec23dac32f809f04c2228c45588a7268621d471dd3931c750a0e26284d309a2387c01b8ea119e23c5c2138429085657ecb2383070f1a228c455934310ea3a2cb298305023a009c01082830bc20a747368e850892027c42b80c500b23b32742c4d109a61314afd8e1f006e3a846789647060e1e344519343084e10a47458305004e10ac01082830bc20a747369653115621d4799901f1d0a3b4a745ce1f006e3a846789647060e1e34453939311464d0cafd84c509a6134421384290856178c37385e90df60a0c00f829d1cda3a6c7458f33203e40bc753c66106213a6e821902920d23d1c04f86671fc13a2e4539393115621d445193431c3e00dc75085fd19e23c5c224865f013e12d434488a1018a164c30f90009cdb3a9c7478e8b1d3639b432f80a91fc315dc25a4e8583b657ba70fccf1127a387cb268cf09c9722b412f4e0f8a9a1a12690c497201d24f649e84d31a4224f48028ea10bfa33c478b84c504c2383c45188ab114e3a147f99001268621d49c990089c7712d406285932639383e67895c51a42401475085fd04c2392c71d8e0e9c97401475085fd04c2229442688ab10d2187c24b80590c8e1b0c7f080849c77229c9c988ab10ea228c9a1893d098a401475085fd1c9638ec804d31d0cbe55827f0c0fd1c6b10ac21282d89a4334848028ea10bfa33c478b842b084a402430f95c51caa125c02c964f04c13486268893daa06401475085fd19e23c5c20d8d2100ea098445188ab114a24344348909109a3d0c7038fc31cfe599cb3284470c3e403cb2f8477010a192411e8175108e03fc095812f113224f4ac34d21aa06401475085fd19e23c5c2138429085641941329025060e0c3413d827d2b8a3f84715801f0bc238bc71a829d08ba386c48589050cc2027443b8d20a0cb401475085fd19e23c5c455890920ca59046785503a00a33c4a819641014f3a846788f171f86187c70380b70bfa106c24b805904c2228c455890d268621a423b8475201e021411e817501ce13542648fe71f923f6c44d865f0afa029c25a5503a00a3a842fe950327163d0aa81d0051d4217f4678950304ca0c34ae282ab1c55540e75085fd19e23c5c455890920cb58f422e50259d4217f47818cf104ca1564b1f500599e2571401b803d008a38bc2698e0e9fc357147074ea199e257147818cf11c9e00dc75090051fc241cc26b90649fc33c0c7278ea1200a40947f08f43120a4e4cb36842b084a1a14361935181aa0b62812c4d31d41401678196570c06135c8394ea19e063a848399025200941962ac8fe104ca52847a150259e061344b2b50059e063a848398e4f006e098478188ab12123d0c2688fe09ee3027c2594f43806e4012750cf031d42393c01b86032cda3d0c812809f1ee2228c45588a7268621d49c984b5018a1a242c99064a00b598c22e4f719e0659b43018cf11e2e401402c8037088e10a421593a704fa593430c8f71062a0c4c83c8ee70a5240f437995029e873c0c75096371e863c0c72780370c0659b4130809d114622ac453934f10ea)))) (q (q (ReplayFast.packedGroup 6 0x2f3683387df0b5616b45cf821d044a2eae06e81f697531d6c77590670b5616b43ef8b9b82ce2e7a3add07b20ce16ac2d687df173e07343ad821d044a05140fa8b9b060e0cbc2038f7502461bb4020860702a2220c44488cd13360bbc38a834b2bf92e6e83387df20f60cac5ccc5ab0b5a3ac25c8c5af0b5a55c25adc5af0b5a16c424184850bc2007c26147df8eb61f7c5ad880d100a2e4435187e0972310345c5c72107492d6e40688050d461f9a3efc75b101a20145ad87df170f1cb43f247df860e1ec419787df06763dd483d8eeb02461bb4303804102ae505438b4b5b901a20143f3833d0fc12d4e10e82250b5a2f5c2c88b5d082a2e6a3add067101a201440985ad17321e145d487e5170e10545c5875b17ae16445ae475ba0ce3e7c4028b99175220343f08b870fca10545c583fd20f638342d6882b0eb62dc433d85a10b6216445a98b4d0f361a5c5d58b5a971716ac5b94b87973220344028ba90fca1f84409878520f63e7c8338e0d0b560c845c8875b171a20ac33d85a10b5a16c45c58b870b222d24201869717022e3c3cd8bab8d5656025d4c80510262e643c2907b20ce16ac2d68ba9175653bc5bc858f0e1e2e2a5d5cbdf171a1c3c5ee4ba9a0ce16ac402881317321e1483d8f9f17562c0c5d48bdc960716ac2d68b9f043a08942d8858f29de2f24415816703e607d405b80d307ae101c5818bb1048a039ca434bab8b5a20144098b990f0a41ec7cf8bd717531d9482b4b99a0ce16ac2d68ba9179a2e643968b9f9fc22e7c5ea859517b12e7e2c8859317bd2e665d48bcd1f3e419c10e822517322e6e0b381f4973308ac40985ad082a0cdc203837117362e645d583810e4e2f5a5cdc5ab0b5a2e7c5d68b9b07021c9c5ee4b9f8b1e2ec45cf83810e4e53ba5e6d06715fe16ac2d68b8d1716163c5c987211722157482b4ba995fe3e7c11585af102616c418f83091dd63dd445c90570a520dcc24590410a76401a57fc8050b5616bc10e85ad15fe3e7c5e58bcd20ce16442c78b5517a6596c390872d17a22e241c38ba9081e110ab2dc80d100a16bc40987850fca2f4420a840f17120e1c5d454d981d65362b27c23b2c9b58f42df564b8b5e16b42c78595188d25062b889411205554607586b12aa1592641886ab0486591ea278438ac831a8c45e563f905e50a4b1ed4450d9d58ee438884e979f20c42194aff8b5e16ac5e685ad17960ddc402821d15fe2f3c16882d5175220cc48d85910b1e2d545e99637882e538257fc5af0b562f3441785b117821aac2d68bcb06ee087411286cf1322264c457887f11fa218c5d4843b05a62bfca14958b0b2202dc0fb8b54a89f513c47c55c1848e20cc3c9858f07ce5704b0cd4af0fa1580e2b0856719a937be3ab85ab0b5e15ac6f755019d4a17eca8095b4abb701949c4c0492711571609b8522ab0f0d841cd55738aca3512ab8c4532749558616983a4aa6b0d2c17755039d12122c73555018b5e16c424e848f1c263a24a58c067090951ce41c9426a8071ce40ba882d071610e447b888f1272268c0d393ed8a96125c3b853958f5a07241e9537987d20f8c5d05373904e1e4ca58536f8cbe39163008e44a66f01c4a39531187fa4fb27f0cb572ae22d6242cc83d0f1511be02e826e82f7027c7f0405f914202749a793d9051e112c49788470a22143c0bd80e904da11bc42c88e700bd424e47383b6a0d30c541959092a0cb174428850498c5a121a821c159207b221c439502f8a1e002c23b4329865207649b750298f421612812c5e30501407e19281d926cd401604f80c08137112c096809b108d4006375812f2bb658ca7f9c09f09653f6e30f849700b211d2259c65f09653f0e24b92e89f430d841404f778c4255127b5c61f092e1922458c8b110951cae40488010e561f8a7b0c7552ae53d7604f865f266e12ca7a9c03d006e421a0e2c299038a0f32769c12f061a0bc476982649e8f3d1c2e4825f1d73228c9a788cd1d713d1e17695f511a222a412e4f438c1233c278bd43927313b0e304804504c13ae617682eb0ba2003c1484e6181463c5c7308eb91c9e0c341898ec29d7318240228eb91ea60c94b0c4c538ada314a799c8330b7d39c6304804504c9398678b80a3055639c473083131c9d3c5e0518e7f1e2e0aac73f4f179eae029c7638f17069a3e1c214842507360e8c39383469e2f048c1898041055e3f9c15582a10c063e9479482650752228c46682ea9e07181c3768ee784c60bbc769c8cd11453b36a3a8eab90b623ca750c2392a0139de09786f30a21393e3048e03808a58624d4c8fd135135564c389809aa720b43b689a911fa10e260ac82d087127061a08418934f109c21484251aa635541f48c1485071c54a0a815881470b6c05186090c0e59147f6830706660ce47c38ec700823a3cad888ab1112055c0cc8fd48147269c4e082830146380caf98e4f0656011413188ab12124dca727d5fb207a04940228427085241e437d8e6d060a3e7473b80190042098c455888902ae06540478e4e9cef109c2148307063e0bfc37d8fa09c8b4e649ca86849c0757cc77340a39382028c08b8e608147028c4d389c11c0639dc74780a7008a03f418f8263115621a475088891c8a055a747c11d2091391608881991c8939de38495fb0a69380e022831f04c622ac44495fb1d1e04940ab81991d29) (ReplayFast.packedGroup 6 0x134482e4bcd8b5616bc2d69063209615dc8048bcd1bcd40262d785ad0aba159c6db5007a00e1d8c3b08f9aa00f418c3b38fa29eeb023481990071eea1d8480e5007900a204c3c14f75811a40746dd849f09263d5671f8eb11fed36ee2d585af1b8e55a46dd4f378b5e16c4310861f1e1e122c7fb4ec58ba2172c8174de9a93a04223dfc449299a05ea3dac5af0b62188430f875b9e0e122c7e341798aee1bac2fc844902f62484491898712662274388850b0a22186c30e861f0f6a1efc0bc94ac8b6f3adc460808d100a16bc40985b10f063b147e68ff11fb21d842db8f071bd215dc3ad8fd309263d047e385e3090537a62da8fd88eb718843b085f9089215dc7e98f410eb61b9c2ea45b79fe23f643b085f9089216bc2d685b109163f1c30f85b50aee3f4c22993a51e823d6c3ad86e7114226549bf45b58b5616bc2d68de91bee157c5eb44df8b5616bc2d085ad0b6236d46e38dc11b76137c26e85b70b6a15f42bd85430a824eb2762c8c11d6e02342fd803f2732242c4568f371d8a1d843c6831517b23da2762cf551d893dbe2d785b11e2a122c7ff4f37811a3cdc310861f1e953cde0469063093200fc2fd939912024d0c8198f37121621ac48684451d8a14b47a085e31ede22847ba8f251bde576c8078e5e9fcb01940494f758b5616b43c484750aba15942558bd49edf16bc2d8848320253d562fd85cd0c42187c7a5852d007e16bc2d685b108a64e949cc8907130e1c547aa848b062a3d7a7aac3151df13d2e2d785b11e4a122c8094ec5807e17ec2228ec520664e6448093431e6e228432f866720fe0a8c7a6475b8b5616bc2d884ab1bc637542af875a9e8316bc2d695c49e6f16bc2d685d10dce05ecae2904a9d8b00fc2fd93991202241c4c38ec50a593bae09a83029d8b17ec22285af0b5a114c9d281370a461b9c38887150f8a1f2418a88a11ef63d8c7aa8667054e3c9a75bc8c1011a16bc2d6902320e2027c2fc8eb71d8a3f7c775903b08a64e947b790510dda12643b0831528313bae81188c1013e02348388eb71d8a14142964ec5811a41c42fc88051026149c81d878320a21d84762849f0926393476bceb120053b1648184490b5616bc2d685b11d8a14ec801848b1d623c6472680570c9225c44bb884710d2141cb1280869d8b16bc6dd4eb792060004002803f00663f7c72685271d6240ec82890030dd614ec2499628920716bc2d886210c3e3c642459002918302dc046821d044a240c7728ed703e6027c4608eef1d6e149476585fb007e4e644858877018a077c1568ec49d6f13442974e3b8aee39da460c09f011a17dc32f88c11db61494765803f273224044858905268621dc71d48c18cbe1124046857702f624944909343118224cc480897b1cee4f3c75e8ecb0c2a3bac75b85f7263a1f2c14f8ec49dd71bec04685f7100a204caf4931d074e1ec43e58ec5066e0bfc3988419072e1e2a481c08d0a5614a47758903013a3d04828903b20463f7c22586670bf600fc9cc890112164d3c4978f371e723dbc09786f30a1e004c450853b00a618649d990029e83023429585291dd6240c7a58f411f993d2e3338f411fa615dc0bd8925124223044998e771eb63cdc79c4f418bf600fc729ce5327313ce637d813506720c0a79bc3a727b1240e40682251e5a3cdc79c8f3d1e8217ec01f857709324e64480890b120624149a1892f10ee21349c9817b1cee40242e58f271e961bec09a833906060f4c9e2875727b93bae29580b705461362752c1df0189394e01e8c478bfa4e2a3efc8ad04c102360468fe50c12415c3ef95b4910b50e473b4883abde544c22f446d934625a2046c4d3011a1494820905708da14ac77581971ca63ac4803853b20ce16ac2d7821d044a3a940f981db189215a461a447580ba189c23a408d811a50542698fe4811b41eca0a8fe51d4a56049b0808d098a409a046d067013e3ac48038447009611342d785ad0aee41049d285271eea3bac18b81230076076c0ac8883110a211c4388053017e03f40464c418aee31046238467186d5606ac09027282a13147f255819ca650547f2936120ce15dc820846d0a4e3bac0cb9056a9df213c48f8ff2a95f090441585bd290f50143b85415a0f6415c3ef86052b694dfe18a8714a6c311b440285ab0b5e204c2d690570f064d84b128de8a6c316ac2d785ad0aca58aa83bc1750482157c41294230b793f869c0845e9f77019c9d94f9fa6c212d27a2c88b02a53ac62d785b1296138369bf89068fbf1f7c246900697b32e442964bcd8ac236fa5e3c873110e054a33bc5ad0b6202ce059867709852ea637d830295ff151c2a284df09ba4eb23efc5af0b62126c24280671ca51d6e2d585b1178a15745e3446d88da1f7c2d58bdf15fe415c2ad8bbe88db419c2d585ad0fbe2e7c10e8225175211b415581f288db419c5d485ab0b5a1f7c5cf81ef0eb619ec2368aff0a5214ac82b904109b214ec5ad90068eb71d6c5d4d0670b5616b43ef8b9f043a08947dd81f70f960abc83b4a15a95e1f3a236d06720f62f3423687c50eb70ab483b446d8eb63bac83385ab0b5a1f7c5cf8bcd03de3a945d48b9920f6073457f85b117b228545e4815f062a00f47ba8b912082141c2bb90271c1a0c0c2f185e90986026400f80b327663d1480395ef08da58ea706d0670fbe16ac2d68b9f07fe)) (q (ReplayFast.packedGroup 6 0x40ba49ac5cb11a617f45c8907108963eec158863d16a63cbc5de8fc7126a0eb42668ff70cce2c0c3df852b1e961bacb1849358b96234c75a84cf0bfa2e44838863d02f200f449a4bbd8bfa380a5a9c5cb11a617f47dd8f0900ca095c31e8b0302f21efc1d68049026a02ac017844d1c063f1a581c5cb11a62e448388eb5099e01042fe893584c622ac4448f6f1183049477b45cb9f763c24032822b10260b6c2e583710501172e7dd8f0927e251ec2e58041062617f415a8f09126a0eb41608f2f013a0994451934f119a0a3c2e888c0926b3c24481c0650ab1172e784863d12050ac631e86190c42187c158875f1f763c242e5890382f21efc73283ac8b97188430f82b10ebe172c30c8f090f6b0c4c18f88d31c12133a158c6210c3e0ac4469907b093e172c2e2863d06260c543df8f4b0a5656d43da42b1a0f6127c30f8621100a204c31e82b1099e1e2c0ce876717790ac683d861f0c422014409863d0562065c4818f4b0f061d845bb49038df6188430f85cb060e186449a8f090b9f0d8418080211f410ac683d849f0c3e18842e2863d0f7e0ac401b89031e964e1c2e78909137a14ac3da4903806e3dd483d85c50b9a1d8413088a9130e415c48148d38b5e16c4a8045cb8c3e18842e58f6e91830d2c1b08f5f02460bba2e5c8c10c3e18844698f4b0ec2172c409863d100a1e0c2d68bd70b562f744818b53160523065e8861f0c42186446081971c721d7c75aceb11e1238260328fa09183188430f88130c7a201446987831e961d840bc87bf075a23043da84cd1206382479b48c18ec217142e688c09c73187c31088d31e961d842e285cd0e2a26544668619032e1d7c7588f091ebe4fc4091953491a7187c31085c50b9a18642d785ad11a641c422993a50a52149437c8eb50f6a148c0218499023a008422e93c3276624040cb8f091c723d7c4668fac91a72f4430f86210b8a173430c863d1e02234ca0081250082065c3af8eb11e124fc41a583611dce3d7a469cf0111a6188430f875f093e171431e803704c622ac4448869010e002ca8648d397a2187c31085cd0c3218f47588f0927e201947d0834b1ebe04bc17788d311125436a0095038082055a7d6d53527e13c06b0887b49deb3eb42458f0097a3188430f950320e2133c31e8bd10f7e05e41d68f6f0b8a1734a7d87b5099a3cdc2958f4b1dea26544ce892f115a098c00285110aee240aa81c63d17a21efc310861f099e3dbc3b385c50b9a14a42938f4b0f6a230602288c0aa033d7c2458ef897a3187c3108f6f099e0664409863d100a1e2c3b385ab17ba16bc5e8855b177941c62d785b11e22122c7fd4ef58b8a173470f49358b5e16c4241475f8b5e16c471c848b1c31172e384861f0c422014409863d0f0657947b744cf8b5e16c47c7848b1df90ac6096937f0f7e05e404686190b9e1714310861f1e960eb42678f3705623c2477c93b300a6019c70c80372c66228c455890905523bd40548847025e3c44293845d0f690ac604685af0b62122c154861f1ebe0c542678f370b9a172c79780a905623eb41d482912bea4d3c451898e875b16bc2d89502825b05e404685af0b6224d4310861f2a06023449a862126fe187c7a5861d0c3617342e786190b961efc2678f3705520ac42fe83311722203411285a107a654cc1b08e051e223c2477a8f01276602a4193805300ce386412f8037114622ac4548857269e21a44c38129025a4f2c1478087010a0eb4072823d113226e43af8714926b02342fe87bf066204d45c8937f02f25404757904b009a133c819816b03de41c42bb82a91722412c225880d044a3d341e9866706061b9c450889d114624d413080050a215406157937f02f2023440288130f063a643b08dbaa99b01344068225026a3ce401780ab07a607bc0b554ad90d6245aa4ec0572b515066a0c9573171950662ae856b1711500629587bea6ff1efc0bc82af26fd399608894008f7f02343df8e649d9716b42d880ad09851efe3df8ee09ccb05e4732808d282a134c7655415808a17f4623845ca827124c2478fd8a7bb17dcb174fc1a0fe41c43e58fc0a78b0e149c5c1a3112210d2816d02d0aee411a6fccdf918ad4dfea80852b1d0541ee310861f1edd415e3e28710a05f126481795aa8d0b1bac38a417982f2023482b868520f53dd62d785b10c42187c7ba507b8bfa41ec01e82611156242422e84c51fd54d86013816aa0f72d6c806849320b9419e02b870c9dcb228c1304e53ab0a3ada3efc875270d1a167298661007a02342fe85ab0b621f7c34286c31dca22ac43a964301fa140a3efc03d0bfa1f7c4c24df99bf216446fe4e5382f219dc04684c5007a17f47298f2ca0af131c0bc5041826a05aa817d50d08b9409e24e845aa013188402b826e9eeb40342458f1e9dcb00f475bc5fd04c1230624c94188b6b091c41984391176504a0bcc0b7043a089446081791dca07cc2da4eb58b5e16c4310861f1d6a122c76845b59de2023440285ab10263b843c187610b6a16dc3dfc49f0926385c7588ed08b6f30ec2c88dc682f3230475b85b71eea1efc293808d100a204c3c181791c13149c2da85771b76127c2498bcd9c863ac47fd41798b4238248319037201205e23dfceb7118216dc7ba8527011a2f342fc8761206e1bac04690271ede18843df50278c3e1efe3df90098cbe) (q (ReplayFast.packedGroup 6 0x443487b90ecab5743fc88c848f21e956a62b4856b1b95565e120856b0e7605cc4159596ab33144c29655978b82257444788dd13463eec0d183170ed95646410870f0ed9252e11f85691295561641582410ad6170248ac8b7122a1e22ac0c247129555ce2748071090d55beabd95bb0869552e11f954aaad3119c2a55565848e159c4a5554b8ad6252aa9ac13506014b1e24b849d258d252e41994d112954c263b19308aa6304ec29154878ace521c2e040c78e761dc2061c0c70006030aa89c06720915436a0285c088db11b43b846c98d921dc4a80c9a3131553ee4af898d0d9153d60918c46a9d726843b6502f8bf640ba769c6f31da5539e224965ca99b1594b2854c18b4e552a9f1c24127c5527e11e949e9c3f17e470f4f0984863c22a45c09d1d4952260219398a8071584a014f03862a3c0aa42c3412b8d51ee2c7956ea8eb0104af15435847e5642a15c56929cd230e35688c2a62b01b498a5415847a53d2a00c83129094fc6121948891270f8444953d58c024e8a79bc6291e6d3ad61228eb4a79f00f413044cf8082133a9e1c33f2b990ca601d8328a76700fc9cc53a58c024c729c3c4232c454dbe12194c0a6cf0914a154f53808a3d4a9a5c3e32b314d1e3d19596a64308e4a3a522f849a53c283dc445279d252e419894a9e3716b4990408f811e3c6a838d07120f62a6c1ed8a32a0f70f741f48a1ca0e32a2455a83e3143d409e2fd9026a0cb02749a350578c0a304a828c7552a6140ee314862b1039407e2ca94349f771cec1ae4fad87fe3eae14993949f4316fc49484e49eeb06fc2c44f6f8c86296a7a6c06f09093d2e10f821703e5147e01081810a3d3cde334860b0be53c6631884869e2301ac1184f0f864a0c348c54f0988624e5c4d94f01872a09f277bc62104dd3bd69648315245d3bcea6d8302940f08fc0d14a05940a281c2f94ee78472090c11f8af6827f157409f4ecb929e24c2762c3d907b6303a196c2dd06593ade35580e711f623e443f892b131a522c08446b78d6e17ca75ac0e52a9a50a248dc83312353a4e07386ab09c9094e12994ea9cd7200c40587e09ccb20d43c14e538496110a71cc7270a9d388e355963e9c3308ec0f14e098476079209fc82b027d36ee81986771e99311e37682ee988316ac2d68dbf186e16546e148d380620874112863d11a614946238dbb1d3240dc0bc814503e618f40bc905103b616bc2d685b1098a310480e4dbb91a614946dd903b11a614ac018853b0c7a1efc01888d3092636ec0478e050b5e39340cb8bb49b7700c42498c4711a636ec29d85af043a08947048c350a5607ca704c53b0b5616bc2d68db70b2236e26ddc0310926311c4698525011e0874112863d1d2605e40ed814503e636ec702c0652ac936ee721819716a1311e26988d297a314ec77d48d38062234ca099414977b0ccc1804b53824a048c7b24abb8b5e16b449ac6f90a45234e01894130b5616bc2d68fd911a624d47198197176a2edc5dc95690e422efc2c78fde926b16bc2d689351fa61be42918019137b3f94047493591a60514282852e91a73f6401894130c7a05e43df8e830a523f4c29d8fdf0b5e16b46db857709923f323afc6fb0e611d6e020936689bf0c4c71144cf863e098a1d6c33d2695023e0478f1481b30cdc39840938aee41940bd408f8c7a023c78384cf02f2134c735408f8062124c1588805102618f42fd8045011e05e43df8e6b01263c442948783075a36ea049c4470b5e14ec55d8abd08ba2404486892f1d8a11dc45080530dd61bcc7928ef906725332047cf19008a00c424985fb08ba24044868145056216ac2d7821d044a16b40498db71b7211dc2c8805300b230d470c81f301b2034c0474093808a00c424985fb08ba242c445814508aa16ac2d785ad0a763c4422993a51df214dc09186f90a460064010809309be0c4c9e144df8abe4f540a787271a79024e0918153032e024c70c44cf8062124c0a288050b5616bc10e8225102616b431e8f19099e3c3c2668e6b03e6076c61a8c39186e15742c785b7187a1c843c144cf8062124c70281450b5e08741128f1909be3c9426785251cd607cc78881db0a7630d226fc493100a204c31e87090ec21e0c26f44cf899a3c3c2d785ad1e321494788853b0aee36da1d6cf250ec23c52154c915115500c62fe85af0b5a18f426787bf006241c422993a50a52149c4698f4b1ede1d6c18a94fa806318f42678179075a00c43af80370bfa0ac422589351e961bac4de8e530cb63b2c1548ff6937b133c31e8179075a16bc2d8848b055e24d47a586eb089618f42678179075a00c43af80370bfa0ac478f8e530cb6197c7658f0e926b112c267863d0f7e24d4295875a926b00c43af8037188e26f23adc5af0b621d6a267c4cf1edd172e01b8eb6899f00c43af80370bfa16bc2d8849f032e578c4698b9120e224d409284cf0b9657641928ef496074d94a8149358bfa0c7c779800b1f55172e018875f032e18f41bb843b100a16ac2d788130b5a2dcc5b88b6f16d215745bb87830e4e1c243908b632b822de2018c1191d623c2403285cb0bc216ac2d685b10a061b0c36e8091201a005c018804b09863f1c9b78ff68f6b010480f42a98cce197c79782a92019172e2e588d31d6a133c7dd8f09056218f42fe89350f6a0c843df8f4b0a563f1c0228f6f0ece) (ReplayFast.packedGroup 6 0x4b6e2fe86030c124b6aba7c62129a95d363768716ae971bac38b57498c16194ab26cca307b62feab01c82f2c993366b018cd8ae8f0e8c197967aae8b330c65f856b16d55d0eba185670ad22ddaba1cb730ada339a9b1c0570c2700dc309826289df13bc9b155f9813a57e2ba0c60304c55c7e30092dead935c7cb64573f905e58f2a27c831289e517a6bcc1b1035e35e2b1cc3832c715cf6417824128915b7611f838b2e6d5b26b6e96c88edf20b43b78438ae77599c321963cae73190c36756af848e08fc5dc4c59ad5e316255fc591157d5cde4188438ade71824ada56afade60e2cb57407d80fa069ab9ac8310d99533ea679445a88a1b2ab99c23f03415cc6a688862ae5f12448b2572d905e5122b95c56b0ada364ab94c2471066170445d9458ae4f1c8c3c257258e461e1ab91d44d28b95c8661c856b16a15c7eb6e823f04722d62b8ed71d07ba0fa460f571d9b160f6c62a56ed852606f41ff83d2a96b1e4c0d885930afd4d66a9f93592969363e1ec8d8e98b35bb45094c2398b20f741f48c2298b331641ed8d8eaa1b18443af413f90561574a86813ea12712448ad4aeba1263eea476c819102e19c414e8aeb015e08c2470c41f0e760df416e89b911c223b4b8dcfbb2abf08141db54338e1e1dbcaaf53dfa8664f7ab8cc56d21d91dbe4d4876eae2f4cec7b0571580ba09c2b89c16703f14d6e410856b26b55c461c4856b2bb1424e84988daae1f085c2e1570d87be0f84618570b87ce0f846ba5709911625e2b78c82d2de12c2611f823516115c1e1fd83d2ae0b463c1899216ae07091c2e0469f8d3e17cab80c9990f995906206964082070e2408156bf85e65afc1e8562b80ba58aa23ec47d00e5040e415807f294e082c08156ff89224baab7ed33b26d55bee09b852cadf31f2c1f856f787c23072b7ad161092e45b2a3fc80b100651fab79d6af070227dab78c8211b515a0601e9680addf49b493f848f24c15bb6559837f150d5bae1ef8d6cada74e1c47d4aeb81625b4a563c56b0ada2b02508cac715d615a450856e98bce17b436056e7905a10d2b72cc2b1ae20f8c6d44d7387ba3072698c6fb060134a66948d311ae60f7c6164da5905620b46d256e381de01cab70c0590e195b7e28b8554adbb091c11d8241169d5b6e6a08d3d0b1e34eab6cd5710a615b5eb6b8499093e4362b6bd29709364392b6ad2b12526127487056d38ce20a72b68d05127ad5b3e3188482ad8f03bc0c18072aacf175cb634dab9b5630b41f18d729b8f2ee41c58dc6a7af559c9eb56cda5ca4c0424b910aad9705d40b98d5c8ee75a343b94c2587b20f941f38c24ad932eb411a8c2aad8f176436056c58e5239aa9d0c601274134a6b628c1107b634a2b62c3e507b23082b61d2ed09224b62b60c06b090d3366673855b19b14c4617993112d7f087c1b856bd893a422ab5dc25904b62a9cadd8a88a7db0e2c9f656b982da0dd2b5bc1b10425361e3c98d8692ff07244bf56b58b2206c498c56b38ac22e22b58c56116dd5abe4fe838314f955ce3189572ad57119cb5585c0ad5b18a432956ab92525252b54c023090d5a9e11c83e5086952662f185e90d814fb60ba87390ada08fc41683e9135a526447b893913464fb2b1cc1730e7658e2b52c38519095a8eadf88f2abc70dc41b7818304fd5766412814f0b2a578a42fd5d910bd5a86387813ead3f14542aa569d8d2e1f82b4dc7272b41146628c84b90b095a66026816aad2f0bcc1e8569584ae096c1b75405a80a1dbaaf1c2350b7a25744ad888f2706578c0d156938c52193a35dc0370c26172a35bc6bb0d6d5086a1081a0a7170e1411f814f07ca4e2ab48c5152d1f15542a88185090d5a36229844f0aa15a2e12d84530e0a17cab44d36b07355a1e9b583a2ad0b01bc1ba56838f3606dc2bf56818c0609823b9d3250aad1dbe3b987ef0edd382628a936a8b7738242dd5423848205cca1148978f2606c43e8889703c5552e1c5954aacff23741ae563bac760312b1cd6390ed9508ea1185baacfb0bcc234567b830e0dd2b3cc82b0e1e1f562ca953f07d61f52b3bc80310221e0aa05d40b0b7d59d6120823d164159ce4158cea9c134e1470454ada95a0212b38c315218156a610a8588a9f756a46e2856d1bf5031e12094fa812f05cc1c18097018d1b2641486c8acdf15b40ba966e909705cc7dd445788ae212aa0ec83328394b0641592c0acdf119c39c854aa58309049605667905e1702b32c1730345533e41785b8a58355ec2b594cea1db4b0487656638bea0202b2ec045273106260988188acb7206440b881106ea0f141184d978ad215ac6cb56518e760e0c3b854fb905e53ec2e056338e5e58c62308616ac5f04f41184097812e069a3d9c7b312cd58ae3138478ac5300dc2e5849700b2184ab12c18706e5459e8bc9091092e459ab11c5692b114bc688b92db09224bc29a4c97b130a4d3c456934904c1040e12285670b824ca4081446f8c4e11baafec23907d226b24a4c94911e957d601e87df2c85471e01e87df018546e68dc8497238d57960a7819ea0d341a48508313218506a69bd84b4834b06a40ff81a4abc708140f155d991ba3eea449c8251125571e0368280ab8b2dd4659837f1925526611f9498ab834cec1ba54879056521aaddc1c907a955be038827ea6af1cec9ab9414a1ef20b411f956ea1db))))) (q (q (q (ReplayFast.packedGroup 6 0x109c21482fd0672594c7f686e72fa93a7e213842906620bf2726c6ed1fd92c061a68f56934308fc1218b00927b1a443f148d58cc21a2230dc5af0b625faa288c8d50a22134c7ef45118c361444726461b8c12011430d808d04c222ac484845d091e3b5a30dc8d50b5616c4089861a91b33d0429648d591aa3f7c46c84c52045236646a8fdf11b2180c268906c91b33a7c46a8fdf007a098445588a710ea4e4c04f85ab0b62030407e84d10a06596483648d59d3e00f4304893c88b7545422d47cf855a1362288c6090a2256d230dc6e30a0514462d785b1093a124404697eb20050d6e37585108413182424d95b483ff17f42e594d31ed506ce5ba8bfb029e320a0bbc37d05ba1cec3ca88210e1e236446a89a1135e0cb4ac8876b0f9e17dc0bb88e926960edc10481b311c21b1430d804104c222ac4528889109a054c2b6864682ef1c3c3ca882105ba0df446c89af0f9e1f4439d89a10ed617dc46a832d2b220104aaf81ff135a23741ad884b1f761884107817711c21b14b848b7304a62da2b84c5950ace054cb84864683ff0df416e81fe91b32364472971aaff71d242a857f98e4a1c6c2f957eb8c5a120a0e3c1c72fd55fdebb685988cdb5f94336858aafeb0e5c72944c1afca17cc260858aa79356c4020812327915fce1c9896aafe31bdc37c8f74afdf07243d683d0936f26dc47e8436afdb4cfcbe2466d88a2184433657eb838600ba687c2cf1a1d5fa6bf2851d2fce17ca28ec51d0e9a5a3abf3c4bd0b0919361c1864ca9270724a4957e58f4a1ea42f9574b8c0e1f24193974aafc718149d957d18c0a5f42bf0c8ad2d015f7e315874d0be55f76167956e800716a42d28002928b22b44a2466d8cda17cabedc03d131d5f662d485a50152199c25b4e1f8646387abddd7c92f765f32bebc83d2f415f563b295d485530aa4b0757d3855a3e9a001c911121a247c48084b100061172be2c5a90b4a5f12be8c45d28725f3e37585a50b4e142a765c5a50b4e1bacbe68ecb0a155f362d285a32f995f2e2d285a70dd65f2c22f57cd8f8a165abe5d4390a155f262d485a50cbe12bab07c5a90b4e583abe3c9430ae15f1604f84b0af87076cbdf8ecb0b315f060ed8598af7f16942d381250a195ef625897bba6862532bdcc05908e55ede9a780a5052206cc42344b58cbe12d2bd9d32d2a8950763e385ff0d053ae61a68eb904b9480e123941c90bf048408f812310bd47ee214874b103919362b6935680e301c4bd94415882a1fa2325c64d0c9617ca854d1fb2406125c85457b5962601fc5b157b38c72121abd8c7510aad5ace2b696b2abab181caea57afa17a42ec24690b89bbf370c2338dde988b119c62257ad8e021bf440e57ab8c5e0a0237ac6f70dea207228cc7a50a315ea60af816501e150fe0ae816301e13e6e075943e9f2f3e6c7cb8230ae6320ccb9857a790625cc61239730af4b1d1c3a285f2a82b10e410588f7111e550a34fc24306fe5424a0a46918d221a7a203c8410732101aacdc2432b3550ee12180e710621aaca1d57a38e96061cb12855506ea0e5499d57a18e921e0a9afd00526be3fcaacdd59b0211101e2038e52aa8708f4aa1489191225cdabcfc82f2b115e7641a87e08ed320a4ac4895d12be268c4c687692f371fe436757998716218abcbc7490aad1486290858c81170de4a95408981160004044579589065b3c31a881cae7356f4b9c4d018d561ab468056ffa5ae5bfc88857938c86320abc8c25705955e3e1219756a97f52fc1ba49358a6e24d4297578d89fe0b62035c06b09095e2e3569290aa5b090c21b55018c861ab4a80952cae7336641ec8d7ea6cb090c4188eb7086d4a464149738a1bf4a44955849d21bd0546020826326ca0542b54c5e72d515e263559756aa0354043675787882e2bae35187e883ff07fc0fe8aeaaabf23dc47988dd11ca557c1ae57858ffe20243c356fdadfa11a2b9dc8292e755e0e0c3905126d655bcae057818eae0e82bbfc72d0fd15df6391977b88261fa2bbcc7211cc95346416824710c6159ca68571d8c9a192c9be548191a602320adc831290210ca0aac15b000a0552b27c62d0ca53c7602b8f1d04b94bae417964e9b434c1c24b92ea9adf0f745f64c29985235bc1f18da0abff2fbcaff8cb698af0f7462b56e5ae3a5b92628cdf51bfa164c628577799d2164c5fc531582724c52b8fc67b2e3d5bc641596f0961308f4584569f8e9a5a7a6d2c8291b49212e1c1884aa92b1ac4a4a451f8e9a147a82bc03920ad5dd601b878cac4b1d54b12556f8c7255baa76c40329d92bfe2d48afe8a7f169429f5521aa4a5482429c17310a55cfeb9f96669e3313a478c542184825082bb9c6292ee3183c32946c18c521b02bb7c21f0b115db64a78904aed7076c0ac80bf801e02faba2d7432e8918ce319827caed30a4cb8353f78cce4fdc4d55447905e511c36657679952330c1c08c8caecb32a4661838b16d55d46ba89736aec7104c4058803170d5d861799408aebf05a4028564dac9a32cabaec65f0cc247a2badcca9123632fa309c5fd092e016430945f5832e17d2bacd0b3276e423ab6bc63109d21b02b6ad6d72da95d5eba8945caeab4224247908eaea7127424892f2a80708fca015751a89a5cd2b16c0a92c594ebe02e93ae95af283c56b855f15d1528673894a11e4117d601b85f50105) (ReplayFast.packedGroup 6 0x3e5c19f905f0dda263c30395ec888b111401e82a11d29111621584272c6a4064151844520b11ed604f8ea4888b0b8c7d983072cc24132171c0a70436088c114822d05c60cec7cb834d0682417c303800d00220c1c12f88a3119a311c097841b8a4e40d2171c2ad05563a5476e8041060e10ac2129059274e180c45588a710ea4e4c14f8f3b013a4e44a7e80c0801b003482c82ad1f660b8c7b3830d1c9d0c3e1568fb285c7109c21482e320be0c3c183832b2a663b72187d5fb05c611542138429061e54cc299430fabf640d4171905f0dd601140069059100e205418796530662178c3c395d5281a3c2a187d5fb05c6115429942e388aa028c304842708521c2479c86fb1dba0bfc74783370f6a3eca006c42708521f0482f800d1ece1bec17f82e1860e393a006c00d016e0c3c79d860108aa011473082e104ca22a447782e3039a07bc7d9904d07525be2171c30f1e76180402282e104ca229c9c9800d016e115473087c120be23543d882e31f660ea445842e3884e10944e042e1801a02dc22a8e610f82417c114822d0436088c136c30927863e5a006c30f1e7619843008445014e3a5401f809d001a0734af7886d10ea4d3c45595e920ca09b4132400d861e3cec74a88c11f66027401f86610f82417c30084451c16029c1148427045a106c10d8223084a269c9a795e920ca0ebc1d882b904da4e9ca3488ab0f6221d420c80c5067a3e5c1a6800c84db0b8c17088a104da211a4d3c427084a228c4bd826511aa0c1c3d88418918357ac186934f11464e9a187c045053e3ecc21584272c6a40643e0905f0c020c3c1508e95013e197c18693a728d222ac43a80c507c622c62948ed320690c3e14f8fb30856109cb1a901908aa3b7418788b1016e3982458c6011d2a027c0ec80c510ea58123e0c4270852393c183832b062a3b74a998f668f7b0b7490b46838b5e537a28dc1c30a36161a100c3fb1f55042e30493b2820b0414100810a8ccb20a447b88f913462634bcd87708cc710840b988988ca3087c1e845d3904e06c42c98ea08b9b039ca218e928b0316fca828580885f0f6ca2f81af2aa90fc63fa83b687df1e8c45e43eda88a50a20bbc3e102ed0e3e42097f4871b0e4cb1243518e46153a1a7c39706531d2c3c543058ad21702176c6ad105e58f4bcf42eb834a08fca844189831208c2145c259056509be30485fd24c909a601e82652bce02f20ebc5e10bb219420e9c2592f21064e828956f2c490546214817f2c5e049e3a5837080bf53dc0f8405b916209ba006c03d04ba228c9a79065056e198430188a72726233499688ad2bea4e4411b882300be09c4006805b2046227a02fc5cd0c4a0bbc4b681270425004621284290836029c7038f4f060e075c7d2829f05560ab420884131e5239fc7f3965f007a19849d393b7114622ac15c934f119a0a440a88fed00be00447c3833b1d8e048c623835504d2215c50c8a4314ca074c21887bd2d45004633093a711464d3c14888a7272622a447188ab10ea23349db82b70572180c01e801080bf05447f681d71f4a0aac73f8f4f060e0ab47f393a71146180c14f8f290cc200f4b2f80a7084e10a47ab814120da3f3c22586eb1e3a017a008c661075e0ec4376834d05de0044005812710ba0a2c0c98239046a0e320c9c0bd0486305a0a8c1d71f4a0a7c79482ad1fce19841558e7f2cbe3d3c18393a711464d3c14888a7272622a447188cd014e4edc15b82b90c0600f42098e07083610a4212833706820cf47ab8ec71f0e0ebc1d88123069a0bbc2e986ef108e016c14581d303260542145c21311f625b41458d5b28ba1a0a145c82710420e3a0ebcf4f060e029c213842b03ae3ca4b1a82a305423f247f38e7f0cbe180c9d3965f007a51a445587b10f8e21d47f68fdf018a3b1c0e683e3067e0ce44d38b011f0d075e7a78307084e10a40eb83a91eae05040518fcf007a0a2c7f68e6d1e723e1c763825d115622244608fd48517075c1d48f57014600f4214842702823f3c7a78307131e22ac44483291d8e0cc409a8f871dae3f520ebcf4f084e10a41758f570282028c7e7803d03ae0cc473686631d8e3fb445588890651075e214842705d63d5c0a08fcf0896028c01e965f1e9e0c1c0538e0708363e1c12e88a3115622a49a7887511de0a2c14882b9056e1994176826906a20d3c42b809b023a0c1437d8fed07da075c109896d085e1f041f743ed87e202f41f687c104864eb2176c42708523222175cf4f060e029c17582ed1f0e0d3412f85c71e8d0bb61758f4f08561094176897b0cc600f401b8e7f1cc238bc1578111067e3f9c16c8fed0cc21b0ca0e46639e9e0c1c214842504ca263cb2b96071fd90bb67a78307119a198c2e385d104ca001417842eb9e9e0c1c05388a3119a0bac1768f8685d70d3475c800505d50bb645182ed0cc723349a78f4f060e4f641488e61001e0cfc72682f085db228c4668f4f060e029c2e886630cca19841768355084a109c64c8fe71c0e106ca6986dd1945534e41886589e9f3d3ca698313062a0c247638fed27863e1aa69cf4f014e10a4ae68f87069a31ca7a7c427085210947ab9645014654cc17f803d1d8e1b9c1958f4f2ba941b608e84270852050417e83351f9e049476350238dde4eb25f6c42717d9400e27395129fbf00ec0ec80c49e83180c70796809daf)) (q (ReplayFast.packedGroup 6 0x4d6a201c025156e417c554853d035606c40db8a211516100cad6453f8a7a0094a838ab68a7b291416c8025156e1a5c41b89dd20be1f0427e8aa9016e2ab41228a9f206a037451081b10b2216ec1eb87e70fd21e8c3968a8b07be29ba18ec0e503fb0914083402583fa14fc55680251442163c82641fd83fa19ec29f8aad104a291453387c1016e0c742de89dc863b00940688a2083fb14fc5568825004a28847ef8a4514ce108c9db8fcf1552163c473905315663fb4552831d0f9a26d445788f10b7e16e40fe853d0afd0c765228a6708463f7c29f8aad276e00945108fcf1552163c473905315663fb4552844d08a61c2429a814502ce27f4537824120ee0c74a3c48e7904a168c226845312ce26bc3e687090a5916f60728547848a55342df453f948a299c29f8ae709fa27f455888230a8e19ec27f89dd2b86264443f94ab153d151e0128a2101ba1f0229fc9fd047a14fa012c5bd155a009411b853f89fe2772012caff146a2acc4108fdf276e2914533842320a616f455693af12de239c9a582db137206bc573845108a622640b69333154a05f453e853f15521614404802506e914fe5228a67084628d4559905310423f7c9db85bd155a4ebc4dc8aff035e2b9c44c9333154a25b4478844f0b2615fc29f854725c94ebe2d493ae95ff2bfc11a89fc95ff4f647ef845308a22a2ca498aa90b2606c451a8ab31042414c5228a6708464edc2d2896d11e215fca37892b13722b9c44c933315fe2a92999c16d26654f662de8aad275f13cc5514fdf88a2114c3ca8fde8b7b4edc51a8ab31042414c5228a670846114422985a3047616549d785bd12b222bc4b695bf1fbd4ede5228a670d5a1ac455884f515454ebe2b589fc95cf291453380e501d6277427b8aa2946b07348364a2994522b9c51a535b889a114406984d88f83113422884d88c8b1f0432253358cbe4eba568c245288d2b2e2b5855f15a23fb45655333889e114c2a953098abe5292961c2150885408e2f785dd089a114c29790230a59462e122972c881f092c20793e8948b0b345224ae795ce2bc28c3c40d0fd141b6016844d003a114c297852d0e4e05aa573c59115cd417e228845320514166355972c95bf54fc449948c912f2b7c54983e3112d28a651485930b2a2b7a514ca2d0b1e28a2829c44f08a61cec39c8a7d1ec22a92826cfcf155140d62b489fca047059c39850198ace5cea7f6c7492d193f9e1f195b29fbf2a2c3c9949315513f5610f821703e93f3e0df95249f93125c9614fb3ab16526ca6c47eb81f21faa7d2c2f3024d3e1e120935b2afe212a695c3e90669309619a8c251a553d9e1ca967c9eaf3d5c2b6856717193d5e69e856b17093d3e1ff941a9e8f08ec2c8940a9e770f74ad94f298b2a08eca3c4ed798c23b5c6554f1d8c6a1d24b064f0b8932004276ecc61292a32aa76bc92929293b4e1c2837b191519a6334866b10393b1e2b58173070655b275cc38918ed3a961f597109d2b46fc18a918a9d1f0c8418c92b49cff1a8434985f29cdb32d465283dd19dd36ae20881f89b1b0cfc1d24c57906a1e2a610cdab18ae30841f48d8c98af0f6c62b4e618302306a726c7492dbd392e40888030f1538be9849304869f21041a74e0b90021552703cceb0712320a5d0cbb107c22e826bbc3eb1aed362e2f084c29ab732c41c08c90988f58b499c89aa98371d242aa4aff88462bfca4a4c09847616442df4c018eaa59ea45fc8bf2bd12fb60ce900e9603015cb0b450980b2112c48688470a125782532c4e71e9927062738070934f5f1c48948ef8bc6176c32748c18dc6195a458c4e7090d1f0618a83270656461a322c64506260c949164645a35a0c348c644e381ce08e420e85a92e6e592447d96b711f2263447d892b10fe20c4121957d0d56039c2fb84e3020e197c05c8689266a12d2222d45b0209106e0b9965510950c3e1bf975085c71a2499993ca83cb06bc1f181e484db5c5c234400d801a3ecc20d830f20b2111479d809d04da00f43e088ab10ea02f407e88a5109a180c17180a7045208b410d8223085210ac21282d90d861b8c82986210c8a1d5c1ce8b7f1f2d1f06187968120b11116006829f1f650c3e006830e84db00347d9826d055a4162136c00d1f6609b420dc2ab1d2909b6301880f05c61094213800d1f66073420c88070cf61f8420d904d0f6208a4116821b044610a40ed94691dba54cc1368f668837109c21586610cbe3cecb1a9018801b086c11183d7001a3b740fa841b03ba413220dc44508360f5c171880f084e201c10d842b084a300460585c30fce303c33d8699048e20cc69486ad2891111600683251db9106e0068edd07ae0b8c213821b0446109482681f503ba0cd66048c252e1a306a006c00d002214ac00680110836417c21382e3085254cc7b3830d0f824132171c30705c63d9cafd9035209a0cd47d984451dba0ce482f87c1ae96181c725899c888b0b8c7b395fb206a413419a8fb303ba0494183804102b2221c45495b0866b0b8c7b395fb066e0cd429842e38f82413410d82e31f66111479d83a904463b740fa81dd17d91f0600680110a561f0401b8145209a086c40385c305c63ecc2228f3b07520b6c4078427084a417c1a287e50f920ddc6bb8d8b174a20cc17547c1a09a086c1718fb3088a3cec1d48307014e08a411682231d72) (q (ReplayFast.packedGroup 6 0x13fc51bc4fd05b1174e12d8259079a06f400d85d314820fa450b45d38036096c12c83cd037a0f3c3c78a451482295450b82390b26174c2ee94b280370b4c00d485d842e110a2f6c0dd0123092ca78401b85aa006c52b81d304b2274c52d8a63048a1ab40488a3f0bda285c12588431d6a1774a2348438b1e29540df8baa8bdb1e5412c83e30b2a06bc80f94550bbb19ec05b82b28123272c0e9825b04b2177443e953f142d006e53180230036210c04885ec90870b542efc5df0bce194a2f6c2d514b6208c4e98a371086109412c85ed142e2174159867b03a6296c35684d109e61b345238a4d1322281c561c92b2929217611b81d30d5a039405b810710f2249c26984f3148e293450384e48bdb296c4118ac3147e1e5406e85ec8be30a2442e45ed9586074c52d86ad0b56108c15a85f10bda096491782b314aa1ebc33d85a509e65ba432c8733103928de4b5837705aa28dc6958a3b2fe628f452f8a5b1046274c4f68a470ada3dbc9ab4d2b84b609641f083eb147e177450b4a3798b228ec1f5959d142d074e51b82cf03a5316612d839918b12b6639397d6882b15044f041d3882a28dc56c81d30a0510561688a3686ab1cb420a435387620d4c1aa93ac95df105c5774c598e4e0d12612c0e72b352bfe51583db15212bc64ed89d907b627420e9c4ff146e0b340e94ae78c86513a34fc2432e6d074e51b84fd03a62b9c2e1825b04ae096410b8219297d074e0e98a5b13a6290452389ed14be28f4418856d0d3d074e2ef85e70ca6563c10c81d31c9659dc576c72707352b9e12d825704b220044018375044e0b2a571d59d07492b6e121978895b303e435f81d295ab0c4c0f0428b81ba1a6c1454acda5760c549134acb84b6096420094089593164c5254ac384b609641ff89ae957f1a8c15943f187e20d72522c1c914892af612d825907fa502255bc80910020fcc96183d0926f119c493893709ca1fe4ab4496992d25632559c76d028a560a558cdc91872164c6df4aad8c4217f43244aa38e8e18ea54ccd3d123634b2025c04b01212a4e413961908652a2e2ca891a950f0a7c1ea464b803a1e9c3d5864a95072afc5604a7d943a2a442c88a8e94eb286c539859114e129a61f18d34948b096c12c87ad07a928b636e82b294533b9c2184a259062591a503ca0721b2125c94b4a078922123c8724891847e22445034a138c0a1172506c82f2b4d282624b925e940b432424790d29407124424e926e940313c428149f9906a5c9a4fbc0e71bd127ce24e920693e321042058e5292d34ca44b148e9883a06c476648e78e960dca46fc82501ca5ad246dc8090fc9115e22b80868c9b20a4321864c91af08fcb9b43818702218a44bd0ef21f2123c889479b892e152a2f7c8292a0117ae8be8315230517761fb89ae8b730914a1744538b2a4fea228c6ad2031113e35896aa889b0f8ca07432d879a0f3c10a87ff088500b606e8daa804b5c044ad401d8b7200b4226801d089e114422980251ec25a342a98fed1002202410b85c30b0a2a2c296852f028a0cb40b583070e5a0d0419f8a2911ce5284931432d88a61134012852f1fda059c81180251fda113c2298f610bde00b422683010a5a53b4384832d06ee103c5bf432d8bba113c22980250aa6085cb4688010b862044228822709e2280c404858502da1ccc7f68f610bd6284c5438ae3190a2a6412081b705ba0d7446f88db270e235c534832d07b229122f5c5dd089e114c0128553042e5a3440085c31022114411384f1140616a4404858502da1ccc7b0856b105627dc50489f313f210843cd82dd1f76236c46e88d712d20cb435883d9148a27c22eec44f08a600942a982172d1a20042e1816d10123fb47b0802d089a00745068aed15060e0c296852f0e12051445c85dd15e21cb40b58a7529da2a4c16e8fbb11b6235c19683d70fce0abc98d45dd88a61134012844f0aa6085cb4688010b8628347f68aed0a5a3d8429788b9028a1c2422888090b0a087c2f785dd0f6220848118a290e6228b41a0823507a2225a2f2d67f11d100965518a0115aa0094a39959d204500965518a0115aa094c01285eb0bca17742f78a05005a113400e845108a62894296852f20da05ac56c872d067e0d0419c838b15b60fa49279253242e49644fe9254940329f48368a010aca158c5644a01942615845004a7d955a29f4a399022955b5674506856315852a8e55185ef0bba17ac2f2855b0ad22812551caa31579280e5668acb14052aa61f485d2919f1bcc4674aa587d252a253eca7d15d92a8e2af8a00953f20c43674a8b9fda2a2c2b4856d15d92a2e7f68a0d0ace284a53ec565141929be480810a91cf0ddc4734a67847206c40f14a4b8f26209c3e84a35aaa64d2a510c225103927f602286091e2e38ea4eec74b06dd233e09783a905e2233c9e549b5a68624049d949af837a0f324b7c3191c9d239e2218c588f9b21b49a1817a8f8334ac6124651a6e216122dec8252d6916e62de81190b7116f69fa85b88b7700dc3018e0f04c116e62ee844d0bca113c525932f21d914fe9968ee48a7b0bcc1b7836d10121942280c8352e49100e3139714804b2914227845314ce108c0128ab70a7a14fc5568a9f206a16e4510823b15ce4edc27b905f080614045518aa91562164441796ab26322a940b685528b73009455b853d0d46) (ReplayFast.packedGroup 6 0x74a1f4abf803a525a35bc01d0d6d2aae00e8f36953f0074ad74a97803a567a548c01d2ab12a1600e93da8193007406446b3803a1aca540c01d276929f600e937c94f700749914a75803a4c92017c01d005d17ce00e85f287e323dc47988dd11ca0fc2539d5d51e760cac75e4a6b82ea20cc98449c5803a4d7433a97f890e727143e2887310ee261c4c287170ba20c4252ac0071596105c50e4a5180823cea51ec00713ae10144ed4a3188760e6a510c223144128ae1f48ac893a71ab454f47c1885a1f0222cc03f08b10c1612083048a3b178c28e49cd8f421f821d8c745076127263a683b0938f0e547d249a190665c0a45ec5fd099d148612389a08387070c29047d587fa5d82357c1351d3d03c600e82b503a603c22eec03b2ed5133611d940a889f00f4afc43b78ab6113a1dac3eb2bb10ec62f19690875f20943ea40c78ad2031a1d5c6ab018d0e06301934886af1084a6042e787b25c32145c37f21ed03a61c495968037163ca374007800e03a4068801b04b22afa074c0e90516001a144c2d5074503a60e98007056a006c144824b10765382003c1d3056a001c17380e905b1001e00d9507000d0b9e27e80068513074c135c2b505b103a600d94c5000f295c1738fbb0b460a2416980e904d6001c45e825b04b2006ca0481d308462a5451789e707560ea41ef80e514ee3164579841b141d0b9e14482d304b2074c1da82b3016e0b9c75a89d285cf0a2412c800704b6006ca0496410fd21e8453e872d14ea0f7c50b42898512001c50f825b04b2006ca048a8907be29b415dc6a32efd0a2612c801b157e096c12c801b2812001c57f80e904d6074c14483db07ca2a5453586ad01aa2bc415785dd07025df454b4289822e001c12d82590036502450e83d91436074c0748a2f0d5a2bfc1358af1055e17741c0977d146103a6003825b04b2006ca048fcf01d2285a135c01b04d60aec14482d50d322e2c53d42bb84d6001c12d8259003650245488a2b15022aac1ef82bb14e50a26135800704b6096400d9409142e0a2454a8a85155e0f7c53b82bb87263a82144cdab000e22f412d8259003650241698a3d04b6095c60089d3105e074c21180e5147e29444f683ab27c509ae50b82590036001c12d940901d30f6c51f40079d9a28f412d82590036502451f8a571f76168c45e801b0f62074c211825b04ae0a2413591cd075e0b9c16e80e90d5a1abc15d835728b223ec1098173141e1a648ed86030d1221244c280072ba10d5e52d825700361ec416a8699139a3fb48ed40e984b6095c13591cd05ba22f41d883af03a60a2452b8fbb0b46108c07483b7057e23241ab82131ede05cc16a89fa86af2324463821306ae1ff21dbc01b0d46095c0e988bd01d6006c3d882590566476c301868912f626149a188ad2c5a39c48ec84cd23ad03a612d825704d6473417388bd07620ebc0e982870512295c2d184231066516415b88fb11e60394074889512ce1d041da91db0c06295c7dd88bd00361ec442489c713910ed6351801a856f51649cb82be84d722f40e9828914ae3eec2d1801b0f62108c12d82b9056e09ac7ef8a55148220cca2c88f3076e06bc1da86a31392259c915873f1fdb180c42443b7a8b223cc47281d304d6006c1db87990d46096c00d87b12456180c4e5884894ab074c7dd801b084620ec16a8a1714b606bc52a817313d93f7e0e982b70572168c21183af05ba0d4c4198f6f1f9f0b545204fbb848e091411d8a1f05a627427b7c833105620bc5578af318b229da7b0c74b2ef1271e12b825b239a006c3d882590d460acc8ed80b701aa198430181e1138e1a2409180412726213a766cecd00361a8c5c5c01b03a60ad412d85e729ca1fa4af1872d17153c5e35697569d9b096c12b8c0104b2006ca0481d308460b4c16a8a3f142e295c52d8a5113da274c0d7882f01ca4f8a750c01b04b63a8256ac5a303a6108c12d82571066516447d88f304263b344b34a55905e168c42d8213131223ac36683b70cf61e3c3f348bd95aa0b5456a801b03a6285c52b8a5b05a61ab441789d3277a23249c688af131230243668a550cf61e8445e4ad595aa2aac6d5801b03a6096416b869913b60acc05b8fb309ea2a8256acf1704b6096400d940903a62b541ed8a2b1b560b5c34c8af1056602dc7d984f514452b5678b8a57048e516447d889515aa36aa79dc3152bad36ae6d5801a95ab096412d91df00361ec43618699056647e405b86030d0e26144568a1704be06bc56a4f1784b6096400d9409147d36ae3518daa9d431cb41a24de98d5a20bca7c93bc944f289c2ca8de8944f289c2c78a2a9bd3164c56e4d2b8b2655022eec8f9131a23ec43f81d304b25cd42ee936e90871e3c3c987952d75174e1ec85d28f7b23cc9c688fb0846039412189b306b2084a2f8c8272a5a4c844e843b9876e17c41dc45d386f21ef200dc5d30036074c6958a4114c628fc75082d71b561e5452d867b2802298c00d8a411bd2295c4218247296534ae2e981d3056a006c16c828b003641c45208a63147e285c69584fd0b2a295a772c11705653b3639996b89d43298c1ee8a3e9c7706fcad6484383a60ad450b8a571086092414582d89bd3006c27e81d3056a5e326d5c1d3056a09649a882b29a574c8447a8999104e06bc12c8f3b0bba3a822e9c5d314c50b8e33382e29757)))) (q (q (ReplayFast.packedGroup 6 0x74612280e510fe041c084882f115e16fcbcf85a30846514c749809f092a17c42a1821303a216744a69343096a582c6f445f181ca1ab42f88989271a4ef415f960b269a1e222f8c6ad2b861b3c25a934d2bc11056054800713d2105420689da882b02a44f489df019e074c00986ad000e0f5ca549459048e5d5c47d88f311f224ac9c6898d29ba53644e985f70dd227442c8826bac164d0c99e40a98026033c41785a303a61ab400383d7084602a44ef826b29525ca4a2c82472eae163c3dc88fb11e6278c4b3892b0e66525423285412ac62782135c9db04d6274420a8a3d11262762054c0cf002617c4122882f03a602a49d480e50d5a1b344c8887f021200cc4c4938d1256511c2ca800707ae51ecb9687d30c4902a605486230f7a2a82311c1d301ca02a42ca8fdf0d5a54fc4ac938d057e015c4728245105e22bc0e6867f0b46001c1eb84231f42111c3de884312da188c0d783b88f7b001c1fa840514761ac64498a3e8153074c35680e5105e1894358946303a6039435682450d62232415f93bd0cfa19fc41785a3015224b44408109020e015c4e587bc8153074c07286ad0d62232415f93bd0cfa19fc41785a30846514c74984490152017443784970f7a562c75a88790b1e1ee44b3951b0e7e1cf448a486f83a623249de94530152112474980e50d5a0afc310867d0cfe091441785a3084627dc7ef84930b1e1ee4b05951b12da247439a89728f7b23ac00383d703a6108c01988bf2bde1e54436896d2f6e0ee2358c67d048a22bc43f892b2b260424083803328a6027c7cf4625800e288c2058aa08be3074c00986ad019e039441785a3000e0f5c21194b92f1e56e4a54972928b20adc33f87b911f623cc47c896710fe4e344c6862512c64ef44e98033093e02743ae886e84d7102c00341b5881a0b62067c0cf04a6295a067c01303a61b0c1354013819e17c400981b50d62295c47889b905aa188e00383d715422a245228acb07f62a9c55a8623036220943de49b9800e0f5c0e98833295251649f885950b2223ec05b892b13722a3454d8a8f29ba20dc34c87a1139a12a426c85250b0926e65228acb15c923c600383d7143a295452283f51466287c51394a88f7b52f41958f468d6306d400980cf13a227944ec8415948a278c2c881b1000e0f5c1fa8acb07f6276c4f489d71066480ca5e83231e8d06d600985f1019e001c1eb81d3084610544e889df13ca08ec0d782d50b5203ac4ed972928b252a447d85950b2224ac10989e913c65374a4a85430f4212a40da44158be20b5420a8013148209140e980e5000e0f5c419972928b252a49f888fb11e621fc495938d021200cc50b8a4d0b221f4a20ac0cf14ad06d62c2851313c1004e003840b019e001c1eb81d30026277c4f289db0b521ac4419972928b252a447d88f312565374a4a84a90dd227a42c789e3037e29142c389d90a261054adf4013800e23c44e78aef000e004c20b8ad28027074c00383d710664fc4a2c88fb10fe258c01988f3271a24aca5497290d625374a4a94d91f36027c009857b0fa5004e24a80590892001c1eb945911fa23cc41982450b46074c0728423137215043c489171222004c48f960b036a216c56a87bd031e27d24e7c007082e2ad2478ca5703a6001c1eb882514825ca4a2c94a927e223ec479858f10fe24ac9c68963006629343e9d4dd292a53647cd84952c16249448e886b121e403c2af87888be3033c2f88a2f000e1f4c2058aae8fa72ba456786e915ea001c1eb81d32e525164a5488fb0b1e24ac57094dd037e12a42c3851315ad1ba620b80068be3074c4f380cf15d22b3c00383d70be22bd43748aaf2e52516447d887f1256258ca4a849515891ba620680068be3001c1eb859529522abc20283f514ee224c54a40cfa1ee13f45678a0f019e074c15a8a1b05b1033e1298a7715ea279c517823703a61ac42d489cf000e0f5c2118419155e291441385f115c24fc447d88f311ea1e4c2c980b901762254478892b271a26644b387d10fa6033c98f9471292a3e6c31286e92669283e27e8acf21ee28bc00384010826103454a8a77155e06bc4f38a2f046e074c358800707ae283c1c28a291e1223ec43f892b270e258ca4a817502e601fc48a4a1b880a001a311c1d30d6216a450d823714f2001c1eb8423083229b41d38a45104e4c8453888fb11e623d43c9859326e623c4495938d12ce26643e885ff28e25254a6c86230dd2539a87bc007082e104420581d309fa283c4f38af514ee2abc0728827070a566c03f8ac4a0db06fc8364f1180de3c4283bc1c90f5a0fecb4b50718492034c57f81f2a0db0924a16505f86064c4a829c96511fa5e62826c26727de18bca40472b81ee00ba348c20b034d0ff61fe869105361cac2f950358b1e32f2555caab2b45408e0d89437129257f2555d7790e424ec45558e6a9fdb06c411d85809fbf0914a18474d8aa241443a683009f9f000400581569f770b44b1a4fa58bce18bc3168073005d0f0e1e184189edf09b403896249e6f170c10b95489d9b08f403f939d252139fe20b81f8922b2454201401d803a39fa348c01d0d213a8600e97f88cdb00743364e9f803a5fa249ec01d1279130600e84c09b570074bf24c59803a5f7a0e3c01d038d017e00e805e97170074bd44aff803a53da579c01d2e392bc600e97a49593) (ReplayFast.packedGroup 6 0x19de268835a8ac316b42d787332ae21d3476d44ab9c8615dc71f42838a622e447708e9903b60a0a1adc08f0b5e16c4255835b2fd6404a1adc4ab0d02201440687e1011e181c4ec89db0c363b4480685270f8a3fec7ff86eb0ac21c444ca8997268624bc9c986771fee15dc25a800f06b519de33b8ea71e5d276e2d785b12fd63f1a4ecc4ab011e16bc2d889d90f8a5fac80649d98c0e5974483898708aa12ac04789cb0a5a16bc2d88b912fd63d7a4e5c607062a5d32255c68113ae27644ed84470a5a1ac42828b910dce272c3138f1f1e0e3be402283150955272e30389cb2cba3fac7ad83150e2e2654450865f0cc2277e7e686771e59272e3038901120e22844c38717062a09c432f8661139619dc79349db8d02275c2238f2520fe3fc4313971f2cba240435886e713b5276634089df13b23bc24efc6810f8a3bbc4ecc68113ae111c35886e713b25c7c3e28f251fe2189cb2e890113b7228432f86611b75276634089d70d621b9c29685050b5616bc83f8feb20ba09c43e48045091a0c547df938f067650624ebc9d71dde149c823905d0a762764262902c93af180c402880d0fc2275c77890630a4e412c29d89d90aee131481949d98b5616bc2d68db71bce15a45e549d7888e16b42d887c5139e3c5477086270a4e40dc37589d71bbe210c33b93eb1e79275e2d785ad1bd627462628842939f16ac2d789cf12e737c44b98bd2939f16ac4e18dc90abe2efa4e1c5ab0b62156c2338de492fb15842d585af1b9a37cc2ad8dfe8ac316bc2b085670aba36f22b0c5ab0b5e37c42b08dc88d031a04301860720fd1a060a2868110be2e443998b911f06048c020826511562224831815702b2065c0ed8e5f1d5e035404a485f828a14c2340c1450d021414298468186560104047885f0f8a25f44e187190ba21d5c32b86c30d0257444c249cb8b5e16b47b19571202d25f619580412ba5217e0208145208e09c45c886ed14e617763ab88c084e316bc2d68f7b2ae2411a047c08d0bfa023c13885dd055633c42698fa88bbb13541eb897d09a617746788ff08bbb0c9c7018feb04be22a4453898727261c5c2e8939e84e302342fe8271100a16ac2d788130f064f5c831427186ee20142d585af102609c43c193d71d3116860a2832b0082098c45489870a622e4473a96011d3109c604682b10b5616bc10e82250b4205e40ed803d028a0cac0f9875b04c6002c0918121114622ac454932d111221d44c38ef704e205542ee842301ca08f41ab885f1892592c38c49b9961e2c2c2c78b0c9307190c5fe46258c4a30f24bec7c91f8125ee2fd948892e7157c2b48dbc92c73ac47ff492d853e0b2a48acf971c92065477048f1aae23e4a475c04129a9236630294172cb9232e26b905c8507418c7b486070082048c376828283a308fc0e848819eca14ec7af486f8f8a1f247df485d901a20145c347bd8f7a418a424cfb5064e418a421d01d0aee40da3e9c71d0be51ef618a8f688f2f0c4c7b4474d8656412a399c7331de20c5475e473386560c4c7c146e983ba3ec2358c8d90a6d02a60548d4e8d2b2e447ad468d8e424ff2333c3892865196641294a68c4b35cc6134623a6f22d341ee8b4e8be30e4c55b96bf06e21ffc42e457f8d1a1a542f9457d8d465df22bdc5ad2ec61c8c41a87a10fc220742a1c68f0d3a2bc22a0d56f20a114266d7855f176512b633387cd0f6912ae30287c51c1a117a20dc74d0302154a20ac1fb292502a660785931a91004e00380a91476104450b841314c61014520932111f622bc009953f09e6295a1acc32b23090d4e43695ee856f1d243c341d182ea4f120dac1b11a5502a600984f50152298c00981d3056a0b6400384f308160fd452b86b1142d041e0728fde819f164c81140a983a60ad40da80068027001c1eb81d30846004c35680cf0b4620bc054841501ca091408381d12f1e56e4b949459056e23ec47988f910fe4e344c68963277a274c01980570cc217dc310849f0d1225ec4c1897d269e4cb44348875109a57a47bb80872bde19240d783530835041e12280e5105e168c356892d124e232c440895913124ef415f8109020e5e7cae186cf00ae00cc33085f7093e1a244bd8983269e4cb443488752bd23ddc04395ef035e198a0e8c013015210542f880cf048a074c41785a30d5a514c74981d106b2511cb96857b0afa188a1acc1d30c4a12ac256844901ca0d64a148fdf1d6a388c4ac803300b217dc30f89470d1221244bd87972f6e14242bf435983a6189412285910af615f41ac958b0a864c9c4af966686b3112412281d301ca20bc2d186ad000e0f5c211835905da599c4fb85f712b200cc02c938d11ca259c45f83b9057d0d66232882f0b46074c356842304b6095c32c86cf26a626444c487330a824e1c9c6816d06b20afa32cc5f70c3e124c98e897b130625f44868875109a57bc32480010aba11da312c4ad048a039441786ad277a3ecc464938d115e21fc4c48c090212570c36780330bee59a2311c46503a61ab4211825b04ae230c366865913221ccc2a0938702da0d661ac83750aae29fa2a1c24503a6039441785a30d5a108cac5889b10f253cc2a1938d12ce0afc1ac891483a3105400980a90be2514c06781d3105e1ab40e888c913224ef4ae186cf0bee09aa2f8c5f1000d07460e9800703a217c6569840d1541)) (q (ReplayFast.packedGroup 6 0x4f5cad185ad173e07cc40287870e4e2e6418f83091d7a0eaeab884d30a5d07d6018861b1ffe3c540fa8ee108de0c7c255905d0db618f401188050b56204c2d886570f0e1c9c5cc8c8118f60eac64144ab9dc20c7c02085af0b5a180cba088a3265a100c1a68f692ae240dc092875b03b6077474c82ab1f69122e16b809488df008c115881300620dccad1865705aa26c20fac1450062186c7ff8023102608ac1b9880503ea1e1c83183210c0e380c7ec89d706af1b6c32b41918a5214ac45c81908507008c117822b043a08947cb81f58a5622e40bc41cf9172050e011881304560dcc0c88fc702863d7a0c8c5af091a3c1c7ad8fd3069a0c2429d8d1c82f33f647b481438c120c2470140318c5e00c4997413f96d60e14654404b845e08ac10e8225122900c630681428047008c133804b00620644046412d809205aa047ca870831012e0258023100a16ac2d78813011e0514aed813f039e02343c1817908de07d49eb814502f2008c09f880d100a1ef44248e99025a07bc3f0835a83eb203440285ab0b5e16b464296db1a7234f469d87e50aba164474c81ef1819073e0118191827e18bc99781438bb6183c358413f84ce04fca40408f8096008c047808d0286008c31785ab0b5e16b423086b50ca61d5c3bf85310a0a15840c881cf2db62e642b185691a89073e40688052d3906462988b9120c63b845288f68811f023c0118267100a16ac2d788130c7a234c3c185370a624f5c14185051722418c7248f691396158468b9774811f012c011826703225204298808f0a0a158463c408f80460644047808c832338140a1c537027f18343bf86b4811f008c133863d11a6504c24987bf0a62418c5c884d3065607d2025c02304ae04fc3d8808f0286064423184610d6a02340e7828300ca012c838835b0926418c26887c520b90a0e3d885ab0b5e0874112846f27ae0d6c83181f30f8a232a0e7c13f011e008c3d8819108c21ad404681672bb611bc1ad41918046050c18385af0b62122c2d585ad0a6e1ac40b395db0bb64f5c5cf835b0d6a5c6433b414384ce206c4068805209a52043978654811f008c402872710261e0c317813f028614dc358833b0bb64d0404741438046201439388130f0618bc09f8257101a1184329814306760cc4293808f0e0e15fa0a1c72706ae073c09f8727004620144098783072a50f42688191043a1ec411284950285064672f87c51cb104fe011880d100a204c0c8833d067614dc230813f0fc21a5c1418e65089718bc329428383220cec19e8537100a203409f87e109ae11841978307004616ac2d786b527ae07d604685fd0f7e3da474c812303b61d6a09fc19106760cf429b846108c60cbc1838023027e1ad44be808d20c63da44e5899d115a5dd47f28e48827f064419d833d0a6e087411281cf027e16ac2d785ad06b62e7c4e185691be1073e3ab833b067a14dc18384d30505064610e822510ba112c0e7814503ba07d40c88c3c839f21740e7885d060e059c255802306b6576c7278fd9092a38ca255c167089621741ad819103be273c2698e9888df124c24b8e48889721744e78fb486af16bc2d696d9068d073e4e78ee0832316bc2d88c451895023e4378fc08047008c046808f00bb1dfc4604023811e16dc0e7852500460754249849f00ba2f340c884c51ea9064626884d30aee0d5c758900d03223a221abc225028a08740f985ad1c26076c5ab405d8b5616bc2d685690ac6379c02e8ffb0aee13147fb41d5a06e134426984c520ba3a6480e81918cbe5a049bd817a8047023c0e785b7028a0ddc10e82250b5a008c1998b6b032234ec0a7813f186d064629281450b5616bc10e822513a24f5c390814386b604fe26981f280bb3ac45ad8843032e12aa011c5250082234c2d585af0b5a2d4c01194751ed23d9402e88811ebe36dc6dc87890b223d1448b405d8b5a2d6c7b18577176d008e292846108c60ac438480231d622d6c02e8def032e137c475405d856216ac2d785ad0f2e392442188eb032236fc09f8db680472d4c02085fd11a60ac431e8817102618ec0a18797206e3da402e878d0eb6112c379802311460734450835b0cb61f4a0a1c2b11bde2ab44758971062624347b287331ebd01765a9822b044a05140a180410bfa16ac2d68797206e3ffc3c6875b089601744518a83108e026401741cf8b6e051404788d306ee16bc2d685b112c627642978935172204740108485039e3f646f788d8839f01042fe93a32942240448583130f2e2434996888b1ebe37bc0a9805d080611bc4d28789039e0754075835692c716dc0a285fd0a5e25d45c88e0309321e5a2dbc63d011e1efc29585b7282625d424e849912c639224bad4130b5e16c47ec8fc7093e52c471945b7ade6023c2db87570c7a1efc29585ab0b5e4f5c7ec45b78c7a1efc295817911a616ac2d68aad12ea25dc4848f211d0607bc1ad87210b6e37024eccaad12ee242479082b1028a23ac29783130d2925d604682b10bfa2ab44bb897512124e4c7908fa913b23fac9bf832511d527663e5931d11aa277a4cbc58f17ed2366a3a8f5a8e9b0b2c16c47338a761e22388c0dd2d311a06bf089168cef1ac4373906311b23f621adc5ab0b5a2ac462085910b1e30f2047c6810cee023c1ad860b0d62178c74546ebaae214b2340c5ab0b62140c1ad86db011d) (q (ReplayFast.packedGroup 6 0x422a4eccd332105275e8a18761228d274603890ec939f273c8d9909d092246da4e7c9cf093a123c84c49cfa12e125c8d749c58ea61d3c2f946bd856a074c35e86b91d4259da339c6730505270ea108304937b1ddc3be8282934b127c249908892c711bc5ce48f1833a23c23b3d0c5249e126c92b476392c61d8c95f876525611d8e3b18767256926560088e2b093a3ee24bec49d215d25ee97892c721e6123c87e4977a15225dc4f990aa92ef123c24890b292eb2bc43c248eb940e23ac9474973a2da5af48ad4963a4ba496c3b09256922b06740ca91bc91e306548d248eba53a127486d4115a4ba0cac8c7410d822a043411848d984923d3a469cba905fe05fc42448cb94fa1f8245ec6ab289d222e58195b091033d5c642486f853619e242ecdab0b090976b09825c9093239c1b9862b0c9d211e301860723911f7e01e87df007a4012421c9430add2076a0c8c8490373a8411741a98cbe06a240bc8170ac6156c5ac8bdf07d22eb240bcbf5195a0fa44b948138ab6157c5b5480d824a076401d9043018520161de83c505651f962378300895b00f425647d38daa5ab23dfc67309850c2e346830a8f7b027c0ed803b018a40f40aa43cb87960a72325c4270c960a0a3dbc09f039d1e5e99d86d12ae11e360e384bf01691d6e74a832b0626491a397c2d70cad1c562ca858f186d1c1e870849125351bd62b497308dd7414cac246e998b21dca2f8c2f307e617c236cc5132fcd1ad628995a48d631b6434bc60b2c9d0eee1dd933a8d2b20843fa87b70ed519de304965c81e32a1407882ca8cd301b403482308cb70b4c1d14655ab2a05fc291461b862e53d22dbc0b1046116c611c83852bc916be1188aff056116b63a4878a84bf180c12f402380463c422d5c0231555168601189c48aff008c3344189804606220a8c02302a115860118ef28abb008cbd6453580461bd2288c0232f29137e01191fa89af008c81d44ab80464f1a237c02329b5100e011955c8277008c09d43ab80464eea1adc02327dd0d3601193b08617008c540430980464d72158c02326a904c601181308507008c40e4231804608c2138c0232f5a54c2117caf10f0d08ae01181e726a908960118f11090d08760078005018107d62fd845c83ab0194a3b41cfa74e00f4afb41918ab615a45c441798bc6176c3294157914a2134b35414388760e8a046c0372939012e24a81f480630054a8f40238a22008c409822b00620234a40826706e6012c0e785ab0b5e4f5c141408d839e16ac2d7808d02ae4f5c1909062811b073c0118031011a401c2d585af02864f5c33b41438096073c0ea404b828600c404680230f7e055c0cc81790a622e4429b906300963da4231832302461bb470f8995119a0bbc1a689bc82f3055c018808d29021efc0a18199004616bc2d8804b02f23f641ad897b069a2404996840329623ffa0bcc0310046204c115948104ce0dcc292802300622014409878b0f7e050c0ab8199043a08942d684d3098a07cc74c884303b6313c1c18c1882af00c4011822f045620142d585af043a08944098156828700c4011822f045620142d585af043a0894409814302af1e2c9eb8f968287008c409822b0062055ca40826706e6023415881430f7e073c29588b902f21d9c0c88c8506123d6c022902e8323055c2d585ad0e5a2e6a0a1c023102608ac01881572902099c1b9808d0bfa133c18f95df115604744448abb16a6050c37d819082af00c404685fd02ae09c41858145063e51d429a8e030d290c2e1388157006216bc2d687bf06160c8418486eb1f050c2e018808d04e2055c4098023100a1e142fe85ab0b5a380c7f88763190a059c5ae8bd70b222f72138c157006202342fe80231f163e8cb2e8907130e2f647a883150dda401c38a41578062008c1d587bf04e23e8c2698e7b02ae221c454899e84e300c41d587bf011a17f418f88bd28ea577c45588a9024a22244c3815503b60c2c2d0876309ae1c643e28270875700c44098023100a1e140eac5ab0b5e149c9eb81d48617134c7574157804616bc2d681db0076054c0ab812511e23d420abc0230246055c18583171f450d6e2978b911ed1073e0188023100a204c3c54093a68624bc0494191aa0604745a983370601050ea818155024a1ba2018c023045e08ac10e82250c36050c7cb8f8f00621254a208e288063204c01188050b5e16ac112822f045608740a18f9700624f5c3c387272b463b042d6835b2db607cc18983ab1ea100c6011861b02863e3c112822f045608747cb80311dfa204c1b988050322073c3c3852911723e4c7a881f58a761cccb138efa839f008c0a18225045e08ac10e84ab1f2d0646011861b02863e3c112822f045608747cb8805102612347c5852b0dc61e1c32b41438046204c115803106e620140fa846f039e050c46087870e4e06420a1c61b006207d423781430046204c2d585af09be568c9eb44df8b5616b45db8bb90b1e2efa0e7c46f03ea008c409822b00620dcc30d88050b5616b425587870e4e073c45c8f5f0612568cb6d44ab8b5616bc9eb41cf8046204c1158373100a1e1c39385290a56073a0a1c023102608ac1b988050b5616bc9eb87872b461c9c294852b1172050c2d585af0b5a5b6c1bd8d5f0abe3572237c1f508de06640ce94411c2d11be0fa8225043a16ac40980230b5e) (ReplayFast.packedGroup 6 0x571a75cc49b091a4322758c74b10b13abe2b48cb08327064c13d956f04fa0614bd84ea18d5a5cb26f9cdf319853a66307964e9d2b2dac1bd8c8c9d13495c193928294e72f74181424f849e21042214a7194e229ca741d2e32c524bf26fdc7e503f604d42984d75ae6e10e46d28dfa985f30bc6ba83e31b59396672c8d9907d6309a2f5c5eb06260cac8f24e7b9c9e4b6273ace4f25a93996ab58ce69cbf331465483dd193539661f383e5187936466cc8d930b1e36426decdb91b7a163c6db4e4d94460a7cbf74e49998a0fa45f84e438e2a348a71fd5bd2e72350235ec6bd05950aee20982ba9c67033c66e4c058d5a1aac6024e2fa4624b3c96588cf23fd38a68f9844f2299387e70f915d03ba4482617cc23185d387e0ef81d92361313e10f8c4e9c2f153c29297fa9c2736ac2c44e0d8e4e14da702c3251ce1380e2eb941e98e73214639838316c537fe18194990ac12f7609c8bdc865320fc1944dfd8e961e0a6fccb6506f22da23c2c815100e1e126f9cc7907122daa6d4cda92ddd37be20581f89bd74664189921c9bd35bcc8cf43af99aa0ebc5fa4ddf98ee5cc46404aab9a7a5cc4696413d827a04e455582fe992b3214bc98c78961b0dec64a467390762c32337c66f0ce537062058090834b053c0d24a7994f237046e1c38b2d49370675c8cb493cf137c4f34dbb89be0e6a62ac77d18a936a66d49265091a49ba6d4c4930932497a6b8c0451ae133c66788cb29b4f20fc3c14d97843213c24f4c9e9196d35de9ac8c989a3b2dd468e8cb28bb317842ec86529ae732b4b378caa9ae300f402091209adf20243ff87829adb58d4bf780b29abf2db4647837f1955327e64f8c9d076e317a6aec3dd1941353e5b383dd16f135262fe91c69a8b0cc429b4d3387d235b2695d4a12525349e356973c9a475284969498393062fea68ec38b19d533c63218cb4994f27145084c5993564ce4b054c558eee15fc7504c4f842e07c251ec5b31479192e41e864a97db12545f64c4d8b223fb2571c16715c523a611c88e8861f08fc187405f800e017a625c60311a9220e01f888297af1e9c5eb4b378e062cda522c82914891ea611d93688db31ea436c4bbd8df62ef20c0c1811c99070e3d281c286b7099c1ad445b8072116a474c5a511d10c3e356830e988b11249fb4c418eaa5e0a61bc46904ee5a2a607c325064e4672359c2d700261aca563c1af2a812afe55f8ac707ce0fa46074c2b9962307e640838516e50dc6656846719550db61b8825706d930661c58bee97c332c4673838b16e504fe09f8c78958f34bc1f58c2a957f31546d483e51a9d2846b4a8abe9417125492f49ff94222b1c505856713fd2f7eb79926094af34641bc8385172d252e4a58a5697bb04f41184bd995ae32fc9018ca897af0bdc1e74bcd97e233141f48ca897972f345e549e993d22de25e9cbd317ae34bc1ef8d7097af3b141f28d2697a730ac7628c1e979b57fc1f483db194d2f2e5ff8d6f17dd2ebe17a83cc85f70bec1e7451f85fa147c17f4a15904e28544d64b9b990233a41f58bf897332d642b18c4894d329a469142e785ce35da5c8ca750aa92e2698092e52c52442a52ac3db1afd1ace3598a5494e3365c5388ba696bb02c414e4a4197ea0fa466d49ed981a34b41f48d409297001c1eb8a4713da252c5204025904a00942df4b5b8e92315a5abc2db26951a0e341828296a72bcc1a64b4d906e1f9a59bc3bf05fd2cc67279292965b0efc1978560943f06fc50f4b0f88ca5252586c7a10505058e40587e682bb05740b1802e943f088c51081bd143d2c0e0ba8b0296174e347cd4b03834e24dc4464af58e4e28a2577d6c515dd0d6e053835a95df51fc3594ae59e9a2b92574d56f0c5a5a142444ae5aade56542414ab1907a1b543bc864a8a83150460042fb85ee0bec1cd471595621c5461e85911b852b86bd0852518352b5e6628cbf0b2a2fc256ac1c70b0d2b4e10f80b514f52b3e5f88b6b198a31e41da8cbe95972dcc658837f19212aee5288cb0956f336c5bc855f19d12ad68f681db22fd2abe3a8863a9557109c1184aa78e425e72299c0372cc504c6098813b0a652a86ba383a4953715aca574a9599525ca465f4a8f99525cc465f4a87907a1e0c40a8a86951b32fc5b5855f19752a266749729196d2a1e41e87832fae20242884a8380e2120c7a6959495033004038905094ff4f5cb688071180129e65b18b69070e2dda53bc62316bd01ce0398afe94e72eb4b958da694e3159c5d749db8936125477a4371938a0dc2145cb31166e0a2c59649d993b62762335c66b0f5d204e5b9881316dd29b6582807f17e1298e41594072b11295633c85f294a32da42af8cac949b32843ca8ce8948b20ac4108dfc947f422c8499160947b37e42ca858f189928ee40888030f0d28ce31697b0945f49f40cb90d094532bc43c14a27a9f62f845dd856717b5288e3d695ba943f15fc3d7469d8d3a1a3c4e243d5838208c409c83d4943b14d4aa34a1b962a0dec57c4a1780461222507c66904f5281e12481f293cb2794baa849d2e5d27de1b98375065e0e924fac83509bd27ce57c837f162927a61bf8c9693cf0d6c14049e5a2b2457c24b9086883707ec20d49e38cd61e9c2f946838d061d442f949e1adea422a40ec81d21d9245648a909f0332443a4efd5791c5d276e69990810332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29fc1ba89d10b6d05867278e2881e71bf415782ad2e26131c35083072882001c2818161067e1c7c00e86b700a2001c29781cb27ae11ec28b80f309e1072e32b8b311cea072c4b9898303be387a0e5cfb117e1058638086570dfa10fc2128503098e1a8ca2082ad05460abcb8986a1000e14dc29681610396007435b87a483970c1c2f18bd70a3214540e593d721da390a380c7010a06131c1518f968f4b14dc296816102d203cc278847f08f600bc3c685228e03140c37e82af055a5c4c26386930d420c1c3519441000e0a8c2148393138a211432b82d91de61afc3f5836104ee0a0c99b801d0dee1c043d387a50a72207473d8bcb21be393c7e992992446400486c481d8e2a2f2c7e346fd8d46510415682a3055e0ddc26383a5084a0b4c22082cd0a06195c1d086fd1c0614b440e93d70f2e3e8464a8e74903b11ec82846fd800e1a4c35089c50cae131c00e8519103a255c62093d70dfa1d7c37b86f919e643b4695830d1f8e4a4c954929f13fa489237ecc410cae1bf42968c410e0a4f5c7d096db1a45207632b881d0dee33ccb6890ed159d207632b852d0e021c1428a8cf327ae43b47d08e428dfb14b4b6a87010dfa33cc7e6881c838b0f3410f81c49a2f1ab44b64c2dae6230b4602972c948b2de45b8858f16e51cae5228825105e3802079c0f30e5533f67d08fb299e715fcb6b828295ff001cad6816515fd30761ec8c1c8b5f3d4c30382651a2e272a13cc00703f24c6c98b81652b2a09e42d74c038c425eca5e9cd2917a65cc4b9686ad19e633f41ef8c029c5f200c31d48db9002236a695cd2b294238ba557c47b155d3fee35686ab18c93f361938bd882b7318c6608ca90d5a056a7e1cf9f0aa9070e0e182fc816b02d453a4fbf970a33d469f8d2d061e346a381c7032ab539ee7e68fc31cf612747df43c984620f245394a7b94f60dd270fd09b1f9a387c24e91c11fef07648b94ff18cca235a7f6c6090c0e17f496e426993ca2f644bb809d0c0e09a27f5c60b04a6195c41f85c32896086416c87d30ca618bc1654fe5879e0f343ff82150b853f669df82d89fa74a8c91489fd252d3f368719295093a4ada7e3d6f325293f0e88490bf21c642c446791029f8355d46764fbfa466480496888cf2599295652a8d989f2f3e5c16c44ad895a5cda341c8010d052e065c08b9307ba2e0a6aecce91aba32c27dac1bf0b0d280619895869087131c50042f5800e2f5c1e68a85108503c617a80f08d07202440886829f5307e49f08eea959b3ea45664fb3990632045898c5b0d5a462a256d44d0d950c36186913723c648f492184ad24813ec6a508e1e9bd33ec46f483132de6488a7d8c325061a5bcc8c44fa9864e0c349244fa19f423e8e193830d248d3e8695a831524493e7e4048811102a1a0a09ec13d06013e5e7798d590fd53e4e63a8be907b631da6d5c3dd2e512f66ad597532592125c96e458d9b5616322dbcbcd17b115360118231044a03cc01741c5838a0f341108fa4815f02bc2db425f8d0e153412f4a09aa6a288a244c1350ac1072e2448a17003e072a502c6fb13b925ce4b98a05211e12648434a058936127c8af4a039412280c5024a0ba1ae126c934447d9416433c23e92609def3244640837b16e534663a38ef694af346452b8ba706f6355a7c7ccb107ce33a27c5c07f048a50bc1824f83996e5cc46744f7b964e2c641ee8b169df30f1c77c4f118e8e3c42325c83d05ae004c325856093e727cc58c40f7830a03da7b4c07f16d12b4e113975f15a5396e7158e5b0f8e3952707c6611c1d396658c9581164111f6248926c81ef03dc23e49ed9cb227b27b2cb19160a0fa45934dc79b8e364a504d2651412431a722c03f1c893d8e03f8c249ebf089c5694f5b97fa0e0c5f54b8b84322e2c0f94f5782be079c011802e9ea3091411d8af6932f16544cb4f4f85a255ba7a2cf4524fe433c24e92608e3b1c7439485f29bf33d3c7a8883d0dc6392c9e984df0a9e0b546fc4f4f9ea21b8c7a784fd107a1b8c3c58749102525f690a897d23fd3d4627e86e305aa3d444d897652e8a43b47aac4f51d1d3d4637197451e9f49fc8678f479e4a49827a2cf4524ca127c8634f458932126c8694d4f9a9e2da27a0c9dd17613ae66618b6b0aca32ea707c6031c1e0992639d219062a49a2505ceb91416431a383c70725250df61be8c729e7b32a463c8387198537e63938bb0985f2e6461c45bb8b764a025d8cdf92b9d29deb79924e8c47188c53b8bb107b62e92611cc23185d3cbe93b876124f13cb63a5969a95b72c6c6548cb915b6330277cc6750f5d3a3e0388ef89d133a3c7444f27893e43aa792c49d2de53c7e29584d89e2b18b427845a184b21682788c8090e8a1aca784c6611e813c1e3168a169dfb4e04b164efba91a1ea277cd62509063d3431a83729de71afc7794ef78e92122277ad3051f86443a779c0f905952a3657c8b2507162c62409ca8d102615a42b18cd49de327141b74eef89ee046c1124ee1abc64f9276dc6710cea0c22586d0511d81210e11082ca8e33241c3b088428e271c642e4871293af275c8a5437d961a2ddc1be8b64961b0e245864ed3a51a0cac18a919b2a6a487a768c6dd250137e67698df89d8b1e5c29646698cd251da760cd592b8e5e5a75ec59316813a5674a8c789667157c5994637a6d635642a885530c6e) (ReplayFast.packedGroup 6 0x1a34ad145af862a16ba67ec68d2ef133ce99b82cb1de65b3a61ec77f0a6d207661e881c98eb181c3864c3d98ea33f424a8cf2903b207461e8315217a125c91b4d11869a195a67ed671223133ce9798315247131d6249849f18ab42ec18a90fe987b0c5492246658c861992439c5ff10e530deb988e648f671b143d94c358b26165466e495792ae59d45b94c2f98ee52a46404c2d90aa0d94bf747e5904a170225ec4bd0be5145e01385171721106e828841a8b1b16343f24c2983d205aa611cee7169d303e2d185a70b523742602c84124352f7605a979697b3102c20883a497af20047174bd38f2a361a5d5cf8f19012e96292858697432dfc7c24b9998ea321c1ee8c7696ab21a4005808691170494445422b9ebe239a111c22304552cb6aab811482c3001c0b04b0381ba37ba572c7ff15c92bfe1fb94d68e5716cc39545ad907e16b2339c4250ce52b1600982d71589296e00982d714b50ee63fa83b891a71bec4694abd8ac62c0a4e1c569138508ae10a822a87fb2af41fe466d8c2219b249ec00712792bd661b962495cb202c5964a638ace298a4efc37713bd2b8e670859119cd2b4e7ad8b46816b087c11380b485ef2abc0ef81dd223903c617b80f084bb00f412e4acf81ba5c4a564c01726c1057e0b2815f005d2abe8c7925903b644f2381c1352a6a1c0c17e405181b60142039d317263601cc0fb4a698bc61d3caf149fd849a4f8208ac9fd181e045252ac8011f3d29465b08c6f0716318250fc2931dd5278e4f183d293fb0c7c18c832123592746400970e939f3cbc93949c597ba0bf24abd6751ea120ae26880f2826f04dc6178c350abe2d42319cd590fd618ca40fc505019d20766d09110877b0ef420c481786ca0efc141458d884e0bf20e3c1c70b190b9e17381308f835ebc9188491246d1e9e6008ae48f4b14b432a85228edb13cc2424745878e122238fd0f5062a42e2380c1eb1ead1af677e8458882b105417f4655adf614da312d6f300210586564816080bf092c02f447f99de339c2ca8bfc87b320ac3b6428b85162bf21e7c24d2a750f2641f8a28875f07dc9f08b5c866b178cab88654861b33a465b8cef0dd62de206bc0cb01ae00ba173c04d2d32410409983cc8397349469683db18190586110821903e103ce079825301e60ab4157816115c607e20b0c2a328821a8c0798feb02c20ab400382e70d421a4c0e5883f15e9072e18396d503960ccc7f2830c83970c1c0e5830d8c46308c610856d0c8639d217dc36306ca0f24510823085cf0ab415186a3288203cc7f581612daa04c47f282e72a1a1bf4ac783611756086435e42e78a5a07ec1b28da7074909e6adb82792dee30f213cc3eb07be35fa0e5c53706623f920c4c62514aa0b9c699416182c203cc35181cb2b3a0624393825313d9062607981890397058407986a305460ab415781cb04f20c1cb898333067e3ec41298fe50c4909e6aa393cd04a638fa0e5c16101e61a8c15182ad055e072cb89827885cf0e9c1f1862484f3094c29b83311fca2f2a134c6ab0d5a30a460283e91a21072e0b080f30d46094c4f6824d0f4d07165618990831320fc15687830e8a001c3a3801c82c303cc33d825309fe13cc56d415b97420f641f38ba482631c0419a87c105cd03ce07982ad0cf604c421282d308820b341cc83970a061a84263815b0efe1a5c3e986531bf613c41138a33102633f20adc131059a056c169850301e60e5c26386930d420ab41cc8441084a510415182af2daa18cc003867b14521c6c62a86fd0d6e2abc4098fb3061a14a47874137973215a42ad8b548263056c07986a328820ab415182af0cf61e94167818902621dfc30587810d2e05e4329852d0a6e04dc0e583072e260cc40b48e4f038a004426b93c12b322f2c0b041cb8a6e14b409b837707365b1c8288aff0a465b249ca8161102e2f4a0b0c8130e0d04c615782ad05461a8c07987a501fa04c4183971302c21c9c7068d6f17960cc41e7413187360abc15682a3288203cc0ad87a5059e046c08786a3031213dc00386a10d262bc4b6a84290cf60ddc098877d0e36315413481cb1f5209e2134c42920a2061c2a083c919e5072e55f88170396377a098c9730852001c57881311ade28a4296881f04d254ec98d95c084d30ddcb648abf17964e5417d852320a2119438f8b9f03be15a461641898312182c2254189aade046c07e800711d627944bb8f530312590c43a88ab131e2f6439390ed07361c9cab78267014e0d848288279102d0626ab789e504ce029c13f8c551e0200540108fcd04d207340ec816b139d056e07986a3055a0abc0ad8425087e0b4c22082cd07320e5c2818c790d421a4c26381890efe1a5c3e98dfb09e22b3498b8ad68313140c263863318f2001c578867b06ee28a4384871b18aa1bf435b8aa308fe2abc6f484eb0312287c5b58cbf075e2b3a319d56f04f618cc03484f082b71a8c15682af06ee1e9408d815b2e2616da0adc2cf0d4619ec1bb815b0f4f38fca9d89ec8f4b131c15680070546140c16c8f971de61fac13b93371c12007238fc5bf12363b5a380c7c114d20cd237ec8b903f614ba1d7cab70abe0eba0e5c1cb2e622fbc1f58cb6839729441f38ab681e71a8ca2082ad000e0a8c15786fd0d421a4c263971301e60b4c27b865b138a2b4c1bb81cb0a330ccc6a241cb8cae)) (q (ReplayFast.packedGroup 6 0x12d2034c4d1246a1b7403480f3244101a603491cf2882430c022806d115621a4923809b89362c02036c06d22765a049268ec309a248d2036c4d31d8648d2034c06900da492c31782d12e9249343019441218600dc04d8fb1246a304c923409b80da492c317806905a25d2492694412186026c89d82ab245a00dc16091e50cc2180c15a8901121624149a788ad27260a3413283e11895026e1b4806880db026ca2090c300d20b048f282b50b96228c9a789ab247e01b4052924d055a0d149898c78814b510486180690582479415a85cb11464d3c166809b0cc21674146913b074e0aac916834526262e64bc38f928137510486185fd00d20b048f282b51f023df416885cb1056228c926934f0cc216744d5828f247e002405280a100da39d435d823d1136063c923406d893a131491a4069821a02c4034924b1f023df40ea81570b96228c48680370bfa111c30f80592c5207fc0368fdb2bc2040407f88290d561ce42b28175013626444b6957d0cba22843c88b0a813724ec109809b0a910756034924b0b96228c48680371f023df489d82af054249348f286612ade48ec22380592c5201b47ed95e12f6e08f407381751135055eab7923a816301a4925956f247602c4086d441218502c62fe85cb092e055a036c5fd092e016473a406980d20c1c058913b055e493430181d5218600dc15582a104ca229c9c983aa80d302c489d82af249a180cab7923b28ee01a40368053002a0754861862f04fa095c4608f7f024e0e5c9238495055648b408682d90daa2d4c5588e3e821b3dfc07e810d0446463432285f48163075486180370d0e4934334956f016248ec9109681115621a45f692468cd31a1c92683698b3a4d3c451968081631a24058843b2b9102c634380b705661a24ae4862f04fa0da47bf8397087e110433480b10daa195a344c68b0d0e49343018257059e51dcab7923b248e1254344809f013a48fc8f2829f09ee35b2344c021003e005407e845b1e8248d22cec2b505821672343c62f0db65d222cfc62d265d167683291e48757493491691e518961f2c92440618062018400a822303d60eaa2bcc09d265621c49c995e9018a0f8c46a45458a8a446487a8499222115162a2849b093a4c1a2a2d2dd093e4b5a287c50f07d60fa463b450f97d20f9c5f740c38f2a0f8c79440b3af0e103c3518fbf082e1ec40e68fcd1f324a047ca92610c0203748a1803f1f8e49cc93e81f90a523c6c93d907b110624044858907120a47ac497887712a24e4c05980c5018616742cf86890d0e139c007979f0af220bc2e886a724da2564287854512cd3f3606e8fcc888b111434f4fcdaf0e1a8c46d841728e6539498d81f918ae14a42aa93d69f8f027c9d294e3299509b6b12956f04d90a5e3cf8296881f0d5420786a3082e1fa43908a7886ab1a8c1aa4e65ab0a15aca024af38a4210e23a6c2a10e99236e20b8fbf15e61c843f488db1cca568a579caf30cad3efe2698e7f0a565e1a3b5c82d0ed52bce34c8837082e001c3f38af311813e9611081b91f493ece67987ea9f63183c225471d8cf21c727d4c4f301653e7ebb6939880e7001c0394f97807a58549e743818702312a7c7d58f0a050bee6fe839a83ef07cc19d81f6827b0bec09e45cf8bb6175c2e74f85a54a1f149534d878806361a332c56913411966332869e841b1f24a67418d904a19640c6942a840b257c1059450831b082c102820d03193d6e0ba85632a85354e11f85650e720e2c6a94f5781ca1ab47664f5187163fc27a6c23d00fe15b4416838b282a566a49bc0e726da24dc43c4f41952e0b5c08c8fa52ee13cde79b882f2ce53cde672882919cd28362b48a0c9e5f5a541b786fb0be53c3e212842913610a4633082909e033d0453c4efd88225c4a51acce919422fe451a93209df35c8c4e94ee793a65134a2c48039e8649820b1c80302c53b5e76b8bf919d233542898c349daf3b5c2ca859119b6144c6714ed797ea2ffc2898996916318b445846df8f021b7c32b4e7b8a263cdc2e188092b5139d601b961e9ccb1a640794e4388f6155a717c49b1c5d355e210841d1aad38be24690fa86d30da413e4e298dba03ca700c69b105516d665985b519c935de5f78d77196d35567008493093e43fa32dc7c50e26355498e4143822e196c1c98143068e0bcc1b1836509fe0b5c15982cf021e046c476823101621fa44224c3bae4230ea0a1c377060e0cbc0a18393022e13dc27f8a7f05ae307473a82d709fe307407e84c513b5383660e89da9c13500c66b4e01a5e6125488c47a7aade1e9a6fdc2d71f7d369e04293e71ed534be6d38b8d047e34ba6f4cba72b4e364a5c1c239046a2e0a318c7f9290d13be31884ee9b4f09041238b8293b74c144ed916c9b4345ac3db92f49b0f29cc1ba4d25a56e4abc24f90e290e711bc77c8282862f0c5c4394c37986e13620bed6cb176a05f45cb4c37939a1efc3f04c1d986e2a3a585c60328ce5a02571c4f71e99276e3db92f68397072c69283e518391c7e7d089db0e3d28864ac8cab161631821e5cae317f902c60588a210cea0f2a61bcc3719e1260e4c18bf09aff182496f49e3800e278a6a2d5672d5934ce6ca97291b8934ae6e497291b3134a61d38f38984f30e4b948c269a4b5bac6134c558e421fa2598cfa116611c7ebd7871f18aa0c5424696fe9a47) (q (ReplayFast.packedGroup 6 0x4c2c24f9302817f29545c840bd8d0e46ac89481df2385002e019849f032e002a041c1db2229002e05f80830012002c5e380bc817f219c432888710e202fc0a9446d88421cec236468985ae2dd20a1c2d70cae050a343c68703ba07648ba4687a2ae076c95c4685a56e4c343e3930a8d071a0c0ee81db22a91a0e7fb92b68cd33c443c1465ba55e4acc95a929f0bfe196a32ed0e103b2422a0f8c24b03e1191e24b80591b4d189601f890908bd0ea61d482e286cf0d9c507461399d217d62b48b788b431194b68459d8ad2349a15fc6ad057d15fe2f98a7d0afe1f9a19bc3371751145e020899f2bbe2d54455446f9cc24dac1804029805211ba0d4c6af12c5055e30181a8814719c40ab40618146018204dc0390135109e07c8fb287ab109c1ea440f8032145a058c81101610fe61bb840e87df0fe41f7458d8ea2390a2b2c4551ae107060e08bae8a93203c57242e787ae0b9a299c8631ae9143e1838ed284b7183446940f184b603c2243c04d0e0111be00f878c885707243d69706885303746e0425184a2563a212c8291046373211bc235046e08e457d4415986a2fe21d9c50f196e321c1f28bfe85ef0bdc557914503b2465a12cc2592b4a58d456a43ab827e16da1c8c5550aa618d424343699d1e41421aec40512d50c6e18d835d2de646d218dd1bf06ba46d424d831a84bb077c12e435d898a46ec8e284d12392134c89588470353027cb4081a90cbe3e5c2c98b0a8647011ca64431ba8824282177d7e11249070e0fd84152926070a14bc0592c425782147c47b2ff50a360ad8b8080d74cdc779806b19e509f651e8c5084df165475e422dad263c54327413d8a2e2024408867914a9044635c8296814f30645fe404ba4ae485c86291d124aa012c92840a3822e38d437186c30222203c40380b7055e0aac15087e309a60044051813d2b960c1c73888a72726510405390791f7209f4a0e9072827b109c21484250f0a2cb41a28b991741029e2fe80a70c42229c4529393109a191c24e8e551c36396c7424111827a044404a413da78608b4088c26f027a3c3c9e1828d102a27e41a0830701fa029c213842501a22f2c088852b132a38acb2b9362827b0a349e180fd1f3a14ac0088111027a1274712426f851a4f0c214842517623e74295800d1e1609ba146c429084a581c146811901fa003405380d10a5600440228ec3115621a41748e251e1e521414742e98c12126c833428f814e109c21484251762026c3918bcb1c550a362158425051a1dfc04a82d90a5637e2146c095051a08b6295822c851b10946c6422d814e099c40c822d084a37e43a6427dacda41ca137c52b0c49098e1318d35082e302a131c4130822101461842238f320ba4a8b421d97a62a4a0ffc1bd0e060f320eac6e31db616842748157858a1b020aac26f2de6431c83391d2827b029c712965720cd04ce0998c2882170b5c0858b688243435c18a90b4823f11bc09e410d807a57dcb40410b996632c4655824120b1040671c8bb0816320041b2858c814b15b4886408d850a0aca044d3d31c96279a042c6830aa1020616b8081239602248fe9441215a02147d8808d241d021604091cb010a5f74902408582020c1c02c8037016203f4042886b12f2029490785fd1ed61d5cab040a58162020405291ca820302c404091cb01fa184c08640b1a3d202248fe8119215a040490540898162481408584910111042e0858088821b0294907410b8162481402c860901fa1c32058c0812fba472a044c1192159020608c80fd215a00dc04491e9010247f4058886b1216045c08591308163026c9054081806e015c05888ab10d204340404089823e0222058c4d322625a042689210811342b402b82d72426022490780b12416126c24a91fd1d324812044d0ad011a484c30390ad006e015c07e808501124d8c4308327265a47d47bb834b1461047e856803700ae03f408f920f011a0214044886110d64cb44bc8f77155a0d2cbc0411f85ae1dfc32b40b181fa31d2052c11705ae18bc8ea9213059e4f941a5836123c2046485691310dda03f405280b1114622ac4668875043a0bba080c11f24261d94080411f8a5604848c041018642047c0808607230222a429389870d0a4822090c19502420c7c08f92130a4a482409295df0c060ab49084121a3ea0484904811f0a4a484a08fc11f11520402090c31b032a222a08fd20b11c6221c4c381951e6a3cc419187651a3e1c4c0aa8fcf0242047c0ab86070a660e4411b882709a644c407f8eab2a59055e0ee920c825737e432b410d833a482a080c607006e0c8413140a5864e0cac05240b18c0e00dc132899f064e029618a918123ea478421d8a00811b127c9054089860e5dd4452884d1146233499680370bfa0ddc79a8f31011202948e58621011a5514ba790090c8e05cc11e873b10521ab407293bd118a232446388dd04261ff41ae812b0de20ecc17840a581620e549058b6b1986065c3b080a481630c1cbba88a5109a22ac43488a3121a00dc2fe8d59240a3dacaf0900f0aca482a044c3072eea22ac43485fd0c264d8c90291cb1ab20d2c1b091e1241600dc04280890016065c78180a5a3020cfc909406d855a4c4a034c06d115624240348677246901a603484d3227501a6034924d0c0601b4453939311464d0c262923f2492027c98e8f970b26) (ReplayFast.packedGroup 6 0x37aa145d4e50c7615fa131c17d09fa13fca628013153e0b6211bcc8516c631dc6a98c7c82fb05f4351977a82fb1a8c0be836f298a4ff413182370736568211bd4c514ae20e43f087e9166e51cc3d183d7139a13fc1cf828b14ae355c11b8b29181a34ec6968b851a3632146bc85a52dce05cc47d821301ce13cc69b428b85160c6c189806885170c541ac417d90721f843f4836f298a51cc23084ff0026232c3ce879f07ae39ac9fe82630f62013c56480310a4e02fc52b84fd02fa13cc26984c5090a17ac1e4863b04ce0a2c3cc839f14ae0a7c3b64799981a34b469f84e31a6d1db6287868b2eba2c2a2f5c4fd298a0dbc9fe839b2b42195a1b7c8390fc213f4a6287e90f46118427f8013119639ac9fe85eb0eda15740bf836f13ed1db614f8fd886df09dc16c42638d4613fc009826308c64ff441c87e10f46118446594c50bd639ac3cf836e8107427c041909086df004c1d2836f04ee28da1b7cca706de009c2ae45eb88c213fc009883909fa530c2688cfd042e27343f088cb0c5e18b40bc97970f46565477583350a61098e575826314621a8c9fe95a11181098e41c86a30fc21e7c57582ab053e118427f801328e653143d885eb0eda098c1e4839e84c7004c4ba8b7f190a098c3cc911d225e451c8a480410c86383a3ccc799250a076c8cd42639692098c7a68b068f3351ac3308ab48edb20e43f0879f08c213fc0099473298a1ec40278ac90062149c9ff83c9017e0e7c5bf8c8509e613144e789d72d66121401e8e671de917ae57588390d461f8459b879d0f3e0aac14f846109fe004ca3994c50f62118c1e4839f16fe143c34585eb0a4e2b2401893ff017e1db440e45eb8f3217aa345c68b22951e663308b0a8f1b4d9463d478582ea33523c1c14f01e51d9665a973119cd0d9e6a68d4b1a8e304467b8b2b1aa22e3c0ba842311bd00360068366828700340a14687801a1a1a2bfc00d0afd075600681d48ec300346c34085801a0212044c00d0111047e006811e8ea30034439474d801a27123a2c00d102d1cae0068d10890f00342434489801a12222a6c00d0a991c360068a728e0f00347774705801a3c1a370c00d1bfd19be006866e8dab003450b46c1801a28722d5c00d13790c2e006830a84e300341384225801a08922bdc00d0af5008e00680228ac300342d5455d801a158229ac00d0ab91446006853489db003428844d7801a135a09dc00d02750d36006834c8613003418442b1801a0ac2141c00d050508c60068230895704649f94441883203ca1c6c4b90fd50246aa485132edd009665f8cc5198212ac2768b1b048a1b540128c9b01221b049dc40918b1e10a465e40258daa32fc2768b1b048a12ac662872b088202dc01297450fc900966618cbf12b626644ac938d115e1e5458d82451982168c20586e101224f4401283e10d8a31e4adf87390e7632ec646838d04ce0b344d98c628123163c0488cbc8dc31e54660875900960b3463146d589da2c6c2558cc31982331465f872b0b46260c56b953f12b2256c4cc86c11936107c3ca83e32b661f443ac87b28d83292416683f510fa318a325c709028a0d1a276c2d3095732a46618cbf0dd62daa220ccc3198a32fc2208ca907ba552c5b54441997e33141e2898319820b346318429197a163c75a82d316350f162ca823b2a7e4e140f240af801a02bc14e439d847a52aa162ccf1195102c611a966481470e7409a83310162192c3c082c5014610fc08d82d881470a7c1ce83c5026a0cc4058864b01461e0416284ed088205e45ce43c5801a1e04198834d09121e8c1e2444186c60d84b2d88ec878b00341988135016206a42448c2d10e50e760068331026a02c4383839d06c6110416284ab11de075c77583c7078a0a0c11884ed0d8112ae00686d50e8a12aa220c3312ac21b8422088ef143e0b621cec3310e0a11041ce4707887e0e92325c00d0daa192a162c00d05260b142444705973a06a436a88ee8c63406432186308e070e2cb7347018e925522378c6431cc91b6e55387210f421e743d242578c22095c37d950d0be61f5c3ed835a8acb12e427842e98e0e0ba424a848d21b10ba6947849b21b503ce079919f013646ac26984c5223e468c0ab91a681e75bcc2b291a90db64684174909501e65324023911f2a26136c04d91ab2006468c7f99343120241ea36dc48d2349159624c91a485d308248d240f3813646ac07e80f3233e180408c909505d215948d042e98232425416780f3233e03f4ab7917b05d246922b2c4912dc103ce16b80f323523a6404d80f32352046484a91ab0c060b5c07e91a11f6245ec8338495234903ce07e8119212a172c01b88ab098a21d48d19005022e447a04dc09b2352510484a85cb115624242689027233d026ea2084d1233e182415785650db603cc8c7860b04c222ac434844b212a467c8bd809b23490a6e027904085330a6c14c8ca684371c1438d80688097108c68b40118262012a006c011100e086c00685c32e89004637880112bb91bc6008961c845330ecabb8c5316b10046403821b0022170c00695f305ae183c11486531466204a29dc4950a762ed228bc32b0a2d1aee224809f29dd08de11b8b09184500467a180108d73182402282610c4b189445546afad925cfa353c62f1dc11a2e183832b062a4474a9a91328d0f135c3c54153a22a)))) (q (q (ReplayFast.packedGroup 6 0x36cc56097f1037e139c23d866d09b1117e02385a90b4a117a154c0470b521694154845f849a07cc0df833d89e636c2154c0d91f8a011c7a58005007216a42d285a31b7e36cc56097f1037e0cf4308860d1fd23f8c1549680867b163426040d9808e00e42d485a50b4e168c30a80d9098a0cf46df8db31b722b04bf881bf09821adc0f9847b1b2d0cf606c8f4b049a07cc0df80390b4a169c6db85251c16509a06cc005098a117c26284d11dc63bb476a97c5124224cc4a18951054a03cc01c86150b4a169c2d185250b2e3b6476f87b1067a142c2b78ebb0dce1d5c06c445f8072149419381db20724084bf697be867b169473b8931123e1314be28ed4864f16a42d18c3309e630e218ac60d0b3d011e0028039008e14ac18a84d90b52139c65c4315807a00e42958fdd062a5f1449288770f6a5f4a023c039008e0a9e2958fc4854b16942d181df0f96166a023c04700a6245c4569681054e3fa2029c5a90b4e0a942398e3100a64e22153c2a7062b131c7e542a79222247cbe240478a5600e2002c039054e398c002852b1d0100161538e63007216940028e87062a3a440238327067239cc4428f20864f00147438047062a3a4422a82a71cc600e42d485a50b4e3c844809343125e39dc285850d1ce617440078f390dfa12dcad2936b1d1a139c6e74005864e2434480891312663a5c24682a71cc600e42d285a70a523a44285850d0b92001422e4327854e398c3ce80591cd2576c70840479d2e126424d8ea31c2201140234315854e398c2948038825f1bcc0978e9a854f3a5c1938ea9054e3a0474e8145007216942d385a30a5e1be418a88ff120e250c4a885710ade189c2cc81990eae1ec40ee8e792a8e0cf473e4315854e0c547404327854e3a0402185a70b46117c48389431d2e0c9c2b8831589320c5475143279d2e065ca208e10862b0a9c74080430936123470880471d0d07d624c81f4854f00e42928e912f7e24c448f84c51d1a5f64737894f1d3a16942d1859903ba39f4be482a71d51011e8018e8d0c4a1ac47544039862a18141938ea90072011c74e97bb098a3a323fec5a70b46065c24a89a7054918162698038854b16a42d397b880731ff44088039101e181426482a48c0b20443fe8039101e0c9c40a906a854b011c3029399120e25444809343064e16942d188070b2e40ac3e497d91f7a0a947a44811808e0c9c7f48fdd2f763f2c18a84c91d011ff618a8327008e1ff47408fe91fba5eec2648fca8ffb204419387fd20d6011440ac625099240823fec3270ffa011c02288069023011440748078c0a201a407c0470c0a0c541938ea91d3a201e7cf97cc8c7700e40218e148c4b3f84be44315808e18ec2ff8625007e5f2c9cc890712a25f3481c8625008e18ec01f85ff2732241c4a897cd121622b4480934f274e5f6c18383151f6e3db499d83bb074e57a479f46258c76011c403880f098a20440a286249023201c40784c51022149c76a4625a0423b54be68625133d2046403863b008e204480a97cf1262253cbe6902090231314407c63b101e011a096c12d1c61203e4078fd11d963f72407cfdd0f8a5f344aa895112a622b44c0899b274e5f6c75389cb060e3e9c79583bb1eb1201e31d82ef8b520bbc7f9479d8b52169cb154799813e16a42d297bd0f3918ee193863b1fd21314815809f064e18ec7f480470b521694258892112662544be790450a4e3bb43ce906a8c770c9c0238605007e416c31d879920ea40ac403900b20061f9c72b904509365f42403c327008e12345098901121a01643fed4411cad1f9e2d485a5200618b42738e570906126c3f1c5131b611f862898c0e8f3f5f647e5463b8b4e168c31d479d8b4a168cbe04799936a5f123b6ca552ac51c7624c904e8e334eacb07463b89321c645094327855e0c9c0234625915a2552193c2ad0546131c2688e01064e3a0473e896f1cf10c9e01e83271e563f2c7d38625131d0c9ebf189011c9e4d0c19397c51f5d189e2d285a30b2d011e023907d09a23fbc263903109aa3ab4be2934314dd18969bd97d88ab300fc300845c808f15647f796f3008e15647f7849b20c101662d485a700b2124423945598ab2134c7564047808e397223cc31f1c9d011e0238ead08f23fbc2acc4c520de055c8184479808e3ab431280472d023ab2032c5a50b461f2c0ef859b2fc22552023c047099240c2023c047022616a42d285a70cbe12bc48e890f29921564808805300ca11e43138f228bd701fc1ce887b03410b7e16f87912a510ee635680e50cfa19fc2d18eb51fbe50a40198959271a23949de82bf117e57bc02b95bf10da5edc1dc457f9762049c53c43c9989e239a1cfc2ad03f103460688efc86df027404f808086b75bcc86340238046120c27681bd27810d668768359093238ba1acc359092a124c87843599e4e4b12011c02309090bde03f823d12ba257c4479327034e082c1ce428b8d56520a131c3df158d09867ed8059295905f618993c8822305f408884fd0e42195a088c1110e5a05f2088c17d0e42044211bc60328ce0982088c4fd268e1a8c0be846109fe51cca62883909e6134c26285c3042e086413183a50a22004c08882d905160b0411b82b28517004c496828a846f1f6414f835b0e39044629585250e123a3c03895f116fe004c16c8111125a3f0c17b82371306) (ReplayFast.packedGroup 6 0x471b862d002600e43068005009a16942d1806f11623bfc82481c714ea306c275822d09f22f52037c013009a008403782e102d501be0378021009a079c0f5854c80c3004c002804d26ee000400285a90b4a169c264867712024d0c497850d001e0474258802f00ce3fd202cc005009a00047fc8e4102325322029c5a70b46250479040498b4e168c2b880478b4a169c49f8943125e241c28585c908b9000e00183072c21000e0018005009a01849ba80048007126401c82091c823c84480892f025e01247104001841e00140008fd7051e2474487879d00a60362000c00509920bbc0008911123e000c246905b2f92406a001c90d1202011c488891f0b52169400185c7095d011e9ea902a8003001426485a90b4a169c02c879d008e12342398471001200042e2845d12024d0c2588e3d12063c32193c11700090bbe1578004851f001426a84c91fd25f247e540d99d923c143fe80d8841f134c00240538f3a3c140298005092a03664818e308137134c76440859eee3aca024c8b905de3ce2023c0051c8e240c78940058136012402380d91dbe001424c848d09363ba476790031c29001600280850b52169419e40058092036404d8047000a131c776907b120224341078ecf00b2510470a420f8072012406c820f1dd2183404d84e72d525fac316851d0979083e023804901b23b7c04d80850b52169c24c820f1d9e0a942738dae81b3021414782a50092021414780d909fa13cc1298047000a1fec2d485a7187e36bc6cd839f1ba50a3e04284fd09e60a3c129809b008e00143fd85a90b4a3ea46d88d9d1bb60c9c1cfc1d903b61c74a274327808e001483d890712a216942d1859911063cfa147c09b064e131c0028047007e16942d1906b20b641d414797f703e90c9e04d80470b4a168c263906b20b60a3c2cc894d12a224bc48397bf11fe411424687e72015083e02385fb000a00fc247871908b9026e002809b2f8a4d0c4808677008d026e0248047000a16942d190211daa076c2cc8951120e19da042c5a50b46337404286c3041e012402380050b5216942d385a309ea310c34d828f013641ec72289010ba224bc2858ed903b640e204dc08509ea1f82042c09b09ee021204dc04708aa140c25c84d9041e168c1cf809b064e2fe21cfc04708aa12e43e7409b809200147d7809b0f323eda193c049000a07640ef8ee2851f01240028eed03b641aa107c049073e083c02384550b4a168c26c821189723372107c5a50b4616a46ec8085981e012402384550a2614ba024c20f010a0124023845500721fec2d385a30a521b4481485850b0e3ed440487ff042a087caa48c0f189237c46c284f709ea3c7c1f18b3f1bda19ecbc78e292436368a107c085009200e42d485a50b46376427b84f51e3e37d401c85a50b462d0429485a71bce4dac6b38dbf0b52376456e8bd50c9a37dc38d828f0039080e499812e82ef4cfc097408589e600e42948145010a0a9427e8176810b00e412985290b5216942d38bc31b9e36749b5808506fe358a042c5a90b4a00e41298d9d00921fec1018f1f09fa19ecba88dda8093051401c87090b4a080c3f985a30a520124042936b0422083c27397fb0aa2154c404821f0b12359c6fb8bd52c7215b46df420f807214a40248145010a08442d485a31bc24dac6b280471b66140c10782d31b3d083e2d485a3178a0dfc3fd8203041e224424c8a24842316a42d28253064e139c1528ddb1b3a13fc6d88b3b0422170c10b8bc318363d346ee42118ff616a42d28211107e37747668bc2854b39ec40082a4864f15444e88552810b02140bbc253008e1fec2d485a50406083c10885a709e613fc6e78dd3167236bc6cd95a51b0205dca138c3f17820f6ca2784990bd505de2d385a90b4a373cad28d810ff61ffc41c883f1eea375c6ea8c3f07ba2b9a042c5a50b4e168c60784b91bcd0126024845f09fa12e4607404989fa0b5c00980390a5216a42d285a309ea376436c80490c1a3a7c31680848093168c2d484f5007214a42d28dd92b4a360c25f86d926d635946d982d7167a004c36184c700ca011c00283270c0241ec4829393272205dc05f8bc5009201fc7dd8e1c82ef00e42d485a32c661c943948d431bc605dc6f2445f8b5216942d385a31bce13e46e74327800a011c01f90451ef2416c83a812f287207d2177c0390b4a169c29495a526d636da032c0391e7222e42d485a50b4e168c29495a526d6379c2798dce808f001402380390a5613142688525064e0bbc03243278b4a168c8108ed52f864052032ceed20561e648354047800a00e47ee80471fc61834371844b1e0a01947e597c5124a247443b890f0f3a3f14316864f03aa00f41938f2b1fd2522cbe940659fba019422f82ad1fd1117e37180390c1a194c37180390c1a112c782862d1f8a1a043ce412d8dc600e4306864f0efe1dec3ba866f103501967d384c700ca3fa2023c047000a04b47f48fd7093e38c47ee84931f8a019c2638fcb0f324e2476442a58ffe0242096cfdd008e001401c85a50b4e168c22f893312a20a942cc8fa7039a076c764852906823f447eb850d093e0474096445f800a22a4b40432785de3f2a023c5a90b4e168c0238db9055313cc6d740d9837e09340f94047808e0364764800505523f740ed83268553036401c85a90b4a168c154845f1b7e)) (q (ReplayFast.packedGroup 6 0x5e744208dc92e623662062c341018a0c4476880c506221b0c19190cf098a49cc33d865f0b75031619183272286433c2629273013e00cc295825524fa076c062886d09a24d0c94084b50aee0ce2188c32306220dbe2689280862349fc94185f90a9e0c8c188832722861314939927d0f8a3d7426d850302223f021a0d0cf06460c441939143006600ac26284d124fa49cc940865f0dc6195c3298747067a4a0cad085ff0f8a140c26d8f5c867b027c295825503b60314436934302f60ce6292927a8647433c9308df906450c9e86784d324c21274191927f000604aa188c31101aa450a188c0fd219e00cc26884c5250249f493990050cbe21b443b9343130a05ec188927b0a4a4a0a191c02b09221274936964f24fd0c0e0cb835a85f30e3428141ed83d207b411842ef853e19e2175c833293d0b9e9e084d680232ec400842e1906a273216fc2d71d31066685a81992179003e275800e85530a7c0fc42a785060efc2ae429d80820c94b30428f860e417a137c3030afd075e6cb8502830b1ba43b9877903ad05f61108b8a822b15542a881852091024e01d81db012501a6034944121ad01a6941928704aa01a4183819709a6452c3de84c524f101a612a8197250e01a408a925d03ba2d2426981f880d309540cb92870a62134c8a581db04de05f4034426fa6760eec0fd83a707fe47c45a8849524e21314747927909b626ea12ac25504de44748cb84d12336055c262919284df134c12acf43232108b63ed8282842718b426b85652781083e5bc838b196d080e0ba823d00fe24da0f7c56302ea08fc1bf874311ae23dc44789390f36069a0f5c82d0ada0baa0f3cbfb17f241645f941d5853e3bca0e3c5f90a2d04ee5b3837f191103ee07e836f0181036e27b82d7059e3512066c52d0a6a1e92001c2a10dc6132426982af107a000c30b866880070b5437180dd09fa134c001848b0e4237e41bb83590b6d00be1c98c40800713d426980031bf2544c0664003800613d40174003800613f439082d506ee03742db40cd90b23c746fc400389ea000c017c6e3150d000e39382d109a613d427e82d7064601c46fc877f0e421b5c3bb883d005e0d3c3d380db01ba000c12a96c1023d00be26982d70646071c6fc40038646004c01784c905565b5415582a10e4e0e6c066852f00060b9a066c3350a521e5c72695951faa04c2017c013090211ec06e80cd04aa2e4401780fb0275074e4d29165092a423a0e3c2d50735067631a8481081e00ba0bec19702f9024e049886d2c1105de4dc826f168616445a2412fa11644048878157221504b601382f90539047693e92812286055c93941138c1a135c32940d9a6525e7a065c3a5016502b615a81d31509000600082de8097000402540ab800211b204dc0010f650216000935280df0004331406780022382032c0012b7d018e000951c80c3000410940598002216a029c001113101260008966808f1f743ec82828087018c9ff40398db22952007c3910909001671f89af13d9000e065848680030004001862d0072183432986e300070014001800f1e4a4152002c0031c8e0014000c00300023ff2002c0490009003e001800509a63f5a001c04300c2016400180470072169c2d1860900a639440328e2703321b8c0078757099e25142b9406580a6010c030803900ba3942021c0610006011c02180390b4e168c24c81f500ca242c4838197033222b44a18e270ade1d5c1d68e051c59019600180470086169c2d18499128207d2030c005009201660008053288238da029c003008e126c0cb8052808f0004002804709a63f12023c20f000a011c718804982260c8a023c20f0006001401c8035008e3f8c31680490efe3e2418f8117055e07540098fe91e565d044519343025a1e7a024c0390dc6003a023c003032e083c2d4849f0092011c7e584e71765012600181970b4e168cbe38920808f5f241778fe880070014001809b0006001402380cb000a02ac05680390a522b24295830706720d047e88fcb1e563d644678fa6808f00e4023852b007214a402c8fd10672012202cc005009a00e429490411fa201267ac8177051d011e023800503de001c243404780020a9c01c40038072000c2948005022e011c70a849b00b216942d385a31b7201246df4059808e385424d85a90b4e0aa40238e150936000c2d485a509e61f8a024c5130005011e0008ecf06460012001c001000a000c76783270646000c76c85a70b4618ec70a804909363ba402385dd0add01260018e150c763b6424c804900b2067475f4059807216942d3902712024cb4497850d025e047475d8bbd06960d84042400f8c1a003a001c005022e000a007c62d0c9d000e00980390006183402c8061033a126c002804d000216942d385a31e4224044839343125e250c2b78757001e3fe4316806f0c9e22c482481c709f236fa007c001000a16a42d285a70a1a142c007811d0ba21b9c25b80651f1a3e44316806f116101960028039067e5a6446d94248007018424d8003207e3c84480892f025e01947b9406180060c9c0228001000a01847288e370c5a01bc4588e3d0c4a135472b406180024ffc03380611ff1016600180530936001402c80d91ca2044c03040d9800a045c00080050072018471b80d9003e02b40558eff1c7a38749b597d9117224841018e2081b3) (q (ReplayFast.packedGroup 6 0x71633d8465059e0c3cab782d70d2e08fc1c881c507ae5d5c78b8ffb09f631aa0e2c46505a60c3c11f956f038a13ec7fd8e8f07765d420e2c30f072208fc63586ad1e2e5d445f08c1f038a1d2c4fc853d1ab90e4611f85690cca1bac75097312e5a257402b837f0ff224e462e88e72c4a05b42a58c66861f2d845b486ad2e6a264449584f707210716b9a81c50d5a5cd44c988fd132222bc4188305061e235c56584fb191d040625a81010111154e316940c8aa30b5c513454d8a9e321229ac50510bd14ce3a4872710820e643c340b1870602c228ec0dd27c1146e578878a8a2f0e2402b450d9e9a2dca285c3a50111141e2b68f508a0335cc5b444f985ae1a247048cb289d713ac27c8501195e337c58f83e909e64d946644501854a32b458e8cd714824d942798cc689f32fd41528bf689d7338c1528cda898332fc75c82a5197908ee990894928e1080e4d995110579068611d88250b7e25644a394b50a0e257c993895b1332257444781b10f2616042ad949f02ea080c1ce807f0176038c0d086bb03b254f225fc74b0e4e0e54ad044bd80ae15ac25a439f96f22dc41cf8b68896b26c41d18088823b047453c44b1971a2d242ca8b9286bf3214b858c851b1e36b21a4c29f0691016e02d835e891b037c10393450595121e201874c863323ac18c8a0288ff139c26c447baaf2277c044444787f612321c6c3df071910de3d5886e836b0fac0da42038ac6080a006c21f00190bae3a386868053087c1754017802e00a2170c72105c10f2e11f870287731b4cbb9413d803204f214bc447052d026e363809a85d706ec7d241d386ee3c02094c1d313c1023632a85372d3200c426c827f13820b3c58682f90f49015e02b803904a6339a02bccb50072339c094947317fa08e402b8ceb10620bac21b808d19850bae01c8ce7025251cc5fe8839077232d41f283db190a32943d18b868253015c17581291cda00e41e78ce687730f5c094ccc3196a015c675883116ee08fc21b808d996a015c67588310072339c27f84f3164a3adc6674057896a00e602b85b3007211fc6778bfd025232941dc83cb19d602341698b24811b1e540d783e328aa407c44980b70cf632149ac840501190f2e16a83b9996a015c2d9803908fe33bc5528bfc8253015c2d9803908fe33bc5fe8129154a32d2094c12918de015c2d9803908fe29841fa82d3164a11ec16a8cea825300e402b82cd05a20baa01cc05717fa16cc0948401090e32d401c8fab05260f2c48d94a907ca32143ea89b08073121c01c83b905b1121e09483fd8f4659021dcc12907720b4c65a8b770072015c5fe823b0b6614cc47d88af0cca330a1dcc2d306ee29e44d881b7a6221f543a9874f07f904a6652805717fa06bc2d980391e6e33ac3d88129196a10341698b2505761a8cb208c850f1e1e841ef8ce107963134a2a92b90cbe2c2a094c42d0b660aec53c84c08073015c5fe85b314be0b5c41b8b250d320b5465a8833025232941ed8aef28b212c447d83cb115e1e84a2b828300724f5cac441298d321e8c2008b4c80af0734530848719de209425f8ceb097a102c16982cd164a31bc122842301ca1ab42148ce10b1e564c75a8fdf2c062b444ac887d006617dc1dc938d128e32949de82bf036e5a0c04e857900ae0164094884e899f104456744c1ae8a1d9225fc2d5097b32d42438cef0b66037477e8c8507ce5d14b9444878b6612f420b80b30d464f5cbbf83a507420b3424344bd8b660fe43b284b7849620ec1669636896b13f467344b199ce12c448d83f917fa0f9415d8c84896352a467342eb99de32d45fe8ceb096a330c25882eb07d222f427d8cce896333ac65a83e909622c9225acbfd196a33bc673847f15490bae6778cb517fa0fa41758ce708fe52a2175ccb519de0bac27f8b2485d733ac66183e905d612c69b284f3199d0bae32182eb2e8a3cdc673958912be4c9c25884ae85d70bacba28f370c86339cac4896511fa12bc11e807f19e21bd4a2e89691b860fe44d883d714a2123473642ebae8a3cdc3218ce72b12259447e895f264e257444784af047a01fc4c184b519e25174175839d03b2082cb9944b5895e190c79b8ce72e8a56244af932709630e7407282cd18dd12be5ba8b770c862daa24ccb75164601fc6604491af6a31e2247c8252c4512360de82f3137d121e1f78c4083331ab411f88d7144a23ec2498ac28057066424381970055121e0ca819888f721f4a144473a81a0aca238c6710cea0d3209dc13b193111b63518d2288bf17842eb8bd71451103e41a854305050efe3a583fb05e614f4b5f82cf0d4e4f4a1ddc9b106ee04021d6c501106a1c8c20988090c5624f21d3d3d701110bde2b482f72c4507462b181d0873f209c4db8a4a87232d84a4a8b6c871b06bca9b436f91de50921a0ca4500fe32fc81a8cc4867b392c551431f81e60c7cb8243398a0612ec27843278a3619420e3c197093e071a116c7d704590c462468bd128723c8208ec8e71761031643e979e8113022408e8802811313444014075907e0222015c0c524fe01d40158802818b01d4062832706224a02193c67b06de3d1a188c31117bd0c8e39a87910e16208402494ea862319ec08ec4d3098a0472015c0c5219e00ac37184d3098a195c329914309a249cc315803324fa4a0432f833d25065e143c395a10f8a) (ReplayFast.packedGroup 6 0x56c14981e305960c4610c8f8e82b70174306844b02b60c26393825a82b70174a2082cd0c1a0b3c3bd844b0eea0c24ad1805d0112510404982cd0c1a194c31682cf05ce0c441a182550922065c0ad831e862314ac23e82f9284e2f2c53b43098c1a194c316877b00ba50440e983430e4614ac17382e91796509c17c42e38112495490b924f06224942150c76b1352305214ec23d29fd032606482b28127024c863829d210600fc86882a121aa131c18a90cb08b20ab448590c510ee1ed2150c093053a420c33d830909b1024e26290d10126432a14ed0c709aa132486a90d12196180415582a1218a429c14e87cb07520b8c12a8d292169024e29584d304aa420c049852521990c5618a847c86131834262830908fa18b46fc865286131b8c18484c721a90c26863855912022434306844b214604ac3e985d90ca60c24316808921921ccc3c48475219a14e426d85290b06130c013893481270494049408d893210d4209840d074a0234a3b88db0062183c61e408d886a104c307860b0bb618bc46d82d10cae023425e843509320b44164872b0f42195c41a84130b9e183c2798a81019912f621a8413093210341cd44998dc6195c41a860b27fa1e1a246cd592ae6137a21ac60b0fd1103e53c83a683c303fc0f043f194761e1cbc2840f27f90b7639d838307b108161228305040a270a11cc1af070a08e41f2817305ba0fc421a87ed0fde17941c6406380c623ca244c2410ad25cfa0d4c7450351114e198848888632aec50a8ab687e733fcb988d0687972c145908595164d0ae624f810a83432c4c63e8b6317d2321c63f8c350342320213ac3eb0f050946351872112c1078e1498ef2836755bc6ac933715ea4daa081c8410a3503be420822e805318b401481f3140e075a069d0812246127c89340b18496147204ac09519ca06cc02b80b10ad62dd2058cb75012a33940778ced01a61ea44ae89a3111e040c0d98057104a29747528c831df6328c2f883f319261cec7c38383156602c2081c0d301de33b40818cb281a72dd45fd80d303660254672825103c612f2128c1b300ae32cc1c5809519ca15ac28541e38366015c0698cb307160254672856b01de33b40f18ca320ee337c2c785b483c70f74aa540d381a6320c0b38b0281a7092c069953b1945034e5ba81b300ae03bc676870f012a33942b580d3164609143ca83e12a5e163c2148cde836703bc676809519ca06cc65981e317f610a406e84070496102c57f931b262e337c641838f1946121c2c78c9307c2549a0f1c0ef19da0254672953f12be4c9c0d98cb301a62c8c12282cd18da039424c81088367025467280ef19da20940698b23048a06cc5fd80dd1dfa320c1f381e3135a23ec4578b752c4633020f1c0dd1dfa320c1c28b74836703bc6768103812a52e467240ef812a33940818cb301de1c8441a81e307ae105c2008bfb194606bc35189cd19be16440d9938504e9078e07781a58e422baa081c0ef02031a8c2068c5481df2dd404a8ce500ae15ac79b80d31646330424c962312ba223c15d8c831c0e040c0d2942b016e2fec0a28e7e812b034c5918095298a32cc5ba8cc101de3d3402b40ef812a03bc66b84f32986085cb4f8b75022251cc52d87490e425e5cbbc85610a6e01c434b90490f465e8c62a80310572324a077c09519822dd408894c50a7203bc02b86a30db503bea018cb2812b02541298cb2812b034c04a8cc119da10b441380ef17f6164c275882701de2fec0698b23048610b42798ccd01ce33045ba849902ea4fb42b18abd2716015c1bb95c51e5a320a077c42d09e633340698b232b3a126468e8c24812b034c0778bfb2b3a2dd402b8cc1012a12642b6910a81df034c0808095093203bc871410184a632cc0e6964d07d24d1c67640ef85560ab414f908d222a3c2485840d38796034c5fd842d0d1203bc0f180571a3a330408084f92a0e0a946768cdf103e4daa077c0d317f6339421880ef19da0fa422940ef99ca10c40698bfb085a03bc9fd859119be0eb468e8250875b1e8442882ad05c10946218842d0576142a077cbfb07ca0aec64140d384a233b412480d301de0f5c1ee93e119450946a3983f919ca10c4b9840ef875a1a24660856d09fe0942076c249044203b40778a9088631a242b583ad83c6015a128d72919c9078e12883ad19061a241698cb3070a3304672856903c602221d6c3ad07970b4c65943ad875a13fc67243ad8d12078c1e58e3919da05e41d643cb885a33042b48089070a571464183bf1b56328a15ccbfb081232cc1eb823514b60dfc21888fb112a13ec15c857b00ad0ae61a587570572104c67642b9992605cc5fd805707060f2c46e957b0e7610841eb82351042101465996e711f623cc1fd88e50f62099c5fd8ca3296e06bc3ca806500c21a9415c848d18d904061d180571982195c2b6810087970f5c02b88f70796101465941e389fe33043448ce50ad20ddcb988ce483672fec11c81e3057606ca27dccdf17f606c41eb84fb164613fc67285911c32104c0d944fb81fa21fc4578bfb0472337c13a8ce509e6333424c936c84eb08e42c88f32803f005400f8275142111ee72790ee872311ec187c54f00ad071616984ff05ae0b3c0e28c6d19662dd42328ce510660c144ac8927292a13dc66641c5859e119433d830f038a318427f859d1961))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1bb80290a9e14ac08c84f709a2134c1698083017a24549e984c509fe1c9c29280c90b0a3a3c8288b9f25de445429d92fe819314ac48a852514ae16145cf815281070ddc72593d307f220d41a88b5b13ea13b452b8083019102f626984f705a602f40fc83d709fe0b5c04a810b2e522dcc665823f2f1102f616984f709fe0b5cb6481e709a6134405e83d705a613dc27f82d7012a042cb94828b1995020e8b3808304d2076c8dc41f7826e2adc5cf87150b2a164c2b18de6805318f4005837705ae0b4c7d880292c4a2ec40cdc2d70bbe195c74c84d3098a118c5ee82d70cae1c9c2ef860f0bb22bc427b81150a4e0d22014c2d7012a1b2c4c888af1316246427b845509fe204c08589a1197e332c66a84670941002e169800b0eae13fc16b9745183a0b5c00587570cae1344982400b845e0b4c00582d7012a13dc27f819b005207dc15c8ca883ef5d44b9b86ab11f632e466588af0cc9066e5b58b7316d2127cbd34029847e066c085400b8052002c26984c509a203f4987917903ee4bea014c02905a6002c27f863d009e5b24153c2d7012a13dc27f84ad1952042c7578b68845f002c26984c509a2046407e911b212244140fbc6070fbd075619d82b0809f183c16b86530bbe05e439787791f621b7c16984d3098a013c0ea88d920da5e1c17341d584920b4c0b380ed0ec20e6a027c249043e3d2c98d81f7009e0a7c7af839a80530b5c268822f25123a6432b84ff0052149c0ea80888053046426884c509a64524117928905ae4354231860f0ca6036c94284ff04aa00a40ed8089032e2d1a117c4d1001618f41c8400b89a6134408c80fd0a5608bc86a9149250a09540ed80112512002c044422f854e13fc16980571026149411742a78a56134c26891bd22de4c0c0ed84d100ba4c14269916f01fa352213ec6ab0d5a343a134d30b092e4bba12dc64300ad096602b856d2d61093e6bf801125b508ce194874b00225682117d36b15d9050e0a183a484430ddc16b8f4b140e23640dc82cf0dc215fa0ffc3f703fd081603f8204843333a42fa8cc483af18dc40941d5aff6204a0d0cab72952163c5db855f1b7905de21d80a282cb0b5c04a414b813a052c832415f96323da46544113a8a624a4a1440f796f20f9c5b140cd85ae372c6ca86eb177502c61498a22815320d41f840a381520044051853681531b8c07b80cd002238043f48841015202c42f682e70ca502a606680a30732004432a87111c0213641cb852d03f6510401888b105a6094c70087e9028a140c08980a881ef03341cc80110146195438883970a5a07ec1298e010fd251040a280070bae176c169850302261e9476080f709b2139c25d815f015302a4566871f0e29044e70085ed09725a6426c40cd8022028c420896b049e110c15b82150dc6140cbc28a3b28da0332054c49108f612c4054871502ee09f4417820481470b5474c80a310820b4c30784d309a213141dc8653056637bc26b80110fd2044c4b581d70885044e00885d90732094c28184f1044e0b0cbcb9461078e19140d08c788147044c26980a282272104307800705aa00442ec822e8147094c02782d30c7a38043bf83990fd20acc293847101460b54166843f075e3a6401897fb04b2204c7d0811306cd056e04a811398b62c4c1768c80819303246058b4906fe301a064c0c9169e0de45a540c9870a0dec60b407383f20594039401191821b8c008404788220aca008c15b0226004402380c900ba25ac3938ef682b718f4306815b00ba004416989f1008e25ac3bd8443046608640ea94410fa6194c316821714660254409882f2e7e3fec35684f117ce2c4463184c900fe197410242139ff65cfa0eac15b00220b4c31e81d5012a078e5b082ed15f10756008805d008e25ac409877b002201740238443042e18345198652822701743bd8011008e110c10b896b0c1a194c519805d0127204c044404780220fd421e82ad05561034169877b0c1a1f4c32982e71f1e084c25c8221174a1362008c60d0ca600443ba87d3008e1dec089815b055a0aac1eb82d90232032402e870909fe13dc3938bb1012602240ea83ff10aa5b240f18255032e2e7c1cf41e39e3e2b243df41d580ba022431687750ef60b9cab188128023056c16c80c90eea1dec02e860d03aa13fc3e98653022605e4316878f002219ec116866b1c765b2438487272ac62ec4098843101110046306815b01920b640ea86530c5a1dec08c93e500ba078c13482e71c761c9c292825b002109a63ba805d2b45078e0ad82d901aa13640ea815b05b20354b1a82b283ab056c16c811901921dd43bd805d0c1a1f4c329811310aa18b43d187271762024c04480fd01aa075423e84950a561494935913f24a20954192880c83ab13fc06a808910265e5cbfd821f042e14a40f989ed0a4a0752064c727019106263118189184209a424496e4819303243ba805d0c1a112c1b9817f042e2774a20877b02261f4c0ad825b054e4dc422182d90c1a194c08987a300ba110c31684ff2a760ecc0eac2e90e2a04fc92c40c98eea0174306844b06e605fc0c1821713ba1dec08987d32d2a056c393825b054e0f1c22182d909a203220adc77500ba18340ad81d5089627741b9822705960a4c18441d5815a0b24502415b8c1a1f4c22582cf02b624b40ea831082b71834167844b0fa6) (ReplayFast.packedGroup 6 0xa4169837709fe1d2404885b701b615a45a38a8b16d1036e5fc8e331961033601584d119fa00dc01482d306ee13fc30985b6819300ac6b784d119fa00dc231853100520b4c1bb84ff0232043c08d82b106620cec4098c1b043e5d6c1e88bcb1a4902f606d9676807b00dc27f881308c200a416b803d0bb205e4015878105be1de41a684f7098a134c23182d3022a1db45ee90510a4e023e1cd857d01171ebc3a883c1068d00f627f84d1098a002c015803719fa35bc01e85390e92022c76b8554811700a423182d3001603f40c38a7500d30e6c04c8307039d00f609b81f7156e076c2c287c50a4e0c6a01bc0290016134c262811901fa00f402e803700d24bd404f810c80d3046c0878119098a134c0058029005600f406d805d08c6013c01b87810eae03f403482b1023e022a034c307017a01a2045c119098a134c0058029005600f402e80370eae03f43ad808b00d100de845916922d645c401b865f0f8a08da01ec0fd0232134426284d3001600ac0648757019a023c01482d30016131427b811901fa0e6c085807106c2049c01e8b89027a04bc7419106827b4bdc9709629220104be32f87cd2009049e29385250eb5042e01482d307360d2c005860309a61314268811901fa04bcb4087df11464bdc60191dc811f002c301802905a6134c26284f7023203f4845916d006e191c0478071225a18841cd834b0a7e5512066c02905a60ddc27f8dde81931d5c183872713b601a46d083070f8a1c4c4ce88ad017a5dd484540bd860e022e3e28713133a22b49d34069a5f21edc8b8402b80520b4c1bb84d3098a134427f82d701fa00ac32b83a5060e3832015c02900560b4c27f968727ad00ae16984d10a4e14940a1402985a613fc014808909ee00ac1b48812805700ac014808909fe29c405e8aba805700ac03484ff16e501a60158029011213fc16b808b0ac601a42a880bd1bd901a60148089011615b42b1810b047e00ac034800b09a6131426884ff02325cdc47d88f31256066409380c90d56033469180bd156d0326014808909ee13fc16780c8824f13fc1678cf8821700ac27b84ff1bc602f46e840cd8cfe20c420e808903320334024873f0e82042c3e28127188a432c24a84e0824f47c42958b948217451493a91ed08924fe2066c7b90f2649d462c91ec815301940248d7b0f261b446df408b805613fc65f402b80d200a4044800b09a6131426884ff023203f4054808b0ad615a42318461019a4f5c4ff810b1ac204f405a8dcd152e5a7c545822904923bf4a9d848704622204398802b1afa174c0f48530819b13fc26884d300520224054808b0ad2002c262811901fa348c05e8ab7019a092477e953b2b7a00ac7da81a0811702a403484d10116348c085c7b1106600a4044800b09a6131426884ff27ae27fc2a8846308c20aec09e80b3110205ac11483e52d4e095490188f90b22076c4c69141225e316413585f713a5022e05480290112022c05e8b6b09fe154412384d30ace2f94545822904923bf4a9d82cf06be2df412d8ef8811700a404480a91066002c26984d109ee13fc55b80cd04923bf4a9d82cf051a480c3dc808b0ab62dba045c2d717762e5c5da8b851746340404540bd80d2134c26284f705ae118c23080bd0bce5aa47458e16815301a4014808909a6131426884ff02320b5c5388abb015227ec23180bd816a2f7460d85251d32153a054c749011215a454e84631a4602d460d95490a4e364405e406980520224054806916d215a4654406981520a140148247106601a416784f7087223cc9c68b6129b22db2066c089074e04dc6918a8b156d01a616780cc805702242938525028201a412a89d9032e00ac18b90d0819b00a404480a90abe15a42b58833048e0a1426884f705ae10e447d88f311f222bc9c6898d019a34246858d031a021b3c69187490c7a34349e9959301223412066c4f729b232e2064c56d1bc6066468a40a981520b3c06484ff09ee00a4142808301120b5c04a8c6b0332332a064c4ff196102f6517825481530a14014808909ee13fc5e28bb9059e13fc16b8bdb175a2deca6c88c9271a24ac4c494950926274a041c2d71772364c6838dc51b66554446b402980520b4c4d88bb109fe2b2c16784d309ee38e431e819b1dfa5b2440982d700e7084c04a402988c61314269802901060b5c7d881190e965a5427b8e8f002202a4167860f109205fc10b81790c7a0b4c3ab836909a213fc115829f053201cc14781891026196a047d16125c2055c9724083823200a42a7852b0e9613fc27b836918ae4f4c16984d3098a1344087811b0a4a1614041821f1e9602f406481f7173e38e409783b3011e23c2064c11909ee0da474784ff01fa204c5c440bd8a9e131427b84d10e96046c08786151c963a3c1b586fb067a3cbc21b8e390e19020e0a8854f024e08c437d88051c7209ba014c2d305ae195c27f84f71d1e5b4400584d3098a046416b80fd1a3a2f84bb28a7904b604a488692e725ee00cc9af84dd1dfa1aba005c4d309a213dc27f811901fa002c1bb8029010602f416996c913623a3cb6892e9260a443c8b78ef50066371c1309059019902f6268800b06ee00a41c8800b07f2020c26984f709fe0b5c29582d3108a00b411040838052002c1bb84d30a9e0b4c2958083140e06e47a588d906ee1c9c38d826e8107)) (q (ReplayFast.packedGroup 6 0xb4c16b863d0cf613fc04a8b6b197e32a412084ac809f00b408d810f05a60a8c700800b023203f415682cf00d2013c53b805d02a9013e700800b0232013a034c2ad005a045c16982a31c02002c08c80fd027e07144f289770632113a02ec6a3000a27b471f93150805013e0e28a02805b0aec02e8165105e034400584ff02320b4cb64802d17de2d1c02782cf17ce13dc5f88bf30ad20d641db97312fba2fd41bb96250775013e068802d05a601740b2863d059e2d1c5f78be70d5a3b9c2448e48805b01a401682d3196e03440458bcb009d022e01680d105a601a465b805d01162de427f9731123615a456b408b86ee0efc4f4406980ba1654552805d05a62da465485692a7e257449c896501a213fcb6484f7195601a4645842102e6524465682cf18c203ac2de806f195e06bc35a8c9880d300b416984f719520174a9f8959124e23940348371059e3b72034c3951ece11a45ab8c98805b00b402e816501a200e4034808b05a62da45f7958512ba24e4047809106ee32a427b8e8f20a21402048c03901221fe45f7859500722da416b8ca90cae0b1437880c70e1219ec342409197de16545b482d7058a2a6a047cb692b0a25744d185950ad626c46458f870e76508c16d864b07b1022e1698cb680d313fc216830d00ba00e4068806907d21bac5a3406980ba00e4068954b28fa2d1a016c3d701a201740b28069011613fc16b80392a9613dc5a39745095e00b2034c06901170fec202805d02ca20bc068800b023203f408b82cf1ea6318465b8c991aee2fbc52186ad050e1654a9f80c3078a4bac4ac80c111ca0194436934b0dde18749ee406987ae0174034947d00d20f5c02e80d1001652a4b948b47132e157c393959917e901a60688bff07ae013e02e800b09fe52a4b948591156e013c671405d85a613fc65884ff19d2059406884ff2d92002c08c8bf907d20174afe88fb12560b3c6358ef90c7a13dc65f8ccb161e0d6202ec4ff15960ddc0688bf907d20594005811909ee32fc7478ccb117a18f41ac404f8e4e566201ec9e907ba04ea01bd1c712e500aeb64802b184d00b627f944f2e5209f2015c991132622bc47e966728be364a014c5752eee265c2c88bfe801700a427f800b05a60ddc4a5400b80520b4c1bb84d309fe046401b802d0016423401582df22c61254bad402b805a0464269800b211a00f401b802b00520b4c1bb84d109fe33f48b9849f009e065c892852b0a4e0322027cbbf16a22e9c5458bb8801700f4016803700561d5c230846300520b4c00584d3098a0464027806900ba1494393872101161b4442e83270262106430c914f22aa44d48a890850892197c2fb86f3093e1752045c2d309a6131427f811903ee1c545cf8c1b01a615a40cb80b5157e0a7c8424069809e00f401b802b09a213fc298806919fa204c29c8ed680d3134c02780290a6200ac05e803708c60b4c26282d7069a1de416f878102f2176406d90510a26023c5ee404f807a00dc0158029098a134427b84ff0a56149c0278779022a204a027ccfd1ade161438a8b9f0ad2105410c403d806e00a416984ff011600a401b802b08c2118c26984c509a213dc27f8a071e9607e40dd803d017a013c6b78069102500f626981f907ae281c0d5906d1e9600f408c8249005a00dc015802905a60ddc00584f709fe01743be872115c2008c55d8ab702520b3c3e181a11b7a36cc68396af08662ee40ba96d2807b00a408c824909a654e40168037211a00f40fc88d9224a065c048805d066e45cca3a913881230464269908d22ee013c0e39172807b00a401b82d309fe022a016c03700520b4c27f803d005a022e293816707364dac409402d805a00f401b802b00520b4c1bb84d309fe3d2c83681f911b20f5c045870900ba1df43908ae115762adc48d821c8117134c01e81f9140e06ec0148f4b006e00ac2308463098a134427b80bd009e35bc06d806987621d242ab819d05de17ca016c03d011600b4269803d011600a408c906d08c641c47a584ff006e01a4124802b09ee02443be85250e42008c0eb96e28123134c83684ff005200dc08c82492a7200ac00584d109ee14c4027852319fa178c55b84830f8a355418d821b06265b6a045c0690052046401e84d301da00dc015846305a6002c26284d109fe03f4295852702ce0e6c0278cfd156e1f2c3e2808b1f0a4ab48748033025d022e0f6829f1ebd01a601e802905a601a429381672d1101a6015874909ee0ec401e846108c6134c26284d11e9641c40fc8c1b0aae120429282df0be602f46b782ee807b00dc015802905a6131427f803d0a561494393872100d25a2409b81f703be076c368844080d300ac01e871b0e4e149401482d3006e1c242308377098a13dc27f82d700d2022c55d8137083a209c1f495fd151623cc47a899914961f443fa878f0fee16ac2c280a9015a37645ea8df50332344a045c2d32d1101a601e802900ba033201ec0370056118c01484d109fe02f401e8781011601a455b82e118aa043c08d8271012101a601482d705be118423182d3001603f40c2905100d1022e01482d70bb205e4015878105be1de405e834d006e118423182d309a6131427b87b101b604543b68bdd20a2149c045839a81b713fc409409183aa14c201ec02b017a00f401b84ff1ade03242828813019a00ac2688cfd006e) (q (ReplayFast.packedGroup 6 0x32a465c8b1b1cbe392412186ab088e5044ba8408189a225dc4f28023013a097201cc6dd1c02002404a82a30d421a8c2688039059a3bcc28180812e26020c5e582f52ebe03c2041c01711d6096c2d6806a81031b7433d8ca915b6397c4fe8e4880731b7404a8e010cf60b644b5803918c62c6c65f86ad15a23bf456b40399c0225ac0408083007231ac0478b728073091401c40839c0225ac36e80950cf61fc43fc87f70d5a31ac6388083180a015c12d856714c6083400b408384962f9c5b0901f0106527a040c6dd012a2c443568080811f039436e80950d5a380433d8ecd073a015c43f8351132233a441195c28107076410240398dba025470090190071020636e80950cf62c8441786cd132222bc1828af8807338e401c4079897208ec66e403582ae437200bc03524b6380495e8079010201e405b803524b63804262801680f345547a184d3252d00d601a9297010611e40794035810603cca2090e5032a00d400484d1257a134c8aa84c503f24adc34192a316a227ac57b865f00f2023c9558525257e1fa43e28b5e811f027c092950f02f5020ea20837701064a5c87282092561020e295808281170d143b1854c81071d8c18740818d724a5a039ccbf19522b5c5e694a880c3029c5a3405d95722ecc6d9856b0a1200dc6da404f96662bf201bc1bf0e02548410b94a2805b02dc07f81f303560182015cf4f2c49008e44b96c3093a3f2200bd2b7257a4a8c0ab9154801b05bc0b88856801706bc03040098236043c08b82d3005a002c08c80090022003401181bf046200ac1cd8363030e060c27b8e3b15060a7c1ac8017148e2a42015c00b022e013c00684d90952093c27b81cd0012004416782d3005a13fc08c80fd006e04fc6548cb906b6318c65f8b6b286a5372011c02d05a6008c167802b032658945d8800d039a00240088117009e002c08c80fd049e00dc0aa402b8046003400480110236043c169802d001613fc08c805d06b25f74015840f0e361c340e9809280bb008c169802d09fe04fc049402b87fe06f4ad64023801a046ca9d811900160024008811b05a600b41d2877d00ba003427b804f022e043c167839b00e6008c1ac84ff1c7e204c54a400d80ba0b4c01684ff0756002c08c80090022003408b897306b200ac10f8f53009e093c169805d005a106414f811b021e4f3c455887501021eb472683d51a62061c53280fa8103046c07e80fb0182139c04c8d8b044900ae027800b001a093c169805d005a106414f800900220b3c08d810f022e13fc08c82d701fa08c41e188050056074c1d5835912e657d43ef897d0102204cba284ef0a72306c2d58ed723d900ae169805d005a13fc004801100160464bee835907550036004801100ba0b4c016800b09fe04641d996d50755002604782d3005a00ac004811901160b3c08d810f00ba002c27f97dd001a0d6404181ed0755020e08d810f059e00ac006823105a600b41cd97dd20a20464005800906b2022c500804f002a045c02e84ff1dca0a14048803113da09fc2f08b3116ba13dc55d8e4d0342020a048c4032c6a1362047c2d3005a00ac1cd8009009e0e943a5808b059e046c087811700e6023c10f80910bce2b8c22f409185a600b400480150236002c27f81190daa204c1ac8a8e811f0b3c08d810f022e0174169804f005a08c41ba808f100a3b9477585e9015d023e11881ed077a0dd2039c541030e31044028230805700b41698009002a13fc047401586ee153c53c4009859e0b4c01682d70cae01cc00483771762074c3a586a6801301cc016808b059e0b4c0058119005615041cd80890012282c00a8c730936048200ac02d0c7a0b4c27f8d2f002a02443e382a6812301740168c86802b00b4005811908fa18b43b384f70e0e412400a813280130b4c08c802d059e01cc015854107360b5c0bc804f0016093c31e811700ba13fc07e80091bf634fc54c8d3d1a5a350467a87cb1dcd00263458c730242143c22d8009274100ae03982d70cae1d5c08c8117001600b40458f530c7a0514167810f00ba0b4c27f80db01120e6c3bc8ae901220fcc5558fa31f4234ac6998823232a264c01588fd03da2f3c0b68de881231f0479d96fe80e70b5c0bc802d0116046c0878117009e13fca9a870d100a08c40c383630126046c016808b022e013c16b8179021e1c3440295350462061c382800b049e18f416984ff023230ac09f8813147e5bfc19084f7059e0b4c01682d701fa01cc5c191c6811f02242a797448117002c29b405d805a0174045956080bb0b3c045805d005a0b4c53c800b09fe046407e80890022023c0c9974302a9023e27f83a681171c8402e4069874e4cdc1ac8f3c80bb0b4c016805d011629e202ec4f700ba1ec4169802d001613fc08c82d701aa5e1c04783d7080201a41d283a70cae3dbc28f80a9058a5d14ac0408f809e1fa202ec7b1009e00b427f805d011e13dc06a80690fd20e9c2008f6f0a3e13fc01682d30016046416b865701520b1464a898301222f6c6c482391ad102a694585af2439024612d8cbe811f0b4c01683a501170174034c04f106a00b400584f701aa30dc564853680bb2584027c04f0c160a8c700802d0016046416b812b02f2112c169805d023a074c10f8217044e1c3400882ad2f0a0f4a02ec2d7009e1a5c02e81190016380423e405d809e) (ReplayFast.packedGroup 6 0x18a43168a3301fa089c0a1403f803a11ccb4f80070761003e0078004803303640fe400fa882006470082ad0d261a8400a8357001d006636e801901b500c60b4805080331b7426380d50546109a00ac7271082028c086400f855a0abc040400982ba2dca003c21f28ca03aa002c0050dba195c00380050c161b740048e010d2e1764077805301b5001e00280090dba380400395a10e8e5d22003c357000b001c00280091c02153c36e800f04a6220464a815a801f001400a40079c020024003806c800b510400484d11fda38042a780070dba0b3415182af055a3d4c989808b192a09944558909001e1a8c002400f8a9e15141ac806b08d22dfc044926520ae434a004c2ad0d461344700800f002200c401f88090dee4f4c004400f9c02003c1298611000e210439882cd14d20062018ce01000e003c12982a3065a51040088e530886085401f84db09aa131c2c5804306b213a436082831a321d2401080311269010e13c8715254247dc8a986bd252900fe00786dd04a60352007c6a30c221b7400780430e62380c37c88ef09a2017c27989c90906380401f8b7f1b51017e36e804309a2184439888ef0df2003c422944101aa1b042748359007f5d9c01f404380221b7406d80430dba0a8c00780828087380472593d3107e0bac288801c802b1b7406d400f800e380423486110dba1a4c095836d266e087c10b822702fe003c2f186f9002a0dbc0b284d1126a010c1ac8f3d007f001c70082a3055a001417140158dba3804ac780111c9604ea007c611000e380434981670255001e003800f0602178c69886dd1c020054ba4854e802b00540038e0100335d141be8088802b001c00783010dfe176c2f18d3105fa07ec70082532b42503415182ad13c6087c2aa8014801f003c010800705021784bd5827b03f600fc09a86dd0526020c700853100ea095a007c00f026a001c0fd84cb0a5d003e26882a3055e001c0e181351c0204e4a208021004e00640fd86dd00d204541ac8f19001e0b2c15680db00be25ac35086930d4600a405f81031c3e2b4c1d3411582725104010800703f6380408a847d0aa6306c77f4115800e1b7432b8bb1055a028a034c1351c0251040038e9516d602241818254802b005404482591d71001e0038e0100d20ca40bd94c30d1e04540b5821704ae0dca0bdc0071c0201a4194950d02d5059e36e8167003905e6296829b0a6105ae70084d1098e13cc1b48ec480d338041198356800f05ac36e8e010d42001c22588492c4a087c10b82270e0a0d5c51d813a800f1a84349816b28821b74700854f02f2001c0b3968b26d61344034400784ce1a8434982ad2882380416681b3000d05e6700854f055a1b74b128813074e025402b840f1d1237cc32182cd02b505ae36e8e010c22004437d86a305461d7c9e98e4b09be0d3c00e81672c4a2f5c03580da82cf09dc06d408381aa020c77940f98b725e7a040c0810071020e263863280a7035435f80f9010500fe17e82ff00424092009c42301ca014a004c013007d001e0048006810700240414037802600da0afc00902bd05960098e1282b700240ad415d8012078a0aac0090921040e009810281df004c077415380120f2a0a8c00914d9050e00483388283004c0be413d80120be206bc01301ad04ee00488428087002402141378026057205fc013017d04ce0098a7a82630024579412f8026150a095c0131de104a60048956824f004c52a4125801227ca090c0091cb1047e0048f64823700247bd411980122a3208bc00915b50456009869c821f002450d410d802625d2085c013061503f600986e8803b004c00e40fb80121482078c0092ce903b6009952081d7004c53a40db80120b6206ac0090a05034e00489d481a3002458e40cd80122c42064c0091625031e0048b148187002458240c180122c6205ec009162d02d60048b1a815f002459040ad80122be2054c009164d029e0048b2e811b002458f40138012004a028c46300a100a60148ce3132e3372026c44b00220232022cb47079e353a005c41f001500fe30895470d6e08b201ac035009a011400b80a711562424842803f03ea4382026c4d31e864362022c045006b00d486c4045808a0044874804d01524312026d0851c021ae48734045802243a402288c10eae3cec85b8e4f060e0cac07980dd009a4102054c3211c9d029e2fe85cb279e421204cc52b2da900d626984d1098a4214873803521c5024e1c3805680bb134c6fc404f85aa32a402784fd197d013e027805d0dc63d8202ec05d2e62013c2d9842d0dba4f5c27a809880bb10b41bb97650dc63ac2027c009106633142d9842d009e5d9448d97310b1e4f5c27a95191b622cd41a08c24809f10b441e874b009e0ddc09f86e32c35013e662891b0b1e32f4b988833198a246c2c780a70b661b0c27a804f00ba024c40940a78b6610b403940998eaa29fc828836927360e94550977e812703f40098c2512362a2c1a0803717e102469ef94ba809f025416b8ac5009e00dc59a408f87120222016c145031600b2040c0090102510413386dd05b255bc003c6dd1c02025433d800709a21a84351869306b2040c6318b1b084a230a040c2c9058e0b341518009288238043508693010206cc041c6dd09e6210a040c6dd0cf601c40408adb09a223aa040c6a30dba025433d83070102)))) (q (q (ReplayFast.packedGroup 6 0x3560648c791e9a2d8a02ec4f30021010e2b68088802303240088c5b1902025441780e516c63e2c63c40378086051c2664011859a03540028011190200dc63f858f190d00de02e8fad173231dc06a803701e63204b948191027d03ce6409731032205545c28a6b1a7103566408c77190a1bac5b1405d990203546434011812a3204a14896511fa0b3463b869f14f2320404a82cd18ee4d9c1eb942912ca23f4079869f06ee2e647d580112dda0172008d3d300225e12079cc81012a50a44b288fd059a31dc9b3869f07ae069453c409b81364b02021d42912b64e0c1228043029a113204dc73b084250a44ad899912ba268c46e888f12b220bc2b5838310963b1ca1182dd2ca21bb4091807b0c82402445b88b51112261c46881590e2e0bc404d8fe681df19f4077882f113e2274435892301e6553c2a380e1096503cea14895f264e2564493824501763dc47118e931a424db2077c63f0d524baa075c7a12c8102763e4876880c705dc4604027804e1c8439694c5074a009c00893470d460444a6287210e5a51cc3d8806303963cf4a20805925b629dc155829f009e3d4c15a809d08ba479c1c09266813b242c48288ad2726027446a85cb251102762e591ee80c75104013801109e60444a6287210e5a0d647478b7f1e89009e41c811109e6018c01386a315d60aac61b4063822214dc57584f3022220e4a3986a308265a645648c3680ab10243f4403f8f961f2401f403380c65172009c895035e0784005400d905e30244af898d264e2564472938d12ca06c42c8824508461ab40728013057e4ef418e81072b8658fc02a8621013a02ec2fb800d0065036e41782f681b308fc21c88f7111e1a44acd40d598ee52e45f4406f84b60252001c00300dd02560018094817f000c09e402580060092045c0031e6d020600182c480eb000c08b407180063472029c0031b49013e00180da8057000c06a402980062f8a011c0031ad500863e3801680071b8c038800305760b540118075004213f44d884b500d208a45388083017e2a2c65f4023804601d401084fd00520e9a011c08b004601c4001c0031df900a60c387550aae01d40154023a88213f4011802900420b54bb2805300ea3d52011c07509ea3a3c0278023098a1b4404084fd004201d4b1293d7009e015c36182d505a25b24b788bcb15122f84b948c9f17de290c56f408189fa13d403a8e8f009e008c26286d10042015c13382d505a25b24b78808117962a2406c8ccb196231ac7cd88c7015e23e4a9640d98fca5ca4510402380e20c1c00186dd0d863d4c011897b1c1e097c4bb87cb053e23aa05fccc516f201fc0544075804201d4144408b857601c203ac071004213f400186dd09ea1b9436b807507ae0acc0458a7f27ae0aec1b295190ea1022e27e80710726013c1bb84f5057603e2041d74500ae057cb98850d015d01d602786e300e251041c98377004213f403a8035002e057c24f8057024255942864075809e13d4038839306ee008427e832f14fe104c07c407180e201d4044802105aa29e203ac4fd00425d12038c2d500420e9202ec0290105008616a802080a701d4b6640218dc61b5c41e84fd0042131402e800500e2153c9e985110c2a14ac29282eb00a61614045807307660a7c01494411a49022e00182a880e3017406c800500421b8c36b84f5107a13f41bb808b073603e46b788130a2214942378a8080bb1b8c36e8cfd09fa13d4077805d01e5008637184fd004215f407584f509fa02fc02ec37701f22a3a010d4411bf20084371835901b1008641e86d709ea01c4a208df90736022c002874b0042300407e805d0302152207ec7510cea4dc4168812c8043121454180210a9215741e3805c81f33e0c07c9731104e332c5b98f63015d03e66588b69001e0302079c6e31c7103be37184fd01d72b6440940d9809e0e6a040ccd900ae41442b38d5a80eb020403a92ec817f51046fc408b9b760e92043c0e302110176516800389161b8c00184d300ba13d416a83a3074a013c1ac851915022a0a041c3b3185d020624f849321f101d68898495260101be06d82c1008f03740234069a882016602c90c700d2134486a406980b2431c269908300b2431c26290d102ae432a02cc4551e86431a028c0f3095600d200cc6ad01ca108c122966701f23a84176801912b2259403b807b271a4ef44d98661013a0034bdb805106a5003603780591eee003445b405181ca06bc0d682028067198404e8033010e115c4308865269e22842bc82230521013630e85d480871654a14895b13324e0c4ac88e512ca209420f8fe7269606bc0f2879526b202e43e886ed10a6004c03a8058800b15f40028e0104a21c841708cfd008601a4735839b009a118c2308fb11d32042c828833502f214c45648132809b38043908e6b19fa069441a85370db601440268c0080eb038c0a5406d8ff22892002c0051a4501ae0ba803880d3069420986e30e4220d417d854e80bf0e1448d40538dba1aca028c1a908a5010e097868c807f510488d40018e7e000201cc23d0bd500c611a95e4803b0e2c0f5400f80fe0632003c005001e0a8c15786930d42510409380310072007428a969f000e5a3a01cc2ad28820abc002803f007200c400782a30dba18e4bd8800701a900fe002944100621a8434982ad055e0a8c00786dd007e) (q (ReplayFast.packedGroup 6 0x31aa014c04f019a091404a8a3900822f9c01480570086004402a8c710e1e165406a8ea52cf20faca5e8c5f0cfe0244634879128c203bc0898c6480ab2d840208be7012a20bc0758c691812256c9c185910086004413183fd18bd010e2d98007008601546384043860e00a402b804117ce033412280950b2a035462f85f118ba026c5b0404196c2092c01480572b0a25744d184cf0022035c0748c5d008212dc6384041802200a402b96a118ce54ec6204029809e03341228095105e318c0808c7100522f9c06a8c5f07ea2d84a20949f00fe08140ec8034805304046388c63019a27c45b08377001d00866628095004a0fb40108768804702d400ec009118201b400e809504b6015c0118029008202b408c804280830024036801d1182025412d80570046006c41480271e9a090c5bc8041010201849908eb7016100a600d8057012a096c1bb80291e9a0106b2480b08053025428380ac804702544148027080a0b341ae80172fe60ddc01180ad0152031c066856d0e761ab405587bb0d91008e04a882900fe2de45b08b6508465e2c356873b131602144d18694803b015c036830728820024460806f0082446403880591c02445c011804f00360e8c15a801d00521f1c00b82ab053e5d62014c01b015a01bc01380292c9213cc5e4401d869620b402c856d003a08fc4cf8c15114623dc99688cd111e268c30d81a70ee243040b8873706c209cc852402380de2304a20807100b2380488b8041223201b4004802708760e4c01a87c7059a2de4011823d0151008e037856d0046025c41480948047008c0538f5719f501c6036800906ee020c004806f085a0e2c0388119287602c2020d4410012009c0208377014a25ac01a801b0102083c1f48060814b00240368041014a0ddc03783d706ba006c040807100c222f4058c4f316d902961bb838b01070d7400d404180de01b4183944111820164700833f0666445c84e90c10c060104091826511562224052950280db0024a20806d0106016412983a480db020c0088009004e025412d80570162006c05980ad16f2090c387806c816715b403f8667015102c6129800881070044004802706ee29e406b837d12d60b341fa826d012a2de402b8b6116de1c3c2f740099182015c037944100125d0c88640098106014c02b806f012a0b340949745001201fc05784510199020ea20805300ae01bc46096c90036024c5f08c15010623dc8698919074a0e8c1838e4f094e168425240938036159c37594d12e520ddc53c89b100c20fa41ed830d036e2d9a036c06d0541014e029805700de024c16680b1012a5d14004807f015e033435684888163510446083f90852133c06b8a452225024ea20805700de2304049856d221a01fc04a80f10c6202ba049c053059a015c03780952e8a0022029c0570036014c0409441026223ec43f808300b22f641d28093015a041405b97128127230403780812882020c02c83a517b2005c0039117003603ec2b6876f0f8e0d547c140818036024c01b405f812a017c05685690169017e00d808100be0ddc2d9883301621114acd80b701be3bf41cd936b20a200ac0fc8527017d00ae1cd818720a24dac0088007016e51040f683ff267641a4292802a8163006c1bb891b0b66133c06483a504a20d0202fc01b016651042d984cf00220324058834126ce017c07b40b1802202cc00d805901620e1407b40b1806a01641ff96fd176102062d9881280770a4c02740398d564cc201bc4cf0021006e654801b006e006c3ab80811182057c07940378ada2da200dc05700365674658801b039a025401c8cb710462da452180c1195208147c5949f0076038c07084cf2c760524008401b812a03045218b690036326401c8cb717de2f2c01b8cb100ae03045b4823d012a13cc654815f2b1e32ac2e6821708ca5e5c1b84037835e208c2ca8893006d00e600280568037015c00d8039075a32da01cc0951046006c5b48057195203d4658959d17de00e42b182a5195900e604a882301ea32c40278057107e0304654801b0f5a07245b49769016200440a780f9007253a40b6817506ee0474656848d083503e606080e709e632aa07ac0c11952006c5b48569040a3e2c07c80e5002231840a78fad17dd006e6578b6900ae030404a801b1956039c07a8cb1004e567465b8bef1046164c654815f28820e74a79910a81eb025400d8cab0182039c5b4882f1f1632a200dc01b09e632c200dc09501ea006a07cca430182025410083fb018a318207ac15f08ca02540608ca916d215a4417962312ba24642518455293e02dc2d980bf800e00aa00dcca9018220bc2d980f500ae001465b8b69091e3e2c4ac820701ca251c63087eb017e12a400d8cae81eb057c65480c10ace01bcbcf895d12323d0c25340f3a882443202dc7f90d52016a037c75700dd03b65b58cb9053a02d2015c47f00550156396805481af145c00840a38146230206ad53f12b626649c1895911ca16543ca83e311264d2c22693d100220b6c0a28709080a0d1a064c1bf298e085ca5180ec80bb03d406b81608023004402e825318ed01263ac804880bb035464280112b3a31e404a80c900ba1e342168011004e0eca03bc0e70d5620c4121841d11f623cc47c887f125626349b684e52afa01dc30f867f0cfa1754324879112e20124486873d08ed) (ReplayFast.packedGroup 6 0x5c03f8cbf198a2924012882f0eae0b3420389f1071e00a40088377191a108c35685ed02e6000465e95930f2651ec457804b0cfa19fc026400f8006102c00580050082025400982cd080e27c41c7802906ee006400780db19d1003e07280950d5a0e7443c938d057a0a14008840b07c2003c65081bd03fe03740f840198022000c1258005198a0f84a9d8c9a8027000c0518005012a015cba2801d197e3314012809d0041002e12980038006004cace800b0026000c00d800500820254027801f07ae0ecc5e58293005e008c5ff8c9713d205cc27180188047004c00d8041047e025400f83d7000a0ecc5e5804f052600bc1f48beb06fe5cdc47d887f001605440828069016e3804159401f8016000c00d8095003e2fc49b284f317e5007ea208041000a006c00180130016007c04a823f28ba23e44c6804f056a1d5c27980231492015465c4023812a006c020823f0026517447988e511f621fc47b888f0016000c03f9365073a01840828087006a293c105801101760fec25f8c9d191e357c3ca934b085e01a40cf82e51c02076c0a59114803f02546629365003313cc668400b8026000cace80b5009e010400d8003000a02a408f80c3012a08fc009945d11f6225400c80110e4e12fc0638125001602342c980cf0a6a299a005c173056a025411f945d11f6225400c801111ee237449c888f01a60a9410080d1017a158ca9181ef291e1e54217800b00fa0b94a27846b0142016a00cc0951062053c0da808d054a074406840138046004c001824d00ae010400d80952dba23e44c688fb125621fc47b888f11e63d341c5823f106210740028cc5079e326c27980ed19721aaca298e9326da00e4032809f00f600b43ae8739052e05bc0d1401380ae010400d8f4d17e2010402b801b1e9a0014662800300ae010400d80951e9a0e2c009964909e632e2009c0950082006c00180571e9a5b7447d80130cfe19f4524892b10fe0e2c2d98831083a1b1400c84c109e6036419180ed197203fc05c951a803323d44cc88f3083a1e4c0248a2a8027006c1f484f300e9000e020801b000a000c00f80af0026015c7a68cbe802700140208003003e33a400d8bf9264223ec44a83e9015e08fc0138011183e053c0da8cdd003232440158ca10832014400995190f0900ae3ab88f9131a23dc4478a59015e025435a946119aa332c7ad8054803301040028003003e2fe4674801b264223ec44a8011036a33740a78c1f11e64e34057823f012a0d2c0b9839b0056095400c897f1411009e00f8ce900362fe499088f3271a23ec44a83e9015e08fc04a8027192205cc0158019085630d466e8aa90476299c47493730176051c07180e70d7500ae674932111f602bc04a8a4d194210bc005828501ca039c0148c47199608ec77982110c65009e00f8ce900362fe499088f3271a0fa4057823f012a1d2c1ca8027146a293465082db035e10bc2348033050a03940738029188e332c03c8426804f0fec00c802e803f006c11f8095004e0e141c5837f0022015c015811f003e22eca2e402b803608fc04a8831005616fc9b3895907ae2f2c9c68019005e325ca5c8bea805f0bcc4e3821f079900ae04a8007003620c439380730ad2081403f972903ba00fc5ff4027803608fc04a973711f622bc3328072803f006c04a823f1062054c2df4003800e006c0028095004e0f5c00f80af1756357406e80030d3e23cc9c680190565000e003837700062b2a00fc05f004e03741eb801f0076001c159401f800a009c08d801b00821bac02b80dd07ae001c11f809510625cc42e08377070a00f44ac8011271a011c3a58285277a00a400f82c1052a04dc1e44003800614f2013c0950036010441880270056048406c807f151d00ae06e80270036010404a84cf009e0504a20881300be02bc65f807f006a01640158444804f010400d8385006d00661428293277a00a2006c0e500b9001615d800d003200141d24019801a00bc20083d70082004400d8385004e03c404a973711f600640348043015e2fe4650814f0026063c0444043801a0104008801b070a02242b5846d00ad00be0068041034a015c1d2802f0ad6010a017c1a5004e002465f4019882e0694065400d896e0104013800d17f2040406b8057011600440a780f1000e025416680290d5a0fbc8c3964119421c243c783df299a019c66a8c91005e09b2006c027000e0fbc25b8101004e002402b804101ae15ac20680450742003400c805d859a00a2006c027000e058ca7286730fd21c2404a882f002203c40a794cd059a0254014802f19a60344529800c803302540618a190031011602080570ad6035c044404180ba0254056804516e601044f7806d02022de40318b472a7e03545b3806f859a0fd443e802880c70174036810116f221045b59441012a01145b9882f080e27c4166840b00220ddc0318397116600a45b28b670d5a0f843ca952b16de03746f780992f4101760228b73015a025400d8b6b00ba5d0c02b86590102024a02ec01b008a2dcc00380ad13de02540028b7929722d1c02f972907ae353c07b80c500520a4cb7681c11016017400182ca808b094c04a80ad16d6006c02293650161011600d802716f20fa4022406d803a2daa030c07f073a082c2d8405580ee00e2021c08f002101061228241015900a6027802904a6))) (q (ReplayFast.packedGroup 3 0x104005807f0002000ca208005173600d41fa82cd008200045fc8011029e01fc0348ef7005209b40728cd5102601aa006c00b000601040068f8a8017000c420804101e2001c0009441000a025405480af018615a406a80bd059a0fd401480a30d5a1224005800f002a00441f58275021e02646fe401587ea210422182150027542c39396310029003e0208003000a02a42b4800b012a208c182895d127201a41da8497002217c4063948f0a660342005c37707320ed400840018006010404a800b000202bc05a840b00a627c41c78377018e05cc506814516050006005804101e251040018005012a102c051800f006a) (q (ReplayFast.packedGroup 2 0x2fc4524953f01aa01bc64d4007800a02540038ce9105e0032003c041001601fc00094410006001404a8823001a2fe4003837707320e5c0088b9b192200d40b983f500622934650888d11ca0e32003c001012a208c0068bf90082002c03f80031082001ca20800f080a028c01a844307c608540098ca0801f) (ReplayFast.packedGroup 0 0x18253008203c40008003000a002c00380088017025465f80b5198a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35586 : (runProg 6 (evenMask 217) (s35586,get4 s35586 0) p35586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h76 h82 h84 h86 h88 h100 h102 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),(R Z6586 u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),(R (R Z4084 u76 76) u100 100),(R Z7449 u110 110),(R u15 Z728 15)⟩,⟨(R u86 Z1535 86),Z5088,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2547 49),Z5872,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3399,Z6713,(R Z162 u20 20)⟩,⟨(R Z967 u84 84),Z4454,(R Z7680 u108 108),(R Z967 u84 84)⟩,⟨Z1811,(R (R Z5231 u20 20) u84 84),Z1811,Z1811⟩,⟨(R Z2774 u38 38),Z6063,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z364,Z3632,(R Z6858 u108 108),Z364⟩,⟨Z1285,(R Z4747 u76 76),(R (R Z7843 u108 108) u110 110),Z1285⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5465 u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2955 113),Z6252,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3814,Z7074,(R u79 Z551 79)⟩,⟨Z1401,(R Z4967 u76 76),Z1401,Z1401⟩,⟨Z2319,Z5681,Z2319,Z2319⟩,⟨Z3115,Z6447,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),(R Z6615 u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z4148,Z7577,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5135,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z5979,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3467,Z6747,(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4522,(R Z7708 u110 110),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1839 u40 40),(R (R Z5254 u20 20) u84 84),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6090,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3666,Z6891,(R u1 Z411 1)⟩,⟨(R u18 Z1303 18),(R (R Z4780 u20 20) u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2128,Z5520,Z2128,Z2128⟩,⟨(R u106 Z3003 106),Z6290,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z587,Z3858,Z7119,Z587⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4991 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2401,Z5731,Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z6490,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u127 Z3297 127),Z6664,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z765 15),(R (R Z4210 u20 20) u84 84),(R Z7618 u108 108),(R u15 Z765 15)⟩,⟨(R u88 Z1650 88),Z5167,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2658,Z6007,Z2658,Z2658⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3525,Z6815,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1156 88),(R Z4574 u100 100),(R Z7736 u108 108),(R u88 Z1156 88)⟩,⟨Z1911,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1911,Z1911⟩,⟨Z2855,Z6124,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3726,Z6974,(R u65 Z452 65)⟩,⟨Z1333,Z4894,Z1333,Z1333⟩,⟨Z2197,(R Z5550 u100 100),Z2197,Z2197⟩,⟨(R u63 Z3036 63),(R Z6336 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z656 79),Z3884,(R Z7167 u110 110),(R u79 Z656 79)⟩,⟨Z1482,(R Z5030 u76 76),Z1482,Z1482⟩,⟨(R Z2479 u40 40),(R Z5781 u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3190,Z6532,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R Z6687 u108 108),(R u65 Z115 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4247 u20 20) u84 84),(R Z7647 u108 108),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5211 u20 20) u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2707 49),Z6030,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3579,(R Z6834 u108 108),(R u15 Z302 15)⟩,⟨Z1241,Z4698,(R Z7771 u108 108),Z1241⟩,⟨(R Z1998 u40 40),(R (R Z5305 u20 20) u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2903 88),(R Z6152 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z495 106),Z3762,(R Z7004 u108 108),(R u106 Z495 106)⟩,⟨Z1369,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1369,Z1369⟩,⟨Z2250,(R Z5615 u100 100),Z2250,Z2250⟩,⟨Z3085,Z6418,Z3085,Z3085⟩⟩,⟨⟨Z692,Z4026,Z7415,Z692⟩,⟨Z1507,(R Z5054 u76 76),Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z5832,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3224 u110 110),Z6558,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3253 127),Z6594,(R u1 Z8 1)⟩,⟨(R u15 Z734 15),(R Z4104 u76 76),Z7462,(R u15 Z734 15)⟩,⟨Z1539,Z5103,Z1539,Z1539⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5934 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3418,Z6722,(R Z166 u20 20)⟩,⟨Z1038,Z4470,Z7685,Z1038⟩,⟨(R Z1815 u100 100),(R (R Z5235 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6068,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3639,(R Z6870 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1290 18),Z4757,(R Z7848 u108 108),(R u18 Z1290 18)⟩,⟨Z2099,(R Z5470 u100 100),Z2099,Z2099⟩,⟨Z2965,Z6260,Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z3826,Z7097,(R Z562 u76 76)⟩,⟨Z1410,(R Z4973 u76 76),Z1410,Z1410⟩,⟨(R Z2344 u110 110),Z5702,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3121 u108 108),Z6455,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3269 63),Z6622,(R u65 Z29 65)⟩,⟨(R u79 Z752 79),Z4172,Z7585,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5140,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z5984,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3493,Z6783,(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),Z4536,(R Z7718 u108 108),(R u86 Z1112 86)⟩,⟨Z1871,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z6095,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3684,Z6899,(R u1 Z421 1)⟩,⟨Z1307,(R Z4816 u100 100),Z1307,Z1307⟩,⟨(R u106 Z2172 106),Z5529,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3008 106),Z6310,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z591,Z3864,Z7125,Z591⟩,⟨Z1452,(R Z5006 u76 76),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5749,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6496,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,Z6670,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4215 u20 20) u84 84) u100 100),(R Z7629 u110 110),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5179,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),(R Z6012 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u86 Z276 86),Z3542,Z6820,(R u86 Z276 86)⟩,⟨(R u88 Z1162 88),(R Z4584 u100 100),Z7740,(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5287 u20 20) u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2880 u40 40),Z6131,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z462,Z3735,Z6980,Z462⟩,⟨(R Z1340 u82 82),(R Z4907 u76 76),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2212,Z5577,Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6343,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3903,Z7172,(R u79 Z660 79)⟩,⟨Z1492,(R Z5035 u76 76),Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z5785 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3196,Z6538,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,(R Z6694 u110 110),(R u65 Z126 65)⟩,⟨Z934,Z4364,Z7651,Z934⟩,⟨Z1771,(R (R Z5217 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u113 Z2727 113),Z6039,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3593,Z6838,(R u15 Z317 15)⟩,⟨Z1254,Z4710,(R Z7789 u108 108),Z1254⟩,⟨(R u104 Z2009 104),(R (R Z5309 u20 20) u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2914 49),Z6159,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3767,(R Z7011 u108 108),(R u106 Z505 106)⟩,⟨Z1376,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1376,Z1376⟩,⟨Z2260,Z5647,Z2260,Z2260⟩,⟨Z3092,(R Z6432 u108 108),Z3092,Z3092⟩⟩,⟨⟨Z703,Z4046,Z7426,Z703⟩,⟨Z1516,(R (R Z5059 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z5855,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3228 u110 110),Z6563,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3257 127),Z6599,(R u1 Z16 1)⟩,⟨(R u15 Z739 15),(R Z4114 u76 76),Z7466,(R u15 Z739 15)⟩,⟨(R u86 Z1543 86),Z5112,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2572 113),Z5955,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3437,Z6729,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4498,Z7691,(R (R Z1048 u17 17) u22 22)⟩,⟨Z1822,(R (R Z5243 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u86 Z2788 86),Z6079,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u88 Z391 88),Z3645,(R Z6877 u108 108),(R u88 Z391 88)⟩,⟨Z1295,(R (R Z4769 u20 20) u84 84),Z1295,Z1295⟩,⟨(R Z2108 u42 42),Z5487,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),Z6272,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z576,Z3831,Z7108,Z576⟩,⟨(R Z1420 u20 20),(R Z4977 u76 76),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2352,(R Z5712 u100 100),Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6463,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3273 63),Z6627,Z35⟩,⟨(R u79 Z757 79),Z4182,(R Z7592 u108 108),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),Z5147,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z5991,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R Z6789 u110 110),(R u65 Z237 65)⟩,⟨(R u86 Z1122 86),Z4544,(R Z7724 u108 108),(R u86 Z1122 86)⟩,⟨(R Z1893 u38 38),(R (R Z5264 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6106,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3701,Z6938,(R u65 Z434 65)⟩,⟨Z1317,(R Z4849 u100 100),Z1317,Z1317⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5539,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3013,Z6317,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z622 15),Z3874,(R Z7133 u110 110),(R u15 Z622 15)⟩,⟨Z1465,(R Z5011 u76 76),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5763 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,Z6512,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3322,(R (R Z6676 u108 108) u110 110),(R Z87 u82 82)⟩,⟨(R u79 Z793 79),(R (R Z4230 u20 20) u84 84),Z7634,(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5187,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),Z6019,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u86 Z287 86),Z3559,(R Z6825 u110 110),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4644,(R Z7755 u110 110),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5291 u20 20) u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6136,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z480,Z3746,Z6986,Z480⟩,⟨Z1350,(R (R Z4911 u76 76) u100 100),Z1350,Z1350⟩,⟨(R Z2236 u108 108),Z5585,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),Z6404,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z680,Z3978,Z7332,Z680⟩,⟨Z1496,(R Z5045 u76 76),Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z5824,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,Z6547,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R Z6700 u110 110),(R u65 Z130 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z4402,Z7659,(R (R Z941 u17 17) u20 20)⟩,⟨Z1786,(R (R Z5221 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2739 113),Z6050,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3613,Z6845,(R u79 Z340 79)⟩,⟨(R Z1260 u17 17),Z4720,Z7794,(R Z1260 u17 17)⟩,⟨Z2029,Z5418,Z2029,Z2029⟩,⟨(R u49 Z2930 49),Z6168,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3793,(R Z7030 u108 108),(R u15 Z517 15)⟩,⟨Z1390,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1390,Z1390⟩,⟨(R Z2264 u42 42),Z5659,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3096,Z6438,Z3096,Z3096⟩⟩,⟨⟨Z718,(R Z4064 u76 76),Z7433,Z718⟩,⟨(R Z1525 u22 22),(R (R (R Z5063 u20 20) u84 84) u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2538 113),Z5859,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),Z6568,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3261 127),(R Z6610 u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R (R Z4123 u20 20) u84 84),Z7568,(R u79 Z744 79)⟩,⟨Z1549,Z5122,Z1549,Z1549⟩,⟨Z2594,Z5968,Z2594,Z2594⟩⟩,⟨⟨Z194,Z3460,Z6739,Z194⟩,⟨(R u86 Z1057 86),Z4508,Z7696,(R u86 Z1057 86)⟩,⟨Z1832,(R (R Z5247 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u86 Z2794 86),(R Z6084 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3654,Z6882,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u18 Z1299 18),(R (R Z4773 u20 20) u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 Z2115 106),Z5510,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2991 u42 42),(R Z6280 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z581,Z3847,Z7115,Z581⟩,⟨Z1433,(R Z4986 u76 76),Z1433,Z1433⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5716 u100 100),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3137 63),(R Z6475 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3293 127),(R Z6659 u110 110),(R u1 Z39 1)⟩,⟨(R u15 Z761 15),(R (R Z4195 u20 20) u84 84),Z7602,(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),(R Z5153 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z5996,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z249,Z3506,Z6808,Z249⟩,⟨Z1142,(R Z4558 u100 100),(R Z7728 u110 110),Z1142⟩,⟨(R u102 Z1899 102),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),Z6118,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R Z6967 u110 110),(R u65 Z446 65)⟩,⟨Z1324,Z4877,Z1324,Z1324⟩,⟨Z2189,(R Z5545 u100 100),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6328,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),Z3880,Z7143,(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5017 u76 76) u100 100),Z1471,Z1471⟩,⟨(R Z2475 u40 40),(R Z5775 u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3185,Z6522,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3326,(R Z6682 u108 108),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4239 u20 20) u84 84),(R Z7639 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5192,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6024,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3572,Z6829,(R u102 Z291 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4688,(R Z7763 u110 110),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5301 u20 20) u84 84),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u104 Z2897 104),Z6147,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z484 u42 42),Z3758,Z6992,(R Z484 u42 42)⟩,⟨Z1361,(R Z4917 u76 76),Z1361,Z1361⟩,⟨Z2241,Z5606,Z2241,Z2241⟩,⟨Z3073,Z6411,Z3073,Z3073⟩⟩,⟨⟨Z688,Z4002,Z7345,Z688⟩,⟨Z1501,(R Z5050 u76 76),Z1501,Z1501⟩,⟨(R u113 Z2526 113),Z5828,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3210,(R Z6552 u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z148,Z3392,Z6706,Z148⟩,⟨Z963,Z4418,Z7666,Z963⟩,⟨Z1791,(R (R (R Z5225 u20 20) u84 84) u100 100),Z1791,Z1791⟩,⟨Z2750,Z6055,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z346 79),Z3617,(R Z6852 u110 110),(R u79 Z346 79)⟩,⟨Z1273,(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7811 u108 108),Z1273⟩,⟨(R u104 Z2064 104),Z5439,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),Z6244,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3800,Z7034,(R u15 Z525 15)⟩,⟨Z1395,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1395,Z1395⟩,⟨Z2301,(R Z5667 u100 100),Z2301,Z2301⟩,⟨Z3106,Z6443,Z3106,Z3106⟩⟩,⟨⟨(R Z722 u110 110),(R Z4076 u76 76),Z7442,(R Z722 u110 110)⟩,⟨Z1530,(R (R Z5069 u20 20) u84 84),Z1530,Z1530⟩,⟨(R u49 Z2543 49),Z5867,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),Z6579,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),(R Z6588 u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),(R Z4092 u76 76),Z7450,(R u15 Z730 15)⟩,⟨Z1536,Z5091,Z1536,Z1536⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5879,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨Z163,Z3412,Z6719,Z163⟩,⟨Z969,Z4456,(R Z7681 u108 108),Z969⟩,⟨(R Z1812 u100 100),(R (R Z5232 u20 20) u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2775 u22 22),Z6064,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z375 u40 40),Z3633,(R Z6859 u110 110),(R Z375 u40 40)⟩,⟨Z1286,(R Z4750 u76 76),(R (R Z7844 u108 108) u110 110),Z1286⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5467 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2956 113),Z6254,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3816,Z7081,(R u79 Z555 79)⟩,⟨Z1404,(R Z4968 u76 76),Z1404,Z1404⟩,⟨Z2338,Z5683,Z2338,Z2338⟩,⟨(R Z3118 u108 108),Z6448,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3266 63),(R Z6616 u110 110),(R u65 Z26 65)⟩,⟨(R u79 Z749 79),Z4158,Z7578,(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),Z5980,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3488,Z6767,(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4524,Z7709,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1840 u40 40),(R (R Z5255 u20 20) u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6091,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3668,(R Z6896 u108 108),(R u1 Z414 1)⟩,⟨Z1304,(R (R Z4781 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2135,Z5521,Z2135,Z2135⟩,⟨Z3004,Z6291,Z3004,Z3004⟩⟩,⟨⟨Z588,Z3860,Z7120,Z588⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4992 u76 76) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5739,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),Z6492,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3300 127),Z6666,(R u1 Z44 1)⟩,⟨(R u15 Z766 15),(R (R Z4211 u20 20) u84 84),(R (R Z7623 u108 108) u110 110),(R u15 Z766 15)⟩,⟨Z1655,Z5168,Z1655,Z1655⟩,⟨Z2664,Z6008,Z2664,Z2664⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3536,Z6817,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 Z1158 88),(R Z4576 u100 100),(R Z7737 u110 110),(R u88 Z1158 88)⟩,⟨Z1923,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1923,Z1923⟩,⟨Z2859,Z6126,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3729,(R Z6977 u108 108),Z455⟩,⟨(R Z1335 u82 82),Z4897,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2198,Z5562,Z2198,Z2198⟩,⟨(R u63 Z3037 63),Z6338,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3885,(R Z7168 u110 110),(R u79 Z657 79)⟩,⟨Z1483,(R Z5031 u76 76),Z1483,Z1483⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5782 u100 100),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3191,Z6534,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R Z6688 u108 108),(R u65 Z116 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z4250 u20 20) u84 84),(R Z7648 u110 110),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5212 u20 20) u84 84) u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2713 49),Z6031,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3585,(R Z6835 u110 110),(R u15 Z305 15)⟩,⟨Z1242,Z4704,(R Z7782 u108 108),Z1242⟩,⟨(R Z2001 u40 40),(R (R Z5306 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6155 u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z502,Z3763,(R Z7005 u110 110),Z502⟩,⟨Z1370,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1370,Z1370⟩,⟨Z2251,Z5627,Z2251,Z2251⟩,⟨Z3086,Z6420,Z3086,Z3086⟩⟩,⟨⟨Z694,Z4030,(R Z7418 u108 108),Z694⟩,⟨Z1510,(R Z5055 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z5833,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3225,Z6559,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3254 127),Z6595,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),(R Z4106 u76 76),(R Z7463 u108 108),(R u15 Z735 15)⟩,⟨(R u86 Z1540 86),Z5104,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2568 113),(R Z5935 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3420,(R Z6726 u108 108),(R Z167 u20 20)⟩,⟨(R (R Z1044 u17 17) u22 22),Z4472,Z7686,(R (R Z1044 u17 17) u22 22)⟩,⟨Z1817,(R (R Z5236 u20 20) u84 84),Z1817,Z1817⟩,⟨(R (R Z2779 u22 22) u38 38),Z6070,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3641,(R (R Z6874 u108 108) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,Z4763,(R Z7849 u110 110),Z1291⟩,⟨(R Z2104 u42 42),(R Z5471 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,Z6262,Z2966,Z2966⟩⟩,⟨⟨Z567,Z3828,(R Z7102 u108 108),Z567⟩,⟨Z1413,(R Z4974 u76 76),Z1413,Z1413⟩,⟨(R Z2345 u110 110),Z5704,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3122 u108 108),Z6456,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3270 63),Z6623,(R u65 Z30 65)⟩,⟨(R u79 Z753 79),Z4174,Z7586,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5144,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z5986,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,Z6784,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4538,Z7720,(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1885,(R (R Z5260 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6098,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3686,Z6900,(R u1 Z423 1)⟩,⟨(R u18 Z1308 18),Z4823,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2182 106),Z5531,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3009,Z6311,Z3009,Z3009⟩⟩,⟨⟨Z618,Z3866,Z7126,Z618⟩,⟨Z1455,(R Z5007 u76 76),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5751,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6498,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z6672,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4216 u20 20) u84 84) u100 100),Z7631,(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,(R Z6014 u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u86 Z281 86),Z3543,Z6821,(R u86 Z281 86)⟩,⟨Z1181,Z4628,(R Z7743 u108 108),Z1181⟩,⟨(R u102 Z1956 102),(R (R Z5288 u20 20) u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6132,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z465,Z3739,Z6981,Z465⟩,⟨Z1341,(R Z4908 u76 76),Z1341,Z1341⟩,⟨Z2214,Z5578,Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6344,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R (R Z3907 u20 20) u84 84),Z7299,Z669⟩,⟨Z1493,(R Z5042 u76 76),Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z5786 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3197,Z6539,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R Z6695 u110 110),(R u65 Z127 65)⟩,⟨Z935,Z4374,Z7654,Z935⟩,⟨Z1774,(R (R Z5218 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2731 113),Z6040,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3595,Z6839,(R u15 Z320 15)⟩,⟨(R Z1256 u17 17),Z4714,(R Z7790 u108 108),(R Z1256 u17 17)⟩,⟨(R u104 Z2010 104),(R (R Z5310 u20 20) u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2920 49),Z6160,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3769,(R (R Z7027 u108 108) u110 110),(R Z506 u76 76)⟩,⟨Z1381,(R (R (R (R Z4927 u20 20) u76 76) u84 84) u100 100),Z1381,Z1381⟩,⟨Z2261,Z5651,Z2261,Z2261⟩,⟨Z3093,(R Z6434 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z708,(R Z4051 u76 76),(R Z7429 u108 108),Z708⟩,⟨Z1519,(R (R Z5060 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z5856,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3229 u110 110),Z6564,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u127 Z3258 127),Z6600,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z741 15),(R Z4116 u76 76),Z7467,(R u15 Z741 15)⟩,⟨(R u86 Z1544 86),Z5114,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2573 113),Z5956,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3452,Z6735,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1051 86),Z4500,(R Z7692 u108 108),(R u86 Z1051 86)⟩,⟨Z1826,(R (R Z5244 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6080,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u104 Z392 104),Z3647,(R Z6878 u110 110),(R u104 Z392 104)⟩,⟨(R u18 Z1296 18),(R (R Z4770 u20 20) u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2110 106),Z5499,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2988 u42 42),(R Z6275 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z577,Z3832,Z7110,Z577⟩,⟨Z1421,(R Z4978 u76 76),Z1421,Z1421⟩,⟨Z2358,(R Z5713 u100 100),Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6472,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3274 63),Z6628,(R u1 Z36 1)⟩,⟨Z758,Z4186,(R Z7593 u110 110),Z758⟩,⟨(R Z1628 u24 24),(R Z5149 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z5992,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3501,Z6790,(R u65 Z239 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4548,(R Z7725 u108 108),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z1894 u38 38),(R (R Z5265 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6107,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3703,Z6959,(R u65 Z437 65)⟩,⟨Z1318,(R Z4862 u100 100),Z1318,Z1318⟩,⟨(R (R u106 Z2186 106) u108 108),Z5540,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3018,Z6318,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z630 15),Z3875,Z7134,(R u15 Z630 15)⟩,⟨Z1466,(R (R Z5013 u76 76) u100 100),Z1466,Z1466⟩,⟨Z2454,(R Z5764 u100 100),Z2454,Z2454⟩,⟨Z3182,(R Z6514 u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R Z6678 u108 108),Z88⟩,⟨(R u79 Z794 79),(R (R Z4231 u20 20) u84 84),Z7635,(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6020,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z288 102),Z3560,Z6826,(R u102 Z288 102)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4646,(R (R Z7759 u108 108) u110 110),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5298 u20 20) u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 Z2891 104),Z6138,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z481 u42 42),Z3747,(R Z6988 u110 110),(R Z481 u42 42)⟩,⟨Z1355,(R Z4913 u76 76),Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z5587,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z6406,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z682,(R (R Z3982 u20 20) u84 84),Z7333,Z682⟩,⟨Z1497,(R Z5046 u76 76),Z1497,Z1497⟩,⟨(R u49 Z2521 49),Z5825,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3201,Z6548,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z139,Z3376,Z6702,Z139⟩,⟨(R Z943 u17 17),Z4406,(R Z7662 u108 108),(R Z943 u17 17)⟩,⟨Z1787,(R (R Z5222 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2743 113),Z6051,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3614,Z6846,(R u79 Z341 79)⟩,⟨Z1262,Z4722,Z7795,Z1262⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5420,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2932 49),Z6234,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3794,(R Z7031 u110 110),(R u15 Z518 15)⟩,⟨Z1392,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1392,Z1392⟩,⟨(R Z2265 u42 42),Z5660,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3097,Z6439,Z3097,Z3097⟩⟩,⟨⟨(R Z719 u110 110),(R Z4068 u76 76),Z7434,(R Z719 u110 110)⟩,⟨Z1527,(R (R Z5065 u20 20) u84 84),Z1527,Z1527⟩,⟨(R u113 Z2540 113),Z5862,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),Z6570,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3262 127),(R Z6611 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4134,(R Z7573 u108 108),(R u79 Z745 79)⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨(R u49 Z2595 49),Z5970,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3463,(R Z6744 u110 110),(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),Z4510,(R Z7700 u108 108),(R u86 Z1058 86)⟩,⟨Z1833,(R (R (R Z5248 u20 20) u84 84) u100 100),Z1833,Z1833⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6086 u110 110),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3661,Z6883,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1300,(R (R (R Z4774 u20 20) u84 84) u100 100),Z1300,Z1300⟩,⟨(R u106 Z2116 106),(R Z5511 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2994 106),Z6284,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z583,Z3848,Z7116,Z583⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4987 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2372 u38 38),Z5726,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3140 63),(R Z6476 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3294 127),(R Z6660 u110 110),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),(R (R Z4198 u20 20) u84 84),Z7604,(R u15 Z762 15)⟩,⟨(R u88 Z1643 88),(R Z5155 u100 100),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2645,Z5998,Z2645,Z2645⟩⟩,⟨⟨Z258,Z3517,Z6809,Z258⟩,⟨Z1145,(R Z4566 u100 100),(R Z7729 u110 110),Z1145⟩,⟨(R u102 Z1901 102),(R (R (R Z5271 u20 20) u84 84) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),Z6119,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,Z6970,(R u65 Z447 65)⟩,⟨Z1326,Z4878,Z1326,Z1326⟩,⟨Z2191,(R Z5546 u100 100),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z6330 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3881,Z7151,(R u79 Z646 79)⟩,⟨Z1478,(R (R Z5018 u76 76) u100 100),Z1478,Z1478⟩,⟨(R Z2476 u40 40),(R Z5777 u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3186,Z6524,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3327,(R Z6683 u108 108),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4242 u20 20) u84 84),Z7640,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1735 u38 38),(R (R Z5208 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,Z6026,Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3574,Z6830,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1235,Z4692,Z7766,Z1235⟩,⟨Z1977,(R (R Z5302 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u88 Z2898 88),Z6148,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z485 u42 42),Z3759,(R Z6996 u108 108),(R Z485 u42 42)⟩,⟨Z1363,(R Z4918 u76 76),Z1363,Z1363⟩,⟨Z2247,Z5607,Z2247,Z2247⟩,⟨Z3075,Z6412,Z3075,Z3075⟩⟩,⟨⟨Z689,Z4006,Z7351,Z689⟩,⟨Z1503,(R Z5051 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z5829,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R Z6554 u110 110),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z152,Z3394,Z6708,Z152⟩,⟨(R Z964 u84 84),Z4426,(R Z7673 u108 108),(R Z964 u84 84)⟩,⟨Z1808,(R (R Z5227 u20 20) u84 84),Z1808,Z1808⟩,⟨Z2753,Z6056,Z2753,Z2753⟩⟩,⟨⟨Z349,Z3618,Z6853,Z349⟩,⟨Z1274,(R Z4740 u76 76),Z7815,Z1274⟩,⟨(R u104 Z2065 104),Z5442,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6246,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3810,Z7057,(R u15 Z530 15)⟩,⟨Z1397,(R Z4962 u76 76),Z1397,Z1397⟩,⟨Z2303,(R Z5668 u100 100),Z2303,Z2303⟩,⟨Z3108,Z6444,Z3108,Z3108⟩⟩,⟨⟨(R Z723 u110 110),(R Z4078 u76 76),Z7444,(R Z723 u110 110)⟩,⟨(R u86 Z1531 86),(R (R Z5070 u20 20) u84 84),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2544 49),Z5869,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),Z6580,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3251 127),Z6590,(R u1 Z5 1)⟩,⟨(R u15 Z731 15),(R Z4098 u76 76),Z7453,(R u15 Z731 15)⟩,⟨(R u86 Z1537 86),Z5094,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u49 Z2549 49),Z5890,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3415,Z6720,(R Z164 u20 20)⟩,⟨Z1023,Z4458,(R Z7683 u110 110),Z1023⟩,⟨(R Z1813 u100 100),(R (R Z5233 u20 20) u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6066,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3635,Z6861,(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R (R Z4751 u20 20) u84 84),(R Z7846 u108 108),Z1287⟩,⟨Z2083,(R Z5468 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6255,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3817,Z7095,(R u79 Z556 79)⟩,⟨Z1406,(R (R Z4969 u76 76) u100 100),Z1406,Z1406⟩,⟨(R Z2342 u110 110),Z5694,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3119,Z6450,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3267 63),Z6618,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4168,(R Z7583 u108 108),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5137,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),Z5982,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3489,Z6776,(R u1 Z211 1)⟩,⟨(R u86 Z1110 86),Z4532,Z7710,(R u86 Z1110 86)⟩,⟨(R Z1841 u40 40),(R (R Z5256 u20 20) u84 84),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2806,Z6092,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),Z3670,(R Z6897 u110 110),(R u1 Z415 1)⟩,⟨(R u18 Z1305 18),(R (R Z4782 u20 20) u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2170 106),(R Z5522 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3005 106),Z6292,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z589,Z3861,(R Z7123 u108 108),Z589⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5001 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5747,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6494,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3316,Z6667,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z767 15),(R (R Z4212 u20 20) u84 84),(R Z7624 u108 108),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5171,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6010 u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3539,Z6818,(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 Z1159 88),(R Z4578 u100 100),Z7738,(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2860,Z6128,Z2860,Z2860⟩⟩,⟨⟨Z459,Z3732,(R Z6978 u110 110),Z459⟩,⟨(R Z1336 u82 82),Z4900,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2203,Z5573,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6340,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3886,(R Z7169 u110 110),(R u79 Z658 79)⟩,⟨Z1490,(R Z5032 u76 76),Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R Z5783 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3194,Z6535,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R Z6690 u110 110),(R u65 Z117 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4251 u20 20) u84 84),Z7649,(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1765,(R (R Z5214 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2718 49),Z6032,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3589,Z6836,(R u15 Z308 15)⟩,⟨Z1247,Z4706,(R (R Z7787 u108 108) u110 110),Z1247⟩,⟨(R Z2002 u40 40),(R (R Z5307 u20 20) u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6156 u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u106 Z503 106),Z3764,Z7006,(R u106 Z503 106)⟩,⟨Z1371,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1371,Z1371⟩,⟨Z2252,Z5628,Z2252,Z2252⟩,⟨Z3087,Z6428,Z3087,Z3087⟩⟩,⟨⟨Z695,Z4034,Z7422,Z695⟩,⟨Z1512,(R Z5056 u76 76),Z1512,Z1512⟩,⟨(R u113 Z2532 113),Z5834,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3226 u110 110),Z6560,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3255 127),Z6596,(R u1 Z11 1)⟩,⟨(R u15 Z736 15),(R Z4108 u76 76),(R Z7464 u110 110),(R u15 Z736 15)⟩,⟨(R u86 Z1541 86),(R Z5105 u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2569 113),Z5942,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3432,(R Z6727 u110 110),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4482,Z7687,(R (R Z1045 u17 17) u22 22)⟩,⟨Z1820,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1820,Z1820⟩,⟨(R u102 Z2782 102),Z6071,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u88 Z382 88),Z3642,(R Z6875 u108 108),(R u88 Z382 88)⟩,⟨(R u18 Z1293 18),Z4764,(R Z7850 u110 110),(R u18 Z1293 18)⟩,⟨(R Z2105 u42 42),(R Z5472 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2972,Z6263,Z2972,Z2972⟩⟩,⟨⟨Z569,Z3829,Z7106,Z569⟩,⟨(R Z1415 u20 20),(R Z4975 u76 76),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2347,Z5706,Z2347,Z2347⟩,⟨(R Z3123 u108 108),Z6459,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3271 63),Z6624,(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4176,Z7587,(R u79 Z754 79)⟩,⟨Z1606,Z5145,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z5987,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,Z6785,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4540,Z7722,(R u88 (R u86 Z1117 86) 88)⟩,⟨Z1886,(R (R Z5262 u20 20) u84 84),Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6099,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3688,(R Z6927 u108 108),(R u1 Z424 1)⟩,⟨Z1311,(R Z4828 u100 100),Z1311,Z1311⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5532 u100 100),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u106 Z3010 106),Z6312,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z619 15),Z3868,Z7127,(R u15 Z619 15)⟩,⟨Z1456,(R Z5008 u76 76),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5752,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),Z6500,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R (R Z6674 u108 108) u110 110),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R (R Z4222 u20 20) u84 84),Z7632,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5184,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,(R Z6016 u110 110),Z2684,Z2684⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3553,Z6823,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4636,(R Z7744 u110 110),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u102 Z1957 102),(R (R Z5289 u20 20) u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6134,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z470,Z3742,Z6982,Z470⟩,⟨Z1343,(R Z4909 u76 76),Z1343,Z1343⟩,⟨Z2229,Z5581,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6348,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,Z3931,Z7321,Z671⟩,⟨Z1494,(R Z5043 u76 76),Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z5788 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3198,Z6540,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,(R Z6696 u110 110),(R u65 Z128 65)⟩,⟨Z936,Z4378,(R Z7655 u108 108),Z936⟩,⟨Z1783,(R (R Z5219 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z6042,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3596,(R Z6843 u108 108),(R u79 Z328 79)⟩,⟨(R Z1257 u17 17),Z4716,(R Z7791 u110 110),(R Z1257 u17 17)⟩,⟨(R u104 Z2013 104),(R (R Z5311 u20 20) u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2921 49),Z6163,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z3773,(R Z7028 u108 108),Z512⟩,⟨Z1388,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1388,Z1388⟩,⟨Z2262,(R Z5653 u100 100),Z2262,Z2262⟩,⟨Z3094,(R Z6435 u110 110),Z3094,Z3094⟩⟩,⟨⟨Z709,(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7430 u110 110),Z709⟩,⟨(R Z1521 u22 22),(R (R Z5061 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2536 113),Z5857,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),Z6566,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3259 127),Z6607,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4119 u76 76),(R Z7480 u108 108),(R u79 Z742 79)⟩,⟨Z1545,Z5115,Z1545,Z1545⟩,⟨(R u113 Z2575 113),Z5959,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3456,Z6737,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1052 86),Z4502,(R Z7693 u110 110),(R u86 Z1052 86)⟩,⟨Z1827,(R (R Z5245 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u102 Z2791 102),(R Z6082 u108 108),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u88 Z393 88),Z3649,(R Z6879 u110 110),(R u88 Z393 88)⟩,⟨(R u18 Z1297 18),(R (R Z4771 u20 20) u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2112 106),Z5504,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2989 u42 42),(R Z6276 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z579,Z3842,(R Z7113 u108 108),Z579⟩,⟨Z1424,(R Z4980 u76 76),Z1424,Z1424⟩,⟨Z2364,(R Z5714 u100 100),Z2364,Z2364⟩,⟨(R u63 Z3128 63),(R Z6473 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3291 127),(R Z6654 u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4188,Z7596,(R u15 Z759 15)⟩,⟨Z1629,(R Z5151 u100 100),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z5994,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3503,Z6806,Z244⟩,⟨Z1129,Z4550,(R Z7726 u108 108),Z1129⟩,⟨(R Z1896 u38 38),(R (R Z5266 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6108,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3704,Z6960,(R u65 Z440 65)⟩,⟨Z1320,(R Z4863 u100 100),Z1320,Z1320⟩,⟨(R (R u106 Z2187 106) u110 110),Z5541,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3019 63),Z6319,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z631 15),Z3878,Z7136,(R u15 Z631 15)⟩,⟨Z1467,(R (R Z5015 u76 76) u100 100),Z1467,Z1467⟩,⟨Z2466,(R Z5766 u100 100),Z2466,Z2466⟩,⟨Z3183,(R Z6516 u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3324,(R Z6679 u108 108),(R u1 Z90 1)⟩,⟨(R Z810 u76 76),(R (R Z4234 u20 20) u84 84),Z7637,(R Z810 u76 76)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R (R Z2697 u84 84) u100 100),Z6022,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3563,Z6827,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4680,(R Z7760 u108 108),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5299 u20 20) u84 84),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2892 88),Z6139,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z482 u42 42),Z3749,Z6989,(R Z482 u42 42)⟩,⟨Z1356,(R Z4915 u76 76),Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z5597,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z6408,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z684,(R (R Z3983 u20 20) u84 84),(R Z7338 u108 108),Z684⟩,⟨Z1499,(R Z5047 u76 76),Z1499,Z1499⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5826,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3203,(R Z6550 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z141,Z3378,Z6703,Z141⟩,⟨Z960,Z4408,(R Z7663 u110 110),Z960⟩,⟨Z1788,(R (R Z5223 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z6052,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3615,Z6847,(R u79 Z343 79)⟩,⟨Z1267,Z4726,(R (R Z7808 u108 108) u110 110),Z1267⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5421 u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2940 113),Z6236,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3795,(R Z7032 u110 110),(R u15 Z519 15)⟩,⟨Z1393,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1393,Z1393⟩,⟨Z2295,Z5661,Z2295,Z2295⟩,⟨Z3099,Z6440,Z3099,Z3099⟩⟩,⟨⟨(R Z720 u110 110),(R Z4070 u76 76),Z7436,(R Z720 u110 110)⟩,⟨(R u86 Z1528 86),(R (R Z5067 u20 20) u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2541,Z5863,Z2541,Z2541⟩,⟨(R u63 Z3237 63),Z6571,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3263 127),(R Z6612 u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4142,Z7575,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5128 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),Z5971,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3464,Z6745,(R u1 Z200 1)⟩,⟨Z1075,(R Z4514 u100 100),Z7702,Z1075⟩,⟨Z1834,(R (R Z5250 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u102 Z2796 102),(R Z6087 u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z406,Z3663,Z6889,Z406⟩,⟨Z1301,(R (R Z4778 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2121,Z5515,Z2121,Z2121⟩,⟨(R u106 Z2997 106),Z6286,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z585,Z3849,Z7117,Z585⟩,⟨(R Z1442 u84 84),(R Z4989 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5727,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),Z6482,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u127 Z3295 127),Z6662,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z763 15),(R (R Z4202 u20 20) u84 84),(R Z7607 u108 108),(R u15 Z763 15)⟩,⟨(R u88 Z1646 88),(R Z5156 u100 100),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2647,Z5999,Z2647,Z2647⟩⟩,⟨⟨(R Z268 u22 22),Z3521,(R Z6813 u108 108),(R Z268 u22 22)⟩,⟨(R Z1153 u24 24),(R Z4568 u100 100),Z7730,(R Z1153 u24 24)⟩,⟨(R u102 Z1905 102),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),Z6120,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3724,Z6971,(R u65 Z449 65)⟩,⟨Z1327,Z4879,Z1327,Z1327⟩,⟨Z2192,(R Z5547 u100 100),Z2192,Z2192⟩,⟨(R u63 Z3030 63),(R Z6332 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z647 79),Z3882,(R Z7165 u108 108),(R u79 Z647 79)⟩,⟨Z1479,(R (R Z5019 u76 76) u100 100),Z1479,Z1479⟩,⟨Z2477,(R Z5778 u100 100),Z2477,Z2477⟩,⟨Z3188,Z6527,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3328,(R Z6684 u108 108),(R u1 Z104 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R Z4243 u20 20) u84 84),Z7642,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z1736 u42 42),(R (R Z5209 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2705 49),Z6027,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3575,Z6831,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1236,Z4694,Z7767,Z1236⟩,⟨Z1989,(R (R Z5303 u20 20) u84 84),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6150 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z491,Z3760,(R Z6997 u110 110),Z491⟩,⟨Z1364,(R Z4919 u76 76),Z1364,Z1364⟩,⟨Z2248,(R Z5611 u100 100),Z2248,Z2248⟩,⟨Z3079,Z6414,Z3079,Z3079⟩⟩,⟨⟨Z690,Z4008,(R Z7372 u108 108),Z690⟩,⟨Z1504,(R Z5052 u76 76),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z5830,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3216,(R Z6555 u110 110),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z156,Z3395,Z6711,Z156⟩,⟨(R Z965 u84 84),Z4428,(R (R Z7678 u108 108) u110 110),(R Z965 u84 84)⟩,⟨Z1809,(R (R Z5229 u20 20) u84 84),Z1809,Z1809⟩,⟨Z2755,Z6059,Z2755,Z2755⟩⟩,⟨⟨Z353,Z3619,Z6854,Z353⟩,⟨Z1282,(R (R Z4741 u76 76) u100 100),(R Z7834 u108 108),Z1282⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5443,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2952 113),Z6248,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3811,Z7069,(R u15 Z531 15)⟩,⟨Z1398,(R Z4964 u76 76),Z1398,Z1398⟩,⟨Z2304,(R Z5670 u100 100),Z2304,Z2304⟩,⟨Z3110,Z6445,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z726 15),(R Z4080 u76 76),Z7445,(R u15 Z726 15)⟩,⟨Z1533,(R (R Z5071 u20 20) u84 84),Z1533,Z1533⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5870,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3247 63),(R Z6583 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3252 127),Z6592,(R u1 Z7 1)⟩,⟨(R u15 Z732 15),(R Z4100 u76 76),Z7458,(R u15 Z732 15)⟩,⟨Z1538,Z5102,Z1538,Z1538⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5915,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3417,Z6721,(R Z165 u20 20)⟩,⟨Z1037,Z4464,(R Z7684 u110 110),Z1037⟩,⟨(R Z1814 u100 100),(R (R Z5234 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6067,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3637,(R Z6869 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1288,Z4754,(R Z7847 u108 108),Z1288⟩,⟨Z2096,(R Z5469 u100 100),Z2096,Z2096⟩,⟨Z2961,Z6256,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z3823,Z7096,(R u79 Z557 79)⟩,⟨Z1407,(R Z4971 u76 76),Z1407,Z1407⟩,⟨(R Z2343 u110 110),Z5698,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3120 u108 108),Z6454,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3268 63),Z6620,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4170,(R Z7584 u110 110),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5138 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z5983,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3491,Z6781,(R u1 Z212 1)⟩,⟨(R u86 Z1111 86),Z4534,Z7711,(R u86 Z1111 86)⟩,⟨(R Z1844 u40 40),(R (R Z5257 u20 20) u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u63 Z2808 63),Z6094,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3680,Z6898,(R u1 Z420 1)⟩,⟨(R u18 Z1306 18),(R (R Z4783 u20 20) u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2171 106),Z5528,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3007 106),Z6300,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z590,Z3863,(R Z7124 u110 110),Z590⟩,⟨Z1447,(R (R Z5002 u76 76) u100 100),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5748,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6495,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,Z6668,(R u65 Z62 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4214 u20 20) u84 84) u100 100),(R Z7626 u108 108),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),(R Z6011 u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3540,Z6819,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 Z1161 88),(R Z4582 u100 100),Z7739,(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5286 u20 20) u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2870,Z6130,Z2870,Z2870⟩⟩,⟨⟨Z460,Z3733,Z6979,Z460⟩,⟨(R Z1339 u82 82),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2204,Z5574,Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6342,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3895,Z7170,(R u79 Z659 79)⟩,⟨Z1491,(R Z5034 u76 76),Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z5784 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3195,Z6536,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3355,(R Z6692 u110 110),(R u65 Z118 65)⟩,⟨Z917,Z4328,Z7650,Z917⟩,⟨Z1770,(R (R Z5216 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2719 49),Z6038,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3591,Z6837,(R u15 Z309 15)⟩,⟨Z1248,Z4708,(R Z7788 u108 108),Z1248⟩,⟨(R u104 Z2004 104),(R (R Z5308 u20 20) u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,Z6158,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z504 106),Z3765,Z7007,(R u106 Z504 106)⟩,⟨Z1375,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1375,Z1375⟩,⟨Z2259,Z5643,Z2259,Z2259⟩,⟨Z3091,(R Z6430 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z702,Z4038,Z7424,Z702⟩,⟨Z1513,(R (R Z5058 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u113 Z2533 113),Z5853,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3227 u110 110),Z6562,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3256 127),Z6598,(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R Z4110 u76 76),Z7465,(R u15 Z737 15)⟩,⟨Z1542,Z5111,Z1542,Z1542⟩,⟨(R u113 Z2570 113),Z5954,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3434,Z6728,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4494,Z7688,(R (R Z1046 u17 17) u22 22)⟩,⟨Z1821,(R (R Z5239 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u102 Z2787 102),Z6078,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3644,(R Z6876 u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1294,Z4767,Z7852,Z1294⟩,⟨(R Z2107 u42 42),Z5484,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2978,Z6264,Z2978,Z2978⟩⟩,⟨⟨Z574,Z3830,Z7107,Z574⟩,⟨(R Z1416 u20 20),(R Z4976 u76 76),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2351,Z5707,Z2351,Z2351⟩,⟨Z3124,Z6460,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3272 63),Z6626,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z4178,Z7588,(R u79 Z755 79)⟩,⟨Z1619,Z5146,Z1619,Z1619⟩,⟨(R u113 Z2624 113),Z5990,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R Z6788 u108 108),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4542,(R (R Z7723 u108 108) u110 110),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z1892 u38 38),(R (R Z5263 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),Z6100,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3697,Z6934,(R u1 Z426 1)⟩,⟨Z1315,Z4837,Z1315,Z1315⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5538,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u106 Z3011 106),Z6316,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z621 15),Z3873,Z7128,(R u15 Z621 15)⟩,⟨Z1464,(R Z5010 u76 76),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5762 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,Z6503,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,(R (R Z6675 u108 108) u110 110),(R u65 Z70 65)⟩,⟨(R u79 Z792 79),(R (R Z4223 u20 20) u84 84),Z7633,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5185,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),Z6018,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u86 Z285 86),Z3557,(R Z6824 u108 108),(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4638,(R Z7754 u108 108),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u102 Z1960 102),(R (R Z5290 u20 20) u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6135,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z471,Z3745,Z6984,Z471⟩,⟨Z1349,(R Z4910 u76 76),Z1349,Z1349⟩,⟨Z2230,Z5583,Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z6402,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z678,Z3963,Z7331,Z678⟩,⟨Z1495,(R Z5044 u76 76),Z1495,Z1495⟩,⟨(R u49 Z2516 49),Z5823,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3199,Z6546,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3373,(R Z6699 u110 110),(R u65 Z129 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z4380,Z7657,(R (R Z940 u17 17) u20 20)⟩,⟨Z1785,(R (R Z5220 u20 20) u84 84),Z1785,Z1785⟩,⟨(R u113 Z2738 113),Z6043,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3602,(R Z6844 u110 110),(R u79 Z331 79)⟩,⟨(R Z1259 u17 17),Z4718,(R Z7792 u110 110),(R Z1259 u17 17)⟩,⟨Z2015,(R (R Z5312 u20 20) u84 84),Z2015,Z2015⟩,⟨(R u49 Z2927 49),Z6164,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3774,(R Z7029 u108 108),(R u15 Z513 15)⟩,⟨Z1389,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1389,Z1389⟩,⟨(R Z2263 u42 42),Z5655,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3095,(R Z6436 u110 110),Z3095,Z3095⟩⟩,⟨⟨Z714,(R (R (R Z4055 u20 20) u76 76) u84 84),Z7431,Z714⟩,⟨(R Z1522 u22 22),(R (R Z5062 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2537 113),Z5858,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),Z6567,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3260 127),Z6608,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R (R Z4122 u20 20) u84 84),Z7567,(R u79 Z743 79)⟩,⟨(R u86 Z1546 86),Z5116,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2593 u82 82),Z5960,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3458,Z6738,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u86 Z1053 86),Z4506,Z7694,(R u86 Z1053 86)⟩,⟨Z1828,(R (R Z5246 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u102 Z2793 102),(R Z6083 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3651,Z6881,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1298,(R (R Z4772 u20 20) u84 84),Z1298,Z1298⟩,⟨(R u106 Z2113 106),Z5509,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2990 u42 42),(R Z6278 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z580,Z3845,(R Z7114 u110 110),Z580⟩,⟨Z1427,(R (R Z4981 u76 76) u100 100),Z1427,Z1427⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5715 u100 100),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3136 63),(R Z6474 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u127 Z3292 127),(R Z6656 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z760 15),(R (R Z4194 u20 20) u84 84),(R Z7600 u108 108),(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),(R Z5152 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z5995,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3505,Z6807,Z247⟩,⟨Z1141,Z4552,(R Z7727 u110 110),Z1141⟩,⟨Z1897,(R (R Z5267 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6112,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R Z6966 u108 108),(R u65 Z441 65)⟩,⟨Z1321,(R Z4866 u100 100),Z1321,Z1321⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5543 u100 100),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3023 63),Z6320,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3879,Z7142,(R u15 Z634 15)⟩,⟨Z1470,(R (R Z5016 u76 76) u100 100),Z1470,Z1470⟩,⟨Z2467,(R Z5774 u100 100),Z2467,Z2467⟩,⟨Z3184,(R Z6519 u110 110),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,(R Z6680 u108 108),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4238 u20 20) u84 84),(R Z7638 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5191,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6023,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z290 86),Z3564,Z6828,(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4682,(R Z7762 u108 108),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u102 Z1969 102),(R (R Z5300 u20 20) u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6140,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z483 u42 42),Z3756,Z6990,(R Z483 u42 42)⟩,⟨Z1357,(R Z4916 u76 76),Z1357,Z1357⟩,⟨(R Z2240 u108 108),(R Z5598 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,Z6410,Z3071,Z3071⟩⟩,⟨⟨Z685,Z3994,Z7343,Z685⟩,⟨Z1500,(R Z5049 u76 76),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z5827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3208,(R Z6551 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z146,Z3380,Z6704,Z146⟩,⟨Z961,Z4410,Z7664,Z961⟩,⟨Z1789,(R (R Z5224 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6054,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3616,(R Z6851 u108 108),(R u79 Z344 79)⟩,⟨Z1268,(R Z4733 u76 76),(R Z7809 u108 108),Z1268⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5428,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2943 113),Z6242,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3799,(R Z7033 u110 110),(R u15 Z524 15)⟩,⟨Z1394,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1394,Z1394⟩,⟨Z2300,Z5662,Z2300,Z2300⟩,⟨Z3101,Z6442,Z3101,Z3101⟩⟩,⟨⟨(R Z721 u110 110),(R Z4072 u76 76),(R Z7440 u110 110),(R Z721 u110 110)⟩,⟨Z1529,(R (R Z5068 u20 20) u84 84),Z1529,Z1529⟩,⟨(R u49 Z2542 49),Z5864,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3238 63),Z6572,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,(R Z6614 u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4146,Z7576,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5134,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z5978,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3465,Z6746,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4516 u100 100),(R Z7707 u108 108),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1838,(R (R Z5252 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u86 Z2797 86),(R Z6088 u110 110),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z408 1),Z3665,Z6890,(R u1 Z408 1)⟩,⟨(R u18 Z1302 18),(R (R Z4779 u20 20) u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2125,Z5519,Z2125,Z2125⟩,⟨(R u106 Z3001 106),Z6288,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z586,Z3854,Z7118,Z586⟩,⟨(R Z1443 u76 76),(R Z4990 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2374 u38 38) u42 42),Z5728,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),Z6484,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3296 127),Z6663,(R u1 Z42 1)⟩,⟨(R u15 Z764 15),(R (R Z4206 u20 20) u84 84),Z7611,(R u15 Z764 15)⟩,⟨(R u88 Z1649 88),Z5166,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2652,Z6000,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u38 38),Z3524,(R Z6814 u110 110),(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),(R Z4570 u100 100),Z7731,(R Z1154 u24 24)⟩,⟨(R u102 Z1906 102),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),Z6123,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3725,Z6973,(R u65 Z450 65)⟩,⟨Z1330,Z4890,Z1330,Z1330⟩,⟨Z2193,(R Z5548 u100 100),Z2193,Z2193⟩,⟨(R u63 Z3031 63),(R Z6335 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z648 79),Z3883,(R Z7166 u108 108),(R u79 Z648 79)⟩,⟨Z1480,(R (R Z5020 u76 76) u100 100),Z1480,Z1480⟩,⟨(R Z2478 u40 40),(R Z5779 u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3189,Z6528,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z113,Z3342,(R Z6686 u108 108),Z113⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R Z4246 u20 20) u84 84),Z7643,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5210 u20 20) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6028,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3578,Z6833,Z300⟩,⟨Z1239,Z4696,Z7768,Z1239⟩,⟨Z1990,(R (R Z5304 u20 20) u84 84),Z1990,Z1990⟩,⟨(R u104 Z2902 104),(R Z6151 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u106 Z492 106),Z3761,Z6998,(R u106 Z492 106)⟩,⟨Z1366,(R Z4920 u76 76),Z1366,Z1366⟩,⟨Z2249,(R Z5613 u100 100),Z2249,Z2249⟩,⟨Z3082,Z6416,Z3082,Z3082⟩⟩,⟨⟨Z691,Z4018,Z7412,Z691⟩,⟨Z1506,(R Z5053 u76 76),Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z5831,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3221,(R Z6556 u110 110),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z159,Z3397,Z6712,Z159⟩,⟨(R Z966 u84 84),Z4446,(R Z7679 u108 108),(R Z966 u84 84)⟩,⟨Z1810,(R (R Z5230 u20 20) u84 84),Z1810,Z1810⟩,⟨Z2764,Z6062,Z2764,Z2764⟩⟩,⟨⟨Z354,Z3620,Z6855,Z354⟩,⟨Z1283,(R Z4745 u76 76),(R Z7838 u110 110),Z1283⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5454 u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2953 113),Z6250,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3813,Z7070,(R u79 Z550 79)⟩,⟨Z1400,(R Z4966 u76 76),Z1400,Z1400⟩,⟨Z2318,(R Z5671 u100 100),Z2318,Z2318⟩,⟨Z3112,Z6446,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4082 u76 76) u100 100),(R Z7448 u108 108),(R u15 Z727 15)⟩,⟨(R u86 Z1534 86),(R (R Z5072 u20 20) u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2546 49),Z5871,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),(R Z6584 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35586 ok35586)
