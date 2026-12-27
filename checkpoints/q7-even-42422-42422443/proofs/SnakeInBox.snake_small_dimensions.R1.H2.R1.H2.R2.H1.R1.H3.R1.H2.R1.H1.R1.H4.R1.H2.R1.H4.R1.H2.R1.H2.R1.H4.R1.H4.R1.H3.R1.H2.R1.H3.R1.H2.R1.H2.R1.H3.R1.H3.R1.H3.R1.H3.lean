import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s18909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135006070466052148) (lf 57349) (lf 57349)) (node (lf 64324987412501) (lf 9002983960264349253640) (lf 64324987412501) (lf 64324987412501)) (lf 7852630117) (lf 3440975)) (node (node (lf 13624500363) (lf 119852807913550) (lf 13624500363) (lf 13624500363)) (node (lf 516143) (lf 7969876226739257507860) (lf 516143) (lf 516143)) (lf 16040943791) (lf 981891931620196380)) (node (node (lf 118757323341960) (lf 127550328922148) (lf 118757323341960) (lf 118757323341960)) (node (lf 1941645) (lf 990883183661088806) (lf 1941645) (lf 1941645)) (lf 113643749955258445950812216) (lf 98961684070416)) (node (node (lf 1333122668064702472) (lf 630578717038575624) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 16711885015) (lf 7969939303522319876164) (lf 16711885015) (lf 16711885015)) (lf 2105597) (lf 1116978477548601372))) (node (node (node (lf 1597575) (lf 1116992771199762486) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407757334) (lf 1062926485121433612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6912794663) (lf 3277149)) (node (node (lf 5301739535) (lf 666607518017028104) (lf 5301739535) (lf 5301739535)) (node (lf 1613893) (lf 9003001981259928535060) (lf 1613893) (lf 1613893)) (lf 16577880243) (lf 1135014320964337722)) (node (node (lf 51129237020685) (lf 107758515421240) (lf 51129237020685) (lf 51129237020685)) (node (lf 981902380672499858) (lf 882803388063350834) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389615707) (lf 138546787188752)) (node (node (lf 3020251173) (lf 972852292208590856) (lf 3020251173) (lf 3020251173)) (node (lf 1810525) (lf 8560280150977884684358) (lf 1810525) (lf 1810525)) (lf 3490065) (lf 9298023798844391161900))) (node (node (node (lf 10000343173) (lf 105560633049152) (lf 10000343173) (lf 10000343173)) (node (lf 1531963) (lf 7969885229540465754124) (lf 1531963) (lf 1531963)) (lf 108807751488355205487820872) (lf 3375473)) (node (node (lf 12013756563) (lf 747674510333100044) (lf 12013756563) (lf 12013756563)) (node (lf 126457193447558) (lf 1098976173398310948) (lf 126457193447558) (lf 126457193447558)) (lf 139104664576181) (lf 136352529055822)) (node (node (lf 1269903) (lf 1062957271447494724) (lf 1269903) (lf 1269903)) (node (lf 51133264076821) (lf 990899676335603768) (lf 51133264076821) (lf 51133264076821)) (lf 139105067245805) (lf 7895981168451274506268)) (node (node (lf 11745452199) (lf 8560054936911655288840) (lf 11745452199) (lf 11745452199)) (node (lf 778331) (lf 9003056061838852423768) (lf 778331) (lf 778331)) (lf 3309867) (lf 7896026217641687826484))) (node (node (node (lf 13356032135) (lf 1135012667536048192) (lf 13356032135) (lf 13356032135)) (node (lf 3959791645) (lf 9002758786880050085908) (lf 3959791645) (lf 3959791645)) (lf 15772246187) (lf 3375485)) (node (node (lf 5838659603) (lf 891794096455729172) (lf 5838659603) (lf 5838659603)) (node (lf 12175328513094792527882) (lf 972886377069330468) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130803) (lf 774704900767711248)) (node (node (lf 127005875364007) (lf 1044950569250971730) (lf 127005875364007) (lf 127005875364007)) (node (lf 1108004270019068102) (lf 1098993765584617528) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2105595) (lf 9150422815860589019164)) (node (node (lf 133603213615283) (lf 7305793433487435923464) (lf 133603213615283) (lf 133603213615283)) (lf 1925349) (lf 3260741) (lf 9150449850652492824628)))) (node (node (node (node (lf 90119) (lf 981883682330198068) (lf 90119) (lf 90119)) (node (lf 31339638464533) (lf 9003056017858387312648) (lf 31339638464533) (lf 31339638464533)) (lf 7852564517) (lf 3227987)) (node (node (lf 24740957921293) (lf 981902372551442510) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564847) (lf 7969885233938512265236) (lf 1564847) (lf 1564847)) (lf 1657395039200723052) (lf 94568939323436)) (node (node (lf 6107144219) (lf 891803992060379174) (lf 6107144219) (lf 6107144219)) (node (lf 43435743043599) (lf 7305793449980110340134) (lf 43435743043599) (lf 43435743043599)) (lf 136905775456473) (lf 864793387331960848)) (node (node (lf 102816082665643) (lf 666607514057605128) (lf 102816082665643) (lf 102816082665643)) (node (lf 104576584825608357357961242) (lf 8117540277710028996676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105537) (lf 1116978477548830748))) (node (node (node (lf 7158066364012550996100) (lf 864793388674187322) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107989974220161174) (lf 8560054939110678544396) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15638257831) (lf 3514795)) (node (node (lf 1224996691971784716) (lf 74773166489608) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 97926681115941660810297348) (lf 972868784883023908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2007157) (lf 107215269527616)) (node (node (lf 121506572230805) (lf 118760074313784) (lf 121506572230805) (lf 121506572230805)) (node (lf 51133264076883) (lf 7305793456577180106802) (lf 51133264076883) (lf 51133264076883)) (lf 16980598971) (lf 7516880912)) (node (node (lf 7315234859) (lf 1098953083654012936) (lf 7315234859) (lf 7315234859)) (node (lf 68725718556701) (lf 8560262138778398425162) (lf 68725718556701) (lf 68725718556701)) (lf 3293461) (lf 1116987273641525292))) (node (node (node (lf 13221666949) (lf 105560633098304) (lf 13221666949) (lf 13221666949)) (node (lf 138001260044443) (lf 8560280119092047478796) (lf 138001260044443) (lf 138001260044443)) (lf 136355080093924) (lf 3506545)) (node (node (lf 46732801187861) (lf 891789698409218060) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259987013) (lf 115454224302116) (lf 57729259987013) (lf 57729259987013)) (lf 139104664461493) (lf 13087146068)) (node (node (lf 2214830097) (lf 972886377539240006) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045637) (lf 972886377069330488) (lf 64327672045637) (lf 64327672045637)) (lf 139104664527069) (lf 9297933718055750565916)) (node (node (lf 16040452263) (lf 7969795155348894924808) (lf 16040452263) (lf 16040452263)) (lf 2105565) (lf 3244349) (lf 837768491569725492))) (node (node (node (lf 9195012228) (lf 119852807864392) (lf 9195012228) (lf 9195012228)) (node (lf 8389140533) (lf 7969795161945964691476) (lf 8389140533) (lf 8389140533)) (lf 13429788193594314407980) (lf 3408255)) (node (node (lf 1499287) (lf 990873288258060308) (lf 1499287) (lf 1499287)) (node (lf 1053962173196812426) (lf 1098993765584617508) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880279) (lf 864776894657298448)) (node (node (lf 1035923583015338118) (lf 1062968266563772504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1108003719927611542) (lf 1098997064119550008) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056431) (lf 864776897878818844)) (node (node (lf 8929043885775664726162) (lf 8560172030501967134728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925351) (lf 3211591) (lf 963869282075738164)))) (node (node (node (node (lf 1106053) (lf 864791188845625398) (lf 1106053) (lf 1106053)) (node (lf 7852171301) (lf 7969660049559096819724) (lf 7852171301) (lf 7852171301)) (lf 15638241477) (lf 3178841)) (node (node (lf 9887652997286160605188) (lf 119854284357716) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 565315) (lf 7969939277134040809492) (lf 565315) (lf 565315)) (lf 7852679251) (lf 107214598111286)) (node (node (lf 12550627475) (lf 1044926379995160614) (lf 12550627475) (lf 12550627475)) (node (lf 50033618231379) (lf 8560280133385698639910) (lf 50033618231379) (lf 50033618231379)) (lf 141303956185305) (lf 105558753935376)) (node (node (lf 129205167038635) (lf 7969660047360073564168) (lf 129205167038635) (lf 129205167038635)) (node (lf 138003542139035) (lf 9003002007648207601732) (lf 138003542139035) (lf 138003542139035)) (lf 3252619) (lf 810742495758942252))) (node (node (node (lf 4630585349) (lf 1135009369000837178) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136309) (lf 945832893065134092) (lf 66524279136309) (lf 66524279136309)) (lf 16577781927) (lf 3342691)) (node (node (lf 5570207763) (lf 945830694914506760) (lf 5570207763) (lf 5570207763)) (node (lf 47834058006599) (lf 1098969576328445988) (lf 47834058006599) (lf 47834058006599)) (lf 68727329169461) (lf 117660831105096)) (node (node (lf 120956816359564) (lf 129749620613176) (lf 120956816359564) (lf 120956816359564)) (node (lf 51132995625029) (lf 8560181060790966075442) (lf 51132995625029) (lf 51132995625029)) (lf 9298289549712696230074) (lf 138546787516432)) (node (node (lf 59926403915789) (lf 7969741112153366380552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810651) (lf 8117540285406610391122) (lf 1810651) (lf 1810651)) (lf 3178789) (lf 963864885774172204))) (node (node (node (lf 9597689991) (lf 105560633147456) (lf 9597689991) (lf 9597689991)) (node (lf 1126004372998013082) (lf 81367618846740) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7315742795) (lf 3252619)) (node (node (lf 83418980840616371454885892) (lf 990868890211549196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 57729259986953) (lf 129749620293668) (lf 57729259986953) (lf 57729259986953)) (lf 1117027414004498612) (lf 117660831318102)) (node (node (lf 319523) (lf 1098987168514957382) (lf 319523) (lf 319523)) (node (lf 1761367) (lf 972888576092618808) (lf 1761367) (lf 1761367)) (lf 1153060609606910172) (lf 810733700068573212)) (node (node (lf 1425580) (lf 891787497708126216) (lf 1425580) (lf 1425580)) (lf 876645) (lf 3440961) (lf 9150422829054728552500))) (node (node (node (lf 5033517067) (lf 7516880968) (lf 5033517067) (lf 5033517067)) (node (lf 3557138461) (lf 945837291111645204) (lf 3557138461) (lf 3557138461)) (lf 15906726061) (lf 13086818320)) (node (node (lf 12282159239) (lf 93464864047140) (lf 12282159239) (lf 12282159239)) (node (lf 1663117) (lf 1098999263142838308) (lf 1663117) (lf 1663117)) (lf 16577650871) (lf 981870486713761808)) (node (node (lf 7046750245) (lf 1062970465587028060) (lf 7046750245) (lf 7046750245)) (node (lf 66526426882121) (lf 1062977062656868408) (lf 66526426882121) (lf 66526426882121)) (lf 1153058960071049406) (lf 85767544700956)) (node (node (lf 3825639475) (lf 8560181037701221892104) (lf 3825639475) (lf 3825639475)) (lf 1990891) (lf 3424585) (lf 98961684283444)))) (node (node (node (node (lf 1597573) (lf 9298023804341949300790) (lf 1597573) (lf 1597573)) (node (lf 12148162708) (lf 76969572335628) (lf 12148162708) (lf 12148162708)) (lf 1099008067021611204) (lf 3391835)) (node (node (lf 11610988677) (lf 9298276023513268551766) (lf 11610988677) (lf 11610988677)) (node (lf 1614019) (lf 8560262109091584475156) (lf 1614019) (lf 1614019)) (lf 16846332147) (lf 107214866546746)) (node (node (lf 14698373275) (lf 909820589593149482) (lf 14698373275) (lf 14698373275)) (node (lf 102158438020456222074355730) (lf 972870983906426922) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1121531563521933528) (lf 1116998268757737488)) (node (node (lf 8633859947400709554314) (lf 801715503818375176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990912328639266970) (lf 8117513257211776352326) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244301) (lf 9297969755648862617644))) (node (node (node (lf 2483200005) (lf 105558351347776) (lf 2483200005) (lf 2483200005)) (node (lf 4362543157) (lf 1062926485121597452) (lf 4362543157) (lf 4362543157)) (lf 66528037642313) (lf 3260781)) (node (node (lf 12013707411) (lf 1062924286098661384) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 97860293378084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 112434676543674628493180980) (lf 13086916686)) (node (node (lf 188431) (lf 945863680263340100) (lf 188431) (lf 188431)) (node (lf 46734814781461) (lf 891820483057057848) (lf 46734814781461) (lf 46734814781461)) (lf 8389566573) (lf 7084324429206577840156)) (node (node (lf 15906218125) (lf 9002758780282980319240) (lf 15906218125) (lf 15906218125)) (node (lf 2072797) (lf 9003002015344788996178) (lf 2072797) (lf 2072797)) (lf 3326245) (lf 7084369478396991160372))) (node (node (node (lf 11208351879) (lf 9150548936441364922432) (lf 11208351879) (lf 11208351879)) (node (lf 8389140539) (lf 1044916484390027284) (lf 8389140539) (lf 8389140539)) (lf 16846266603) (lf 3506553)) (node (node (lf 12147990677) (lf 81370236092436) (lf 12147990677) (lf 12147990677)) (node (lf 57730333745161) (lf 972885277557686308) (lf 57730333745161) (lf 57730333745161)) (lf 8121147479) (lf 1117012567442522202)) (node (node (lf 1466531) (lf 1044946171204460618) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 972892974139195448) (lf 119311441748167) (lf 119311441748167)) (lf 1056863) (lf 7084369465202851627036)) (node (node (lf 102816619602099) (lf 990866690986672136) (lf 102816619602099) (lf 102816619602099)) (lf 942187) (lf 3547567) (lf 864790090139303988))) (node (node (node (lf 13624254603) (lf 1135024762163740744) (lf 13624254603) (lf 13624254603)) (node (lf 11658900736126495326236) (lf 1062930883168108564) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 1135037413930598572) (lf 107212853280796)) (node (node (lf 14563860629) (lf 111057050353700) (lf 14563860629) (lf 14563860629)) (node (lf 1941701) (lf 882796790993584166) (lf 1941701) (lf 1941701)) (lf 66528305946681) (lf 864785690750451728)) (node (node (lf 3825508361) (lf 1099005860212703295) (lf 3825508361) (lf 3825508361)) (node (lf 1549304248486510664) (lf 8117459212916736180292) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 8658034801) (lf 85767544750108)) (node (node (lf 3557187605) (lf 8117513223126915891208) (lf 3557187605) (lf 3557187605)) (lf 7315726437) (lf 3260747) (lf 1135006070466002996))))) (node (node (node (node (node (lf 90117) (lf 8043744285419708792884) (lf 90117) (lf 90117)) (node (lf 3825639461) (lf 8560280116893024223240) (lf 3825639461) (lf 3825639461)) (lf 7315693637) (lf 3490127)) (node (node (lf 7453250302387237781643) (lf 7516880974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581247) (lf 8117450179329202356244) (lf 1581247) (lf 1581247)) (lf 16040911023) (lf 107212853608476)) (node (node (lf 14496743572) (lf 129749620613156) (lf 14496743572) (lf 14496743572)) (node (lf 14832672909) (lf 1044926379994841126) (lf 14832672909) (lf 14832672909)) (lf 113643749955258445145505848) (lf 1116991671687872528)) (node (node (lf 90068884532267570048622626) (lf 630578718380752904) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 2040025) (lf 8117513256112264724548) (lf 2040025) (lf 2040025)) (lf 17249050817) (lf 1134992876326518812))) (node (node (node (lf 1204363) (lf 1116992771199991862) (lf 1204363) (lf 1204363)) (node (lf 135801968418983) (lf 747674507715854348) (lf 135801968418983) (lf 135801968418983)) (lf 16040927463) (lf 3293533)) (node (node (lf 11745222795) (lf 74773166325768) (lf 11745222795) (lf 11745222795)) (node (lf 11953940565910847266882) (lf 9003056024455457079316) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16846315731) (lf 107215269199936)) (node (node (lf 6241361941) (lf 108858027065400) (lf 6241361941) (lf 6241361941)) (node (lf 1089988771729391762) (lf 972875381952938034) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980599027) (lf 5637783568)) (node (node (lf 24741897609229) (lf 990866690986508296) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725718605909) (lf 9003002008747719229510) (lf 68725718605909) (lf 68725718605909)) (lf 3522833) (lf 94563637723180))) (node (node (node (lf 13221568645) (lf 1116998268757803072) (lf 13221568645) (lf 13221568645)) (node (lf 3959840811) (lf 8560181039900245147660) (lf 3959840811) (lf 3959840811)) (lf 136355080093924) (lf 3441009)) (node (node (lf 14161240211) (lf 801717705861644300) (lf 14161240211) (lf 14161240211)) (node (lf 1035945575395639430) (lf 107756703383588) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104933028069) (lf 138551552344142)) (node (node (lf 1564827) (lf 1098986069003329604) (lf 1564827) (lf 1564827)) (node (lf 64327403610181) (lf 1044942872669356088) (lf 64327403610181) (lf 64327403610181)) (lf 139105067245789) (lf 8043555121041219354652)) (node (node (lf 11745452175) (lf 801715504221143048) (lf 11745452175) (lf 11745452175)) (node (lf 778327) (lf 9003074076237361938520) (lf 778327) (lf 778327)) (lf 3359023) (lf 819754095744565300))) (node (node (node (lf 7305658333200028598407) (lf 9298276011418640646208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8389091357) (lf 765693304271880212) (lf 8389091357) (lf 8389091357)) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 5838921751) (lf 909808494965243924) (lf 5838921751) (lf 5838921751)) (node (lf 12175328519691862294538) (lf 1044943972181000228) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130791) (lf 810733698323546128)) (node (node (lf 127005338427527) (lf 1062964968028889170) (lf 127005338427527) (lf 127005338427527)) (node (lf 972895731106496662) (lf 990910671452045368) (lf 972895731106496662) (lf 972895731106496662)) (lf 2105591) (lf 9297996768450533867548)) (node (node (lf 102816619585683) (lf 7748515291257270468616) (lf 102816619585683) (lf 102816619585683)) (lf 1990885) (lf 3293509) (lf 9298023803242437673012)))) (node (node (node (node (lf 155655) (lf 1116991671688364084) (lf 155655) (lf 155655)) (node (lf 64325255864357) (lf 666609713080860684) (lf 64325255864357) (lf 64325255864357)) (lf 6778560549) (lf 3277139)) (node (node (lf 9887652990688889487364) (lf 1135024762163740750) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1581121) (lf 8117459186528457113620) (lf 1581121) (lf 1581121)) (lf 1657395039200723048) (lf 107213927022636)) (node (node (lf 10537361547) (lf 909818390569893926) (lf 10537361547) (lf 10537361547)) (node (lf 12322920488879339945998) (lf 8560172046994641551398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141303956283625) (lf 1135009369000722448)) (node (node (lf 96218878664843) (lf 666607515399782408) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510733439179) (lf 8560262135479863541828) (lf 121510733439179) (lf 121510733439179)) (lf 3162371) (lf 9298275991627431346204))) (node (node (node (lf 872488965) (lf 9298023806540972556346) (lf 872488965) (lf 872488965)) (node (lf 1107989974220062870) (lf 8707628891700623392780) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16040911047) (lf 3162467)) (node (node (lf 1224996691971784712) (lf 882780300131205128) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11953940565910645915652) (lf 990883183660941348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727597867093) (lf 1135014321366990912)) (node (node (lf 121506572181645) (lf 118753631862840) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933972369477) (lf 7969876243231931924530) (lf 48933972369477) (lf 48933972369477)) (lf 16846315707) (lf 136347495596048)) (node (node (lf 59926403964941) (lf 747672308692598792) (lf 59926403964941) (lf 59926403964941)) (node (lf 1567320846287716436) (lf 9002983996548232970314) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3326229) (lf 981879282807193644))) (node (node (node (lf 1105927) (lf 1116998268757852224) (lf 1105927) (lf 1105927)) (node (lf 855786745484361882) (lf 8707854071681992327180) (lf 855786745484361882) (lf 855786745484361882)) (lf 16644907238) (lf 3539313)) (node (node (lf 10182836931262867980292) (lf 909804096918732812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 40136939708425) (lf 118753161838628) (lf 40136939708425) (lf 40136939708425)) (lf 1135043461982863588) (lf 136352529055828)) (node (node (lf 4362346525) (lf 990900776048754758) (lf 4362346525) (lf 4362346525)) (node (lf 51132995510293) (lf 990900775847247928) (lf 51132995510293) (lf 51132995510293)) (lf 9445872513900345131228) (lf 6862999529118679597084)) (node (node (lf 8781505959233624260750) (lf 8560090965708674318344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2105561) (lf 3277117) (lf 837768492375031860))) (node (node (node (lf 1138699) (lf 7516831816) (lf 1138699) (lf 1138699)) (node (lf 4362444829) (lf 882786895388934164) (lf 4362444829) (lf 4362444829)) (lf 13429788191944845590572) (lf 3441023)) (node (node (lf 1761431) (lf 1044916484390510612) (lf 1761431) (lf 1761431)) (node (lf 1663173) (lf 1044953867785797668) (lf 1663173) (lf 1663173)) (lf 16577880247) (lf 85767141687312)) (node (node (lf 1035927981061849222) (lf 1098997064119550015) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777753) (lf 1044956066809086008) (lf 1777753) (lf 1777753)) (lf 2056383) (lf 9150449837458353291292)) (node (node (lf 8929061900174174208146) (lf 8707745983091911983112) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990887) (lf 3227975) (lf 98963563282484)))) (node (node (node (node (lf 1138821) (lf 864791189650931766) (lf 1138821) (lf 1138821)) (node (lf 7852171285) (lf 8707529812508821061644) (lf 7852171285) (lf 7852171285)) (lf 16443613413) (lf 3211609)) (node (node (lf 95118293049483) (lf 136347495825492) (lf 95118293049483) (lf 95118293049483)) (node (lf 581699) (lf 8117513229723985657876) (lf 581699) (lf 581699)) (lf 7852679219) (lf 107214598209590)) (node (node (lf 14698111123) (lf 1062940778773078054) (lf 14698111123) (lf 14698111123)) (node (lf 102158438020456222141603906) (lf 8707908129171172032550) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 9445854497302812360920) (lf 963875879145439248)) (node (node (lf 102816082649227) (lf 8559955857719852957704) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003407855819) (lf 8707908145663846449220) (lf 138003407855819) (lf 138003407855819)) (lf 3285391) (lf 810742496161595436))) (node (node (node (lf 1409392645) (lf 963872580610670650) (lf 1409392645) (lf 1409392645)) (node (lf 4362543159) (lf 972854491232010252) (lf 4362543159) (lf 4362543159)) (lf 15503777959) (lf 3211625)) (node (node (lf 5570453523) (lf 972852292678778888) (lf 5570453523) (lf 5570453523)) (node (lf 98531217821735768226848834) (lf 93462246801444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 112434676557187077582389332) (lf 119859854393416)) (node (node (lf 270351) (lf 134148203995192) (lf 270351) (lf 270351)) (node (lf 64327672045651) (lf 9002902918560800620594) (lf 64327672045651) (lf 64327672045651)) (lf 2072701) (lf 6641602571436743295004)) (node (node (lf 7315234829) (lf 8117315064743311228936) (lf 7315234829) (lf 7315234829)) (node (lf 16980353243) (lf 8560262143176444936274) (lf 16980353243) (lf 16980353243)) (lf 3227941) (lf 9150548925446248644652))) (node (node (node (lf 10134560903) (lf 1116998268757901376) (lf 10134560903) (lf 10134560903)) (node (lf 4362559541) (lf 882786895388770324) (lf 4362559541) (lf 4362559541)) (lf 7315742763) (lf 3424633)) (node (node (lf 10537312403) (lf 1044912086343999500) (lf 10537312403) (lf 10537312403)) (node (lf 57730333745221) (lf 134148203675684) (lf 57730333745221) (lf 57730333745221)) (lf 1135041812513980596) (lf 1117010368419266646)) (node (node (lf 352291) (lf 945866978798223434) (lf 352291) (lf 352291)) (node (lf 48934106587207) (lf 990902974870536248) (lf 48934106587207) (lf 48934106587207)) (lf 1139548161054703836) (lf 810733700471226396)) (node (node (lf 1573038) (lf 909801896486043656) (lf 1573038) (lf 1573038)) (lf 942181) (lf 3473729) (lf 9297996781644673400884))) (node (node (node (lf 9597722763) (lf 136347495596104) (lf 9597722763) (lf 9597722763)) (node (lf 8389042221) (lf 972858889278521364) (lf 8389042221) (lf 8389042221)) (lf 16980484325) (lf 117660831105040)) (node (node (lf 14429642887) (lf 6375800868) (lf 14429642887) (lf 14429642887)) (node (lf 14832722117) (lf 1062977062656868388) (lf 14832722117) (lf 14832722117)) (lf 2039929) (lf 85769423388688)) (node (node (lf 3825524745) (lf 1098999263142838335) (lf 3825524745) (lf 3825524745)) (node (lf 66526426865737) (lf 1099005860212703288) (lf 66526426865737) (lf 66526426865737)) (lf 8658067577) (lf 85769423749148)) (node (node (lf 31339638579237) (lf 8707754990291166740488) (lf 31339638579237) (lf 31339638579237)) (lf 1990851) (lf 3162443) (lf 981883680853704756)))) (node (node (node (node (lf 1138823) (lf 1116992771199664182) (lf 1138823) (lf 1138823)) (node (lf 16376045746) (lf 882782497342259212) (lf 16376045746) (lf 16376045746)) (lf 1892455) (lf 3490139)) (node (node (lf 11611119757) (lf 9298276025712291807322) (lf 11611119757) (lf 11611119757)) (node (lf 1630403) (lf 9002983966861419020308) (lf 1630403) (lf 1630403)) (lf 16443662547) (lf 107214866595898)) (node (node (lf 8043618171440365453450) (lf 990885382885965866) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 133605361377491) (lf 7305793452179133595690) (lf 133605361377491) (lf 133605361377491)) (lf 1153058410315186392) (lf 1135012667535654928)) (node (node (lf 8633913990596238000266) (lf 74770549080072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1126020867820241050) (lf 8560235114981610897478) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3293453) (lf 7084387488397454164012))) (node (node (node (lf 4630683653) (lf 105558754000960) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023605) (lf 7305793435686459179020) (lf 66524816023605) (lf 66524816023605)) (lf 8121098345) (lf 3309933)) (node (node (lf 14161191059) (lf 1098953083654496264) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768159698950) (lf 882803388063301668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 112434676557187076642734132) (lf 117660831105102)) (node (node (lf 778255) (lf 972885278027612228) (lf 778255) (lf 778255)) (node (lf 64327135158293) (lf 909834881834975288) (lf 64327135158293) (lf 64327135158293)) (lf 8389566557) (lf 774704902646890524)) (node (node (lf 129753983303820) (lf 765686707202113544) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810589) (lf 9003056058540317540434) (lf 1810589) (lf 1810589)) (lf 3424553) (lf 819754093060210740))) (node (node (node (lf 13355835527) (lf 9298122889031309770816) (lf 13355835527) (lf 13355835527)) (node (lf 3959857197) (lf 1098959680723779604) (lf 3959857197) (lf 3959857197)) (lf 15906726091) (lf 3539321)) (node (node (lf 12147925125) (lf 747678908379611156) (lf 12147925125) (lf 12147925125)) (node (lf 12101532535098123534344) (lf 990899676335603748) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 8121147447) (lf 1135026965952036954)) (node (node (lf 88255274414894044026257412) (lf 1062960569982378058) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 135804250415315) (lf 990907372917112888) (lf 135804250415315) (lf 135804250415315)) (lf 974959) (lf 9150404801462079504412)) (node (node (lf 100617462112403) (lf 1044909887320424456) (lf 100617462112403) (lf 100617462112403)) (lf 942147) (lf 3178821) (lf 7896071253637961613364))) (node (node (node (lf 11476787339) (lf 136347495825480) (lf 11476787339) (lf 11476787339)) (node (lf 11658900732827557789724) (lf 1098959680723943444) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 1957999) (lf 107212853329948)) (node (node (lf 14563860617) (lf 115455096930340) (lf 14563860617) (lf 14563860617)) (node (lf 1613965) (lf 909818389160460326) (lf 1613965) (lf 1613965)) (lf 66527500640313) (lf 94565516541968)) (node (node (lf 7046897701) (lf 1099005860212703327) (lf 7046897701) (lf 7046897701)) (node (lf 1549304248486494280) (lf 8560181070686570725444) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 8658034753) (lf 963856087936253980)) (node (node (lf 7852171315) (lf 8560235080896750436360) (lf 7852171315) (lf 7852171315)) (lf 7852597349) (lf 3293515) (lf 963869282075836468))))) (node (node (node (node (node (lf 155653) (lf 9150548929844295155764) (lf 155653) (lf 155653)) (node (lf 3825639445) (lf 9003001974662858768392) (lf 3825639445) (lf 3825639445)) (lf 7315693605) (lf 3539279)) (node (node (lf 1155085) (lf 136347495596110) (lf 1155085) (lf 1155085)) (node (lf 1564859) (lf 8560172037099036901396) (lf 1564859) (lf 1564859)) (lf 131407344877742) (lf 1116999920441557020)) (node (node (lf 14496743560) (lf 134148203995172) (lf 14496743560) (lf 14496743560)) (node (lf 1062970471896088716) (lf 1062940778772758566) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 113643749955257345633878072) (lf 1135006070465789968)) (node (node (lf 90068884478223274941366282) (lf 7231754255613330292744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 8560235113882099269700) (lf 1794139) (lf 1794139)) (lf 2105593) (lf 9150548916650155622428))) (node (node (node (lf 1597579) (lf 9298276005921082507318) (lf 1597579) (lf 1597579)) (node (lf 855784546461073558) (lf 8560036924712169029644) (lf 855784546461073558) (lf 855784546461073558)) (lf 16577798375) (lf 3342685)) (node (node (lf 11745222791) (lf 747672311309844488) (lf 11745222791) (lf 11745222791)) (node (lf 11953868501719538221060) (lf 91263223513124) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16846315699) (lf 107215269249088)) (node (node (lf 6241361933) (lf 111057050353720) (lf 6241361933) (lf 6241361933)) (node (lf 1089990970752647314) (lf 1044932977064607794) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980599019) (lf 138546787237904)) (node (node (lf 59926403964965) (lf 1044909887320260616) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133398294557) (lf 8707908146763358076998) (lf 51133398294557) (lf 51133398294557)) (lf 3178773) (lf 963864884029227052))) (node (node (node (lf 10000375941) (lf 1135012667535720512) (lf 10000375941) (lf 10000375941)) (node (lf 102816351084699) (lf 8117513225325939146764) (lf 102816351084699) (lf 102816351084699)) (lf 136355080093924) (lf 3457393)) (node (node (lf 14161436819) (lf 76972189745164) (lf 14161436819) (lf 14161436819)) (node (lf 1035945575395639430) (lf 108856349229092) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104933028021) (lf 117660831105108)) (node (node (lf 1237135) (lf 909835982755938374) (lf 1237135) (lf 1237135)) (node (lf 48933972254741) (lf 1062957271447273528) (lf 48933972254741) (lf 48933972254741)) (lf 141304224719085) (lf 774704905331245084)) (node (node (lf 16040452267) (lf 7231925392399170682888) (lf 16040452267) (lf 16040452267)) (node (lf 778319) (lf 9003056064037875679324) (lf 778319) (lf 778319)) (lf 3424567) (lf 9297978767246163886132))) (node (node (node (lf 1122313) (lf 5637783624) (lf 1122313) (lf 1122313)) (node (lf 4362510381) (lf 7231925398996240449556) (lf 4362510381) (lf 4362510381)) (lf 1941613) (lf 3359103)) (node (node (lf 1237139) (lf 945837291984273428) (lf 1237139) (lf 1237139)) (node (lf 99740291233317385788735498) (lf 1098987168514752548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130775) (lf 819740897712504848)) (node (node (lf 819750800901554310) (lf 1098993765584724050) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1108004270019068054) (lf 1044953867785797688) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2105583) (lf 864776895194464284)) (node (node (lf 6863008549520194945170) (lf 7969876220142187741192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1876163) (lf 3342661) (lf 98961281581108)))) (node (node (node (node (lf 155659) (lf 1135006070466281524) (lf 155659) (lf 155659)) (node (lf 64325255864341) (lf 666609714423037964) (lf 64325255864341) (lf 64325255864341)) (lf 15906709733) (lf 3424599)) (node (node (lf 9887652997286160605194) (lf 138546787516494) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11806492703664705568800) (lf 8560181044298291658772) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1657395039200706664) (lf 107213927120940)) (node (node (lf 12550643867) (lf 972868785353195558) (lf 12550643867) (lf 12550643867)) (node (lf 12322920488879339913230) (lf 8560235097389424853030) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 141303956283609) (lf 105557948629008)) (node (node (lf 129204361732267) (lf 7231790284410349322248) (lf 129204361732267) (lf 129204361732267)) (node (lf 138003542139091) (lf 9002983993249698086980) (lf 138003542139091) (lf 138003542139091)) (lf 3187075) (lf 6862999537914772619308))) (node (node (node (lf 1409359877) (lf 102262098165818) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558581) (lf 882782497342423052) (lf 35737953558581) (lf 35737953558581)) (lf 16040911015) (lf 3228003)) (node (node (lf 1224996691971768328) (lf 891787499385962504) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 125357547602052) (lf 1044926379994693668) (lf 125357547602052) (lf 125357547602052)) (lf 68727597867061) (lf 13086867528)) (node (node (lf 990878240020267148) (lf 120952655151160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 64327403610195) (lf 9002893911361545863218) (lf 64327403610195) (lf 64327403610195)) (lf 16846250171) (lf 138546787287056)) (node (node (lf 3020201997) (lf 7231871349203642138632) (lf 3020201997) (lf 3020201997)) (node (lf 1567303803656110108) (lf 9003002010946742485066) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3359007) (lf 963864884029325356))) (node (node (node (lf 4764803079) (lf 1135012667535769664) (lf 4764803079) (lf 4764803079)) (node (lf 1126004372998078634) (lf 747678904554389524) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16644907236) (lf 3277173)) (node (node (lf 10182981046450943836164) (lf 945832893937762316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57730333745223) (lf 120952453529636) (lf 57730333745223) (lf 57730333745223)) (lf 9298276040563618513076) (lf 138551552344148)) (node (node (lf 4362346513) (lf 1044943972181205062) (lf 4362346513) (lf 4362346513)) (node (lf 64327672045589) (lf 1044943972181000248) (lf 64327672045589) (lf 64327672045589)) (lf 1153060609606975724) (lf 7084360458003596869660)) (node (node (lf 12953444525) (lf 9002812823478508863496) (lf 12953444525) (lf 12953444525)) (lf 17181671640) (lf 3326269) (lf 7896044232040197341236))) (node (node (node (lf 2885787659) (lf 138546787237960) (lf 2885787659) (lf 2885787659)) (node (lf 8389140525) (lf 891794094777892884) (lf 8389140525) (lf 8389140525)) (lf 13429788193594314358828) (lf 3506559)) (node (node (lf 12282159251) (lf 1062930883168428052) (lf 12282159251) (lf 12282159251)) (node (lf 1810635) (lf 1098997064119549988) (lf 1810635) (lf 1810635)) (lf 16577781975) (lf 85767544340496)) (node (node (lf 3825524773) (lf 1098997064119607384) (lf 3825524773) (lf 3825524773)) (node (lf 48934106603593) (lf 1062970465587003448) (lf 48934106603593) (lf 48934106603593)) (lf 2023663) (lf 9298023790048298139676)) (node (node (lf 8929061901273685835922) (lf 9002893888271801679880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892547) (lf 3260743) (lf 1116991671688036404)))) (node (node (node (node (lf 1204357) (lf 864791191529979958) (lf 1204357) (lf 1204357)) (node (lf 64324987297813) (lf 747674506507878412) (lf 64324987297813) (lf 64324987297813)) (lf 15906676933) (lf 3277145)) (node (node (lf 11610988683) (lf 138546787516500) (lf 11610988683) (lf 11610988683)) (node (lf 614467) (lf 8560235087493820203028) (lf 614467) (lf 614467)) (lf 7718199347) (lf 981891933365026870)) (node (node (lf 12550627467) (lf 1098969576328912934) (lf 12550627467) (lf 12550627467)) (node (lf 102157552558725185994768402) (lf 9003056034351061729318) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153058410315284712) (lf 981890277923356688)) (node (node (lf 6862972516324592599178) (lf 9002677715489687502856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410684874907) (lf 9003056050843736145988) (lf 120410684874907) (lf 120410684874907)) (lf 3318163) (lf 810742496564248620))) (node (node (node (lf 2483134469) (lf 1135009369000935482) (lf 2483134469) (lf 2483134469)) (node (lf 66524816023607) (lf 990868890009927692) (lf 66524816023607) (lf 66524816023607)) (lf 9076870068535266164902) (lf 3178861)) (node (node (lf 10134659219) (lf 990866691188293640) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 1044928579017981988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 112434676557187077582389300) (lf 136352529055816)) (node (node (lf 778273) (lf 891820484734795844) (lf 778273) (lf 778273)) (node (lf 51132995624981) (lf 9002983983354093436978) (lf 51132995624981) (lf 51132995624981)) (lf 68727732019293) (lf 6715389547731715719196)) (node (node (lf 11611234445) (lf 8560036922513145774088) (lf 11611234445) (lf 11611234445)) (node (lf 14832853149) (lf 9002984000946279481426) (lf 14832853149) (lf 14832853149)) (lf 3260709) (lf 1116987273641852972))) (node (node (node (lf 11208302727) (lf 1135012667535818816) (lf 11208302727) (lf 11208302727)) (node (lf 4362559533) (lf 891794094777729044) (lf 4362559533) (lf 4362559533)) (lf 7181262891) (lf 3449251)) (node (node (lf 12147925139) (lf 1062926485121916940) (lf 12147925139) (lf 12147925139)) (node (lf 48933166948361) (lf 891820483057057828) (lf 48933166948361) (lf 48933166948361)) (lf 1135043461982748852) (lf 1135024766928781398)) (node (node (lf 1368227) (lf 972888576562495562) (lf 1368227) (lf 1368227)) (node (lf 103367511432038939215151126) (lf 1044946171204288568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609204256988) (lf 9150395794262824747036)) (node (node (lf 1573036) (lf 945830694041878536) (lf 1573036) (lf 1573036)) (lf 876647) (lf 3506497) (lf 864790089333997620))) (node (node (node (lf 10403029131) (lf 138546787287112) (lf 10403029131) (lf 10403029131)) (node (lf 8389042205) (lf 990873288056438804) (lf 8389042205) (lf 8389042205)) (lf 15906676909) (lf 878304192388087836)) (node (node (lf 14429905047) (lf 107758515421220) (lf 14429905047) (lf 14429905047)) (node (lf 15906611403) (lf 1099005860212703268) (lf 15906611403) (lf 15906611403)) (lf 66528306077785) (lf 1134992876326060048)) (node (node (lf 7046897703) (lf 1098999263142862940) (lf 7046897703) (lf 7046897703)) (node (lf 12691900403601495457864) (lf 1099008059235991608) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 8658067569) (lf 1116978477548503068)) (node (node (lf 64325255864371) (lf 9002902895471056437256) (lf 64325255864371) (lf 64325255864371)) (lf 8929278100447367282850) (lf 3195211) (lf 98963563331636)))) (node (node (node (node (lf 1204359) (lf 1135007169977581622) (lf 1204359) (lf 1204359)) (node (lf 134152566751380) (lf 972854491231846412) (lf 134152566751380) (lf 134152566751380)) (lf 7047274567) (lf 3178845)) (node (node (lf 774704907278172292) (lf 1135043453861691504) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1663171) (lf 8560280123490093989908) (lf 1663171) (lf 1663171)) (lf 16443662515) (lf 107214866645050)) (node (node (lf 1286173) (lf 882803389875388466) (lf 1286173) (lf 1286173)) (node (lf 133605361344659) (lf 8560172049193664806954) (lf 133605361344659) (lf 133605361344659)) (lf 1153058410180968664) (lf 5637734416)) (node (node (lf 8633913991695749628042) (lf 882780298319003656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126020867820175514) (lf 8560262136579375169606) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3326221) (lf 864785691287486508))) (node (node (node (lf 4630814725) (lf 963875879145504832) (lf 4630814725) (lf 4630814725)) (node (lf 8120639541) (lf 7969876222341210996748) (lf 8120639541) (lf 8120639541)) (lf 7584161865) (lf 3342701)) (node (node (lf 12013723795) (lf 666609717040283660) (lf 12013723795) (lf 12013723795)) (node (lf 126458200121538) (lf 891810587452260388) (lf 126458200121538) (lf 126458200121538)) (lf 139104933028083) (lf 119859854393422)) (node (node (lf 86441664369572614215221262) (lf 990899676537126980) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51133264076869) (lf 945863679390810168) (lf 51133264076869) (lf 51133264076869)) (lf 8389501021) (lf 774704903049543708)) (node (node (lf 1433647) (lf 7231889363602151653384) (lf 1433647) (lf 1433647)) (node (lf 16980353181) (lf 8560280160873489334360) (lf 16980353181) (lf 16980353181)) (lf 3162411) (lf 819754093462863924))) (node (node (node (lf 11208417415) (lf 981890279399964736) (lf 11208417415) (lf 11208417415)) (node (lf 3959857181) (lf 747678905762365460) (lf 3959857181) (lf 3959857181)) (lf 16040943787) (lf 3187075)) (node (node (lf 810733704834072708) (lf 81370236256276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12175328519692063694914) (lf 1044942872669356068) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7986896983) (lf 138551552344176)) (node (node (lf 1368103) (lf 1098989367538212938) (lf 1368103) (lf 1368103)) (node (lf 119311441649815) (lf 1044950569250865208) (lf 119311441649815) (lf 119311441649815)) (lf 909407) (lf 7084387479601361141788)) (node (node (lf 133602945179827) (lf 1062924286098341896) (lf 133602945179827) (lf 133602945179827)) (lf 106994141370981130044981282) (lf 3195205) (lf 8043645206227906461748))) (node (node (node (lf 13624270987) (lf 138546787516488) (lf 13624270987) (lf 13624270987)) (node (lf 532543) (lf 7305793440084505690132) (lf 532543) (lf 532543)) (lf 7584211023) (lf 107212853379100)) (node (node (lf 14563844233) (lf 118753631862820) (lf 14563844233) (lf 14563844233)) (node (lf 1941725) (lf 945847186716295206) (lf 1941725) (lf 1941725)) (lf 113643749955258445950943320) (lf 864790088797028368)) (node (node (lf 7046733833) (lf 1099008059235991647) (lf 7046733833) (lf 7046733833)) (node (lf 16711885015) (lf 8707755023276515573828) (lf 16711885015) (lf 16711885015)) (lf 8657969217) (lf 981870486714171420)) (node (node (lf 29140480991253) (lf 9002956938666584981512) (lf 29140480991253) (lf 29140480991253)) (lf 7047258181) (lf 3342667) (lf 981883680853753908))))) (node (node (node (node (node (lf 286725) (lf 9298122882434240004148) (lf 286725) (lf 286725)) (node (lf 7852204085) (lf 8707908112678497615880) (lf 7852204085) (lf 7852204085)) (lf 7852564549) (lf 3162451)) (node (node (lf 15944059559947) (lf 138546787287118) (lf 15944059559947) (lf 15944059559947)) (node (lf 1564855) (lf 9002893894868871446548) (lf 1564855) (lf 1564855)) (lf 1657386792662171752) (lf 1135014318951071772)) (node (node (lf 14496727176) (lf 882796792805621798) (lf 14496727176) (lf 14496727176)) (node (lf 61028197556295) (lf 1098969576328593446) (lf 61028197556295) (lf 61028197556295)) (lf 136905775554793) (lf 864791188308672528)) (node (node (lf 90068884532266470469812234) (lf 8559919828922833928200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398278219) (lf 9002956971651933814852) (lf 51133398278219) (lf 51133398278219)) (lf 17249018049) (lf 9150566931048665137180))) (node (node (node (lf 1597587) (lf 864793387868880954) (lf 1597587) (lf 1597587)) (node (lf 1107989974220161190) (lf 765688906225369100) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15638257863) (lf 3318163)) (node (node (lf 1224988445433233416) (lf 74771019005960) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11953940559313576148996) (lf 882796790993436708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16309182643) (lf 981891934036115520)) (node (node (lf 86322065875085) (lf 115455096930360) (lf 86322065875085) (lf 86322065875085)) (node (lf 8929206034056095482002) (lf 1098976173398360114) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599003) (lf 117653516222480)) (node (node (lf 3020251149) (lf 1062924286098178056) (lf 3020251149) (lf 3020251149)) (node (lf 68725718605853) (lf 9003056051943247773766) (lf 68725718605853) (lf 68725718605853)) (lf 3277077) (lf 94565516771372))) (node (node (node (lf 13221601413) (lf 105558754050112) (lf 13221601413) (lf 13221601413)) (node (lf 138001260109979) (lf 8560262104693537964044) (lf 138001260109979) (lf 138001260109979)) (lf 15638249700) (lf 3482023)) (node (node (lf 1220629) (lf 882782499154460684) (lf 1220629) (lf 1220629)) (node (lf 48933166964805) (lf 111055640920100) (lf 48933166964805) (lf 48933166964805)) (lf 136905641205941) (lf 119859854393428)) (node (node (lf 104463940632718) (lf 945864779774967878) (lf 104463940632718) (lf 104463940632718)) (node (lf 64327403610133) (lf 1098986069003108408) (lf 64327403610133) (lf 64327403610133)) (lf 141304224719069) (lf 9150359765465805717532)) (node (node (lf 11745419407) (lf 7305712368694143107080) (lf 11745419407) (lf 11745419407)) (node (lf 1810649) (lf 9003074078436385194076) (lf 1810649) (lf 1810649)) (lf 3178813) (lf 7084387492795500675124))) (node (node (node (lf 4899086345) (lf 117653516173384) (lf 4899086345) (lf 4899086345)) (node (lf 4362510365) (lf 7305712375291212873748) (lf 4362510365) (lf 4362510365)) (lf 13429734148749317144620) (lf 3383707)) (node (node (lf 1237127) (lf 972858889748545556) (lf 1237127) (lf 1237127)) (node (lf 15772377291) (lf 990907372917112868) (lf 15772377291) (lf 15772377291)) (lf 16712130743) (lf 837755296490422288)) (node (node (lf 1035927981531652258) (lf 990910671653404760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1108004270018969750) (lf 1062968266563715128) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2056439) (lf 864776895999770652)) (node (node (lf 8929061901273753084066) (lf 8117450172732132589576) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1876131) (lf 3162439) (lf 98961684234292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298276004821570879540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557072917) (lf 7231790286609372577804) (lf 3557072917) (lf 3557072917)) (lf 16443580645) (lf 3490135)) (node (node (lf 9887652997285959254020) (lf 117655261069396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 17181450430) (lf 9002902902068126203924) (lf 17181450430) (lf 17181450430)) (lf 1990771) (lf 963877534184423468)) (node (node (lf 14698127515) (lf 990883183862710310) (lf 14698127515) (lf 14698127515)) (node (lf 1728595) (lf 8560262118987189125158) (lf 1728595) (lf 1728595)) (lf 136905641238745) (lf 105558351282192)) (node (node (lf 102815948431499) (lf 7748299118475156291592) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510733439131) (lf 8560280149878373056580) (lf 121510733439131) (lf 121510733439131)) (lf 3219847) (lf 7084360466799689891884))) (node (node (node (lf 2483101701) (lf 1116994970222919738) (lf 2483101701) (lf 2483101701)) (node (lf 3825655861) (lf 891789696731381772) (lf 3825655861) (lf 3825655861)) (lf 16577781959) (lf 3260771)) (node (node (lf 1204243) (lf 909801897895477256) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 1062940778772611108) (lf 1630279) (lf 1630279)) (lf 66528305913909) (lf 13086916680)) (node (node (lf 120956816408716) (lf 127550328922168) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933972369429) (lf 7969885250431186681906) (lf 48933972369429) (lf 48933972369429)) (lf 16846119099) (lf 1135024762163740688)) (node (node (lf 7315234853) (lf 7748380183268449107976) (lf 7315234853) (lf 7315234853)) (node (lf 1567320846287716380) (lf 9003056054142271029322) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3490079) (lf 1116987273641623596))) (node (node (node (lf 4765048839) (lf 963875879145603136) (lf 4765048839) (lf 4765048839)) (node (lf 1126004372998078618) (lf 801722100888141844) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1925227) (lf 3309941)) (node (node (lf 10182981059645083369476) (lf 972854491702034444) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 48933166964745) (lf 127550328602660) (lf 48933166964745) (lf 48933166964745)) (lf 1135043461982863540) (lf 981902379597906006)) (node (node (lf 303139) (lf 1062958370959122502) (lf 303139) (lf 303139)) (node (lf 64327135043605) (lf 1098987168514752568) (lf 64327135043605) (lf 64327135043605)) (lf 1153060609606975708) (lf 810733699665920028)) (node (node (lf 12886327468) (lf 882780298319167496) (lf 12886327468) (lf 12886327468)) (lf 843877) (lf 3350935) (lf 8043618184630142189620))) (node (node (node (lf 5033271307) (lf 117653516222536) (lf 5033271307) (lf 5033271307)) (node (lf 8389140509) (lf 909808493555810324) (lf 8389140509) (lf 8389140509)) (lf 16980484331) (lf 107215269134352)) (node (node (lf 14429642899) (lf 91265840758820) (lf 14429642899) (lf 14429642899)) (node (lf 1941707) (lf 1044956066809085988) (lf 1941707) (lf 1941707)) (lf 16577781943) (lf 963856087935844368)) (node (node (lf 2617548809) (lf 1044956066809110620) (lf 2617548809) (lf 2617548809)) (node (lf 66526426882133) (lf 1098999263142838328) (lf 66526426882133) (lf 66526426882133)) (lf 1958079) (lf 85767142047772)) (node (node (lf 1482805) (lf 7969885227341442498568) (lf 1482805) (lf 1482805)) (lf 1892515) (lf 3342663) (lf 1135006070465953844)))) (node (node (node (node (lf 1335429) (lf 9150449851752004452406) (lf 1335429) (lf 1335429)) (node (lf 134702322573461) (lf 765688905285795852) (lf 134702322573461) (lf 134702322573461)) (lf 16443547845) (lf 3359067)) (node (node (lf 95118293049477) (lf 1135043453861691476) (lf 95118293049477) (lf 95118293049477)) (node (lf 680003) (lf 9002956945263654748180) (lf 680003) (lf 680003)) (lf 16577896691) (lf 107214598438966)) (node (node (lf 14698111115) (lf 882798991828877354) (lf 14698111115) (lf 14698111115)) (node (lf 102158438020455122562727954) (lf 882798990016839722) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1153058410315284696) (lf 105560632983568)) (node (node (lf 8633913991695816810658) (lf 747672307484622856) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1126020867820241098) (lf 7969939304621831503942) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3178765) (lf 9150395803058917769260))) (node (node (node (lf 4630618117) (lf 9298276008120105762874) (lf 4630618117) (lf 4630618117)) (node (lf 8120639543) (lf 1044912086343680012) (lf 8120639543) (lf 8120639543)) (lf 1908841) (lf 3244397)) (node (node (lf 10403094675) (lf 1044909887320743944) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 1062942977795899428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 112434676557187077582258228) (lf 138551552344136)) (node (node (lf 221207) (lf 909834883244310596) (lf 221207) (lf 221207)) (node (lf 64327135158341) (lf 9003056040948131495986) (lf 64327135158341) (lf 64327135158341)) (lf 68727329366109) (lf 6862963500321660567580)) (node (node (lf 15906218155) (lf 8707610875103090622472) (lf 15906218155) (lf 15906218155)) (node (lf 16980353243) (lf 8560280157574954451026) (lf 16980353243) (lf 16980353243)) (lf 3309861) (lf 1135001672419770412))) (node (node (node (lf 13355786375) (lf 963875880890449984) (lf 13355786375) (lf 13355786375)) (node (lf 4362559517) (lf 972858889278357524) (lf 4362559517) (lf 4362559517)) (lf 16040960235) (lf 3473785)) (node (node (lf 10537312389) (lf 1098955282677751820) (lf 10537312389) (lf 10537312389)) (node (lf 57729259970569) (lf 945863679390810148) (lf 57729259970569) (lf 57729259970569)) (lf 2023543) (lf 119859854573658)) (node (node (lf 1400995) (lf 990902975072010314) (lf 1400995) (lf 1400995)) (node (lf 103367511432038939215052822) (lf 1062960569982206008) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056879) (lf 9297969746852769595420)) (node (node (lf 63225878437907) (lf 972852292208754696) (lf 63225878437907) (lf 63225878437907)) (lf 942183) (lf 3522881) (lf 864790089736650804))) (node (node (node (lf 11476770955) (lf 117655261069384) (lf 11476770955) (lf 11476770955)) (node (lf 8388976669) (lf 1044916484390191124) (lf 8388976669) (lf 8388976669)) (lf 16980484269) (lf 878307490923020316)) (node (node (lf 10134659209) (lf 108858027065380) (lf 10134659209) (lf 10134659209)) (node (lf 1810629) (lf 9002812839971183280166) (lf 1810629) (lf 1810629)) (lf 66528306077753) (lf 810742494416699408)) (node (node (lf 7046750217) (lf 1062977062656868447) (lf 7046750217) (lf 7046750217)) (node (lf 1549287205854937160) (lf 7969885260326791331908) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 8658067521) (lf 1134992876326420508)) (node (node (lf 3557187621) (lf 7969939270536971042824) (lf 3557187621) (lf 3557187621)) (lf 1876069) (lf 3244363) (lf 1116991671688085556)))) (node (node (node (node (lf 1335431) (lf 100063075008566) (lf 1335431) (lf 1335431)) (node (lf 16376045716) (lf 1044912086343516172) (lf 16376045716) (lf 16376045716)) (lf 7047274535) (lf 3244381)) (node (node (lf 3154255887) (lf 630578720997998600) (lf 3154255887) (lf 3154255887)) (node (lf 1728707) (lf 8707854076080038838292) (lf 1728707) (lf 1728707)) (lf 16577880275) (lf 963877535123947578)) (node (node (lf 1946329101) (lf 891810589130145842) (lf 1946329101) (lf 1946329101)) (node (lf 1089990970954113218) (lf 8560181056392919564330) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2056315) (lf 7516782608)) (node (node (lf 1417261) (lf 891787497707962376) (lf 1417261) (lf 1417261)) (node (lf 1126020317460381850) (lf 9002983994349209714758) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375377) (lf 864785693971841068))) (node (node (node (lf 9463472261) (lf 981890277923422272) (lf 9463472261) (lf 9463472261)) (node (lf 8120705081) (lf 8560172032700990390284) (lf 8120705081) (lf 8120705081)) (lf 8121032777) (lf 3285391)) (node (node (lf 14161207443) (lf 76972189581324) (lf 14161207443) (lf 14161207443)) (node (lf 117661100425350) (lf 972875381952888868) (lf 117661100425350) (lf 117661100425350)) (lf 136905641320629) (lf 13087146062)) (node (node (lf 1269911) (lf 1044942872669577284) (lf 1269911) (lf 1269911)) (node (lf 64327672078421) (lf 972885277557686328) (lf 64327672078421) (lf 64327672078421)) (lf 114852675792889672658419804) (lf 774704903452196892)) (node (node (lf 11142328850567594819598) (lf 7305676339897124077576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353181) (lf 9003002018643323879512) (lf 16980353181) (lf 16980353181)) (lf 3244331) (lf 819754093865517108))) (node (node (node (lf 13355901063) (lf 1116998268758130752) (lf 13355901063) (lf 13355901063)) (node (lf 8389091381) (lf 8560036929110215540756) (lf 8389091381) (lf 8389091381)) (lf 16846250155) (lf 3219847)) (node (node (lf 1237015) (lf 882786897200971796) (lf 1237015) (lf 1237015)) (node (lf 12175256455500754599946) (lf 1098986069003108388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986667575) (lf 1135043458626453624)) (node (node (lf 100617059360903) (lf 990907373118521426) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116164807) (lf 1062964968028782648) (lf 135804116164807) (lf 135804116164807)) (lf 115457138689183988937637950) (lf 837755297430192156)) (node (node (lf 102816485367955) (lf 1098953083654176776) (lf 102816485367955) (lf 102816485367955)) (lf 1892581) (lf 3227973) (lf 864790092018352180))) (node (node (node (lf 13624369291) (lf 1135043453861691464) (lf 13624369291) (lf 13624369291)) (node (lf 516151) (lf 7748515297854340235284) (lf 516151) (lf 516151)) (lf 7584210991) (lf 963877533110681628)) (node (node (lf 10067542152) (lf 120952655151140) (lf 10067542152) (lf 10067542152)) (node (lf 1810573) (lf 972868784883171366) (lf 1810573) (lf 1810573)) (lf 113643749955258445950943288) (lf 98960878764048)) (node (node (lf 7046897673) (lf 5460866824533992112136) (lf 7046897673) (lf 7046897673)) (node (lf 1777879) (lf 9002902928456405270596) (lf 1777879) (lf 1777879)) (lf 17249050873) (lf 85769423847452)) (node (node (lf 64324987412517) (lf 8560262102494514708488) (lf 64324987412517) (lf 64324987412517)) (lf 7047258149) (lf 3359055) (lf 98963563380788))))))
set_option maxRecDepth 524288 in
private def p18909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb02128c28504a1306e086812e9833120c24083f4854b0a441524c1782a601b40c34b9d973a2e2c1688b76973b0b5c1658b9c981f2fb42cb4c0d8ace158428d4c0981d60d92603c03717fd30160a98071030d2ffe20182aa8bc7189c2f14a05827e04122d4c6270b5116ae2e785aa93f327e4502833713cd2fa61f483eb0a611636219858c97cf1034214852282c715ac2b4816303952d461418589051d1466200802f0a31205e2008be68c831014229815300da30cc0c28bed0b6118de291857f0ae117ce03881848b87170c0bc8173154d170e57c816f158516f601882a68b2b199c2e1459381d604122c8c6410bfd148e292852307e905a60aa81688b1b055440b451d85060a3a1fbc49707ea138c26842c58842013c15c406b87ee01ac5b28acb081a2d9c2078b6908222cfc01e82c50a33053c249c211035e056a162c5b70b2a178c2d985910c6e01ac5b28411167e0a44565803d081e2da42068b6707ee14e40d782ab08d60b142288b5088332b2c1088b6880d701ac4eb817d15950f6e28e85630a310bce60f85b2858b0d3c1a4833714e62d8c5ac80bb092501f629b846a80d72fa45b482f300d62cfc20a8acb16ce301c2c982f300d6301459f406b97d22da4162849116b20f6c1ec82f300d6008c1fb83e507c616f45b18349181a0a8c2ed858d0be601f4519807908322d422dec5bd05da2d42494c5e70bb516f61798be916d20b142488b5907b60f64035802307ee0f941f18c0d17fe176c2c685f308330b8c1c2832480fb0a845f4843700fa1062249c3e507c60cdc60742c598122d9c20a8b3f05222b2c0a782f300d6008c00d8be916d20fdc1f283df181a2ffc2ed858d0be618ac03e8a3300f201dc5a88b1908aa0f74171841f070a2bfc20e8b49058a0f9c1f283e307be05ac1928bf480fb0fdc5f48b6905e6105459f8c0d17fe178c2ca85b71596309400d807d16a230642ed858d0b7a2b2c0a7806b00360f9c1ef81a308aa05c40c2849315fd01f60a78929010201fc03e8b1903462fdc5fd8a72981330245654bff85220a9c01b8a3300ea2ffa609c3e507be0b02604c46505e62fa421b8419180a2fa41798c0716d2164e5a88079146600d40b88aff0b2616f42c685b11825164e1798b5101022c642298c07029e01ac00d83e707be0614249c1bd02d10bce60e8be916d2306c1f383e5159630bc6158b3f008600a42498c1714e600e420a8b67029e0fdc1ef8c0902d22c640de8453034a056c2d885b50b1a164c2de864d030a30d403882f316c5124e248849316b203145914c358a6e0d3425c42f385e62d4260bcacb18360f9c1ef892902e22bfc0b481c7182d30ce0a780350362056a618c45108cd30be1f383e5042a07fc5398b23008202e40144c2b959600f4148814f18362fa45b48c2b007e01045198a7317f2178c2ca85b717ee068c60c4c2b959600f460d8be916d20fdc1f383e5005230ac2f185950b6e306401e8c2d829e08440d0815a98570a445fc82ab14e60cdc05d8b589853114c0d58466984f14e42344c25882a2b2c01e8b3e983b307457f4c23854e11ac610c5df183f194431b4c1d82e22b2a60dcacb00aa05c457f4be987ee105c5658b3f052200f460d8be90b6e16542f182a697d32fa45658417167e00f40a783f707ce0f7c4948c1d02b605c40be8aff13ae01540b481c7182e083c5394c1787ce0f940208c16983b2b2c20981af16cd306e20b8b3f07ca0f7c16482d71692275c02b82c098332c64604c3e707be05c46044be99596105c59f803d05220fdc5f48c0d054d2fa6565841316ce301c035801b029e0f9c1ef85db0b1a16f40b88aff02d207040de8be91631305e05a8028982b164c32684b89827053c1fb821102b5304627880f504512ff603a8bfc981b30345a482cb1806275a607cb5907160c92606c3df004a006c1604c0b8be619742ed4c0995fe07040b44c07834a06c458c80771465301620a8b6708a20a54565841716d20fdc1f1806b004a008c17d8a3303620bdc5b18537016e18d42c685f305c60e141c3832516b1300e00d801300d130062f9865d0b612ffe1488bf914e624a41538037006228cc4eb8bfd80e62fee07b814697f3101c01d834f05552fde204821502b52fd627880f506c9169e06885b50c7e169a5f9c5f30cba165a2aac5070a1615c2236c5090a2215c2234c46d07a211a205bc45108d502d605b80b5028d154e2a985610aa92f460ac821717a1001e0d4800697bb2f742de4bf18abe122c33286418cce19025f7c65d0be5179e2c685e697db19742de4beb83de0372003c00700062fa622981848c6703ac0a3460b8b26182a2c7c58f0c652f9e29c846a8bd3163c2f44be58bee194430445fb8bf617025f1c29905592f862358bdf8be62f7632e863497b715d42454bd9817203722fdc5950bf516fe32885be97af02ec06e4bd581de03cc01440f181e203b40144bd381ce0394014481780c205aa26ac07b03860672267c4d507c6133a117c239047a08bc40b432997a60ca419e8b3c97a72cfc1988b5897a302e424e81e8979f03a40824bcd828204ba5e5c34906622d824f7c2c905ae0b4c4f741fb83f6081c0f88203158107ee5e581fb04222ae25e5cad303ee2c9a5e4c04501b925fe1488345054900b6016897f005600bc505497f805a262401a897e805b00b401980391301) (ReplayFast.packedGroup 6 0x2040ce4cc9880a056c17980b6998f103c2234cc5883a0aca661c3591983015c1614cbf80e211541714cbd80de023a25ac5b50c7e12d265dc49b099532e606284a703d932de0248c50996732cc04547d384ae1f4a65ac06d011d32ce2cc85b2825704ac5e44cb18e9a1d2c12c875685030b4420e804d050132be1ac8582995b109c1614cab882e0ab2654c4110559329e144828303a5329624d8c0499470a1c1448ca180aa059264fcc9f0faa09643e44c9f84be09a441344a1894a128264ec0eb079a158c1b34c9b89b20dc427e410181d604021cdc1190a5e0e6a64cc5850a2d325e2c283cc98af315c146422189be038c11045ad8b7216b264ac40b0551076e078802903b608a2244c47d091130b621d8c2c86d303d41b4450189b2140205fc0c3017e051a649c285021a051a648c10d04a132260f78c8903f5323e24e84d0889b0ef460d444b88960f7c2264c8d83120942645c09b1835322605c81e4990f03d41b34c8581d60d9a636c29f053a0e62300cc6d0c0130ae61580aa990716742f2458f8b1e17723cbc2850f2d32060208053005131fe0748102988b043c1da812e90170f841f884d0900b103c26847f78c8a121a3f6cc6905511f860af81e300511c0e24d8582891b202c246857d16a21f82246c80b0fee11f43f6848d07761c0c63f814d0fc216241e6837f087a20142458591188931fe38187f70142202c23e87ed18fb10f40338bfe98f7105c2684c798ac6159c2a84c778b3a18f2407c525033a06ea3cbc52b049e128625085708eab0ba418245ff806e023a296c52d04a1155e29383b30aa1123638187550f2e202c3f687e1087a019c2c48557091a167c2ba85ff101e31141dc88050fa30dfc1e6479784d6095c13787970fa2203c63ac4770a521604639c3b90aa131c620b8be298df035c069802898db18341ab4c6b86fe164a634c5b90bc916562ca859e98cf051407f439f8a5e0e7a632c0e90451318e2148c6180aa05a262fc42902d1317623e830a98b7019c0554c5988660b0a61bc405036230cc179846a8aaf1c0c0a48067186d12360a48c370fee168423e864909150e7608c852f0739121e2468557090d315e2d085d498ab103c2244c538c8a122a622c7f710160284621c47d05620c32325c5d70c9530fe0298068987b04242908311071130de05580a10fed30b623e848a8cd719ac0554c2b8bfe167a611c42918752ffe055866b09152fde30585e097cf14841c4497f828a0412336c015185d014e0288053028d18c609e86308cd7168c3254669881a1112333c0a10155199606284a703d5198e008801d01b9197e1488c228cbb0a1c615465582aa30f2328ca91188501f6200807c8c9b05546224647851230da320c15517cd18a61488bfe8c4f06c432045bd852216f22f9c4550be5186e01c8bf68bb3102461642e5807e01a2146c27d0519060e0a98182830f054c0c3418582a6061215cc29505c90ace14982b285030a4c15c422184fe08820dfc281037d0b8614a82e082b7053c0ad42a785220a9a189c03b12fd0a8e14882a285570a4415542b585260ad215bc293056d0aee14982ba852f0a5c1894319852e0c6218ac29706290c2e1e2830a8baf17642eb45a38bb2168a09ec6290279180e31486028b9f18a430d45a18c5216822e6c5cf0b9916e62e785b88b3b173c2ce46238c4e188a2cdc6270b35191632386448c1b195430645f18caa17c230cc6630c3118b6333862c8b17199c2c546178cce185a2ffc6670bfd18fe31f864c8c4318fc31046158c7e18522e5c63f0b95187e328861e8bef19442fb45c98ca217222ccc6510b31184e32f86128b5f19742d7400f8cba003a303c65d0c0d157e334855e8c6319b42af462f8cd6157a316c6650abd0f7631783dc8c5718b41ee45af8c560f722d6c63107b904f62d7813c8b1716b409e400f8b16003a249c14f0802124a1c4c3c107110d561e1835486af0f0c1ab430d878a0c3216fc29505bd0b8e14a82e285bb0a5416e4317852e0c5a156c29905590a3e141828e9877055461d4c05853e30fa0b1c45518090296052816297f30a445fc4c33880a30ca609c05718250b1614982c498a310445f141cb8512072a0cac157032906660ab8198832f055c0cb42e9853a0ba2113c287044d08ae143822a863f0a7c18f424d850a0932125c285049505ae0aa816a82cf05540b3419b82ae066a26ac15709a907960ac81e483d305640f44327853e0c9a190c29f064105960aa816485870a6c1614225850e0892114c287045107b60ac81ec83cf05640f341eb82b207aa0cec15703390b0614d82c0857b0a6c15e42bf85360afa192c29f064930461438c10989f00ec15445bb8caa16ea307c6290c1d171632a85c481470294051802885530a441544b81850e139c074822895232a441968347068629fa548ca9106760cdc5404a9195220d3c5c04323853e0c8a626c33b1705312e2068448855b010c1564c49850e03a411246538caa194a623c85110ae0c4442e444588521112622c1c1032d310e5438b8d065e2e1a620caa117220ce45dc454b8ac6159c2a54323894e0314191424f850a093a61fc0bb064930f661c8c3a822b04541284c3b80aa05aa61cc431085a15c261bc189049930d6197833913c9160e14f80bb06450a3e2c1828e985f0a7c1914c2b81d208aa612c29b084e)) (q (ReplayFast.packedGroup 6 0x2a5a6d4c415055910b602a842c98d30aac1d589b78c3e177a4d3c9a716262bcc0b78a06934f31a44d38171136d31a60be8c689b4f0d241554ba785ae0b2c5d34da5887e10f444949fd86920cc44fe4da382f205bc5834da1869233726cfc17315611fb65f0840b007a1fb26cec40715e931a6557817715e52ab65f08c691a59265e55689b5134a265c0ba899a936b36740bd816d136936766ce89da955b367c0bf817302f22ab26cfcb03154a05dc5674b0382fa05bc581442d885a05a26cec1711355366e24884b89b3313142244d978846365620684469b27275c565816f15fd36465e981049b1f0cac1a189fc818b129c0624a938ad215942a848378872122a3c5ca93066e2a0a1d3c57d05190e262908109074e0e223b0c78b04b209bc3b0478b8f16095c41b4d8d8dce1c6a6c5c71b04ea1bf2373c6e70dd2098c3844d8984ba097c3b646e784b209bc37345018bae14025e3c37f02052f0e5e38bc298e711dc63948198fc608c440c40c5818a0c926c3c9df05962d1a6bac1d91aea093a639c5690aca31ca6b4c04f1ad136166c282690dc709bc3714d858dea099c3824a1194ae00d45084d8396922d941648b3e9b0309744134d7f84b21d7a6bec27510c535de21582bc8ec7094c13382690ec5216642c8d7706e20dbc41d47ad881a1eb23e0c4d90f8135ee13382690f152e465c88bc505922e8a6bcc43914062e841658b8e86af01d4039814682731364158813906ad15be2b2856d06fe357c2b783cc9aef210c1b6885290b3216441e8373109d15be215856e9aeb04fc114413d821204f26b9c423088d299e00f82c0825702e4095456f94ce15ba3c6c3eb07e2121239bc7370e66095c3c6473784ce094c39b4d7182aa056411346198ad215942a6455f878630f429086190abd1eb621184428f531d1413787b68f4b09d439c47a38f5a1e943d4836f0f4535be1b2836101e60b026b6c29f05360d825cec60318852afe2b2856d01d60e04289849b06c91ece0ee8c648f5f080455f47ad8f5a0dc41b687ae8f5b1eb41b987b295132b8c1658adc861b0284186456f9aae0af41608101003a15bc09480dc90eb043c09640ef86ce03bc1b044af90fe21d425787ee861b038c186460189621232186c2b109be180418640ef81de0c92540ca8115120b2454c4a6780220b0252aca6714a904e609c830c93df2e744f74d6b85ae0b4456a4d6988420aea6b3c11902220c9207ac0f504552e961be851a8a0b0dcc255850495cb281c5c982cb17492af610a834f19b929565728a5504022af26b2c06102d1358e2eb850293df27fc4f789e493eb27d450482c913d935865428b331545356e6ad8d61133a0b1c4cf4d61859e0b5456a4d5f86fe32126aec9a905962b926adc9a115b20b2c5704b7d817207a2048c2d105ae2df2046c091000602326acc0571849355e02b82c09a570344006808e8333006c0cc45a7806a169a3f0c1590fc1197e201865e9a4701b46954cf3806e348a651c03719e5195665186549a9f0d0c6a741438182050a66ec40b19b9313e1fe8c4e8c37053c30d4d55806e0aaa6a8c403016d30f61d28c3c9a5b102c6964c9d83563542017c03d005d301e1bf8c9c8be70a44603415382a617ca694c3fd1a51354e205834b19b9354603684530309353e20382d50551353605a80dc990f13c46434d4b881e143c2224d49884610942b84d47831233f25d4cba9177a0e1c5d94d45841208344d44d4387da0f942214d4180be0afa69fc42b058115be2b7856d01e60d9c69ec05b028d2cce1a4834f1539299e53381ff03fa2a3a533ca67042a2cca0a1c1431a7712840f54d39814211f41864d37893a132a66ec03d19b9313e1648c4e9a6b083c0d68d1a9a6700fc67dc05500d133661c38cfb19b134c61a9886e9a5f00041544d2d807a0a9a023c04717c534ae0d38d1c8b1f163c1534c838556320c0474d2985ae16f2693c04100d134963c080890e55348e16982a69a43320c1534d1f817207aa68ec125011d346e1ff803502b5346624e80b9042e07aa5f0c40b17c1345e65a8c830c51345627e862f8ca618ba689cc0b0c51344622886090c1617dc2f082e3000618a2687c4171a1b01245f14cdb8356336a685c3f1064d033e06785e488c3020423082e89a1312740f54d07893a134a682c3010aa1184e1bb85dd8c261772681c57d08fa0534629c28d18a6174a680c0bb064133fe02b82be877b16041de83cc99fb14bc08c825099bf100c66f4c5980c2316266cc06f19b1186e0d8861a99f70f6418b45a78b4e30ca67cc211035a056a67bc527072d022e037808a85c301bc17042b7883a0b4402682b685c311441704c1788a606ac60b4bc7878e2f1a067c5ab019d33d6075836299e70b1c1534cf18ace158c264854c86d313c41b44be1807a056a4c2c06f08a22f8417045c982b609ec2e485b2805f00d40178984991f085c647438b87163012677c03d08160aaa676c0b3092a0c5a675c41309a5337666e815a8cb7114c23545d78bae196a674c63f0c71339e2bd828c99cb0fc42654ce388a6119a670c3eb07c6112266fc2ab1842119a66ec5b70bc60aaa66dc45300f933661c382e285e70bcc2334cd798ee02da66ac49b185d334e29e8cc899a3143c2214ccf817207b2410c233104133362098549099513361f884cc999701b4045419d88c2) (ReplayFast.packedGroup 6 0x1ee2244cb2d15bd11ae24f832487f32eec2f6413d882e134a066c00b0199021e050814b04fa0f141d38d030baa04f4043430b89ce1972043c5d30c8a175430185a10afa0534244847d01420fe418580a908a20224043846b17be0b8a3f9c7f303b22e026e2c4d906e237125eec1a908d62f740b14cb199621d8c6c4875c9bef14f405b4d1d80de3472682c3491aa9033e01d80ce99f312840f64755838e05a2099c40919f102b62058d54814f029c09980ac8a0715e42e885d30ca619143aa8502889b14a42c08d05089937d60a68c2b814230ac69c4c4b9b7e312a6f9c3df07d6134a0ccc16702ca0fa40cc45958b2a02aa6f8c4e70a3528ae1888b5c944328840d08a2a9bdf06cc50c4b2d84022cb40fe8a869bdb102c1ff8b429b3b0ff46ce4deb967e2d6419c8a72973f2e7c5bb4de9990e359407a4de78066047c0474c558a1e31526a6c0411a9a04a45fd4d6f898a35ba6f2cc7719692e7e5cf8337172d0c5e248831686c313941b04117884e0af2089c1170225378e4db83ac8a5f179c1594119823214bc1274de1884e33022ebc5d709fd377e20784ca9bbb250465588b888b70a74209845a8227044c0144d6f8afe145a18dc31b09d235ba1cfc119073d366e20483330a7608446cd4ddb878a0f044404dd9884a13a41fa4dd7838235926b6c3c5078235b2661ccaf07d6330a6eac34912cd374e58d81210bf218841d6445b88b60fd26e8c0371636302c15342b984223372038c3c5078201c422a82b8948f315c5238c889b9f13942894dcd995e258a6e5c0431b6d36f60d78816984f06cc6134d87930a12c46194d6d8bd6179c2fb85db05be000c1534b1b878a0f0458d4d6b88a6060a644c3c1191133161e083c309220a5a649c01d185d2fde1e083c3066e12445fb8628991314dc1d54bf797ee0a5a62dc6150bd9315e1e283c108a20b725e6c3c5078633125ddc61506ed2c6e03782de957704841d64a8987820f0c058831494cb0b7c523cbef0c39290602682b4947b0e3c192832109d232124e4c33119b90b8e22882e2937b0e043454433850e139c2b8406180c210ca100c201042a07fc532499f96362c7416889bc8fcf28f452082c9148d18063008d6b151110ce21982c08c0326944ce82c9133d12be27683668403294c1008aba88930fa41f08448895b12bc30087e7095a21ca4e2c9c9138e0b1c4e246018956180224fc4a3093e15c256bc33315ad2b9e19b8ae6975f10a40b544978932125c2b84501829a15ec280828c8a7f14841d1853e969f053462d482989c613841fa48098b0e14723e7c14d0f9d1fee5ac8b69066e2cfa3f9c0e909ce2e040818d1919311f760a680a10afa11f45ff47cf98ae02aa3e6c0411b6d1d562ad848a8d1713941b34415857a35dc1dec42f0ae10a266a484428337327c3f94143882a2f8a097cd87169d042e1b8813881af16141c183cc81a7035c06982890146051c0858c6e825b10f468140d996a2075406c88031b7a0eec645812d025e36d4098841701ae2f8a097c80907060dfc09884cf05320dac14480d301f2035c5f183e307ce160c0f580a3028e043c1de412d81b20f2c1bf8383100636f41dd812f033604b407c8142833704fc098814386d603f40a1412f877611dc622812f0aa20c14085852505d1050e069880919160a24267868b0ada066c0e38147021e050c19083bd83f6133c1de468b88961a2c0e489968d17202426780d319160a240cd81c7028e043c0a18321045232241dec48d0ff61f3464f419b825e0504087810b0ea9036640182891b7a0eec1e685630aca04c406980d701b235b40758d5f1812299c05186331926043c0858c0518de0fc41f1806105d22f8c0e58305036e066a06cc3bb1b7a0364502812e81b30eec6de8803077a0f342b185650b0a04c406b80d901a6306c0978bcd021601a402a865d188a133c19087dd05d632243458c9f0fdd1a2e246844b0f9e08fc34547dd83aa01a402a8755839606dc0c6875480b7016c15f425f84be09a441447cf899e12346e587cf101a1c143f18baf0ff11f3e5dd87dd04b21f3a6e5c7ff0872365a5ddc4ab06e60e8c5df4baf8872340a404c0d90261200e5a881d28ff71fe43f78807027220323f9c84504a620c23e6cbaf0ff61fcc1d18bb906221f3412c87da8fe720243f981391005202642e826910112ebe25584ad0ff71ffc3f881390ff520de5d78bc5070e2eea306c579106d04e623e85790872122c32186490c1a04e25c2cb8f066a2e1209cc603027133962098ce508f1372624d831e973b2e743244dc787d6110a6e2c4390a05299e1f78a669b870db4365468b891a1f7c3ee885908722ea2344c6890d1600a26e0c49d03d936fe1ef83e908f136f604d8dbb96a207526dcc47d061936de02b80689ac7358c1464db588ee154a6ccc45908f1365e3ff87d90e02340c3f84cf3884e111a668c42319a1328e1fe8cf2831f100c6514115831e04526a7c0311a9d1ece27587b281eb13c407a4d65886635922b4c5690aca108c6cb8d990a9928be51b8a2f059228b26ccc4c91b31206e40d8237047e204260ecc1d16c9206e40d823310852c3e587817b02ea2aa2587caeb02da2c3a6d9c17502f62aaa583cb0702e22b4a6d8cb0116d605c45664daf8da21b5c18886c8942f06cc0d481af142d36b621184849b57194454883450656))) (q (q (ReplayFast.packedGroup 6 0x32d2330cb0f1839195e0b98aa88ca303ac4de462d81421f3a1f3cb0516e205c4568401f95fe05c45b2401787ce0fbc2238017003e01a40aa89968b4705341d3453f8fee195a14fc23f08760a7a240c481039514d62b1851c889b0d6462c43f394d219721f6c34b06722d6a1f2c4e308690ede54886510cde1a8a021c04300d10dc6018865e86d3098c3f1436386c609a4133878286c720041378752853f15f4629429d880e0aa204ec38301390a6e1688b388533274416489da82730b2c16b8b4c821f0e0c3f9401986e20fb41c18018815727ec1988a02813b0ee464b402785ae2c7a012c4e7045500860508b4e80330d8c00c8021021e2e24342829f0d5a0ee435c867b0d7a1afc6a183a508722eda010c019021e2e2435c86b50d7900660878b890d0a0dc400c83b91b5e350c01080d9004a04e436240258d0a10e433e829905360edc15886c30ce619fc05583a50fba01946bc40218cfa1a9a00cc29d021e19f40138021004a006414f83b90d5e168c338869901b231d404e86790d120e940448a44853b043c33e8685004a006414e82b10d8a1b0c34f8c7507721a3c339844d1a861b4433f809d08720e940448a48853b0a7c14d8371172e0f1c5cc810f17121a1406c8d43173610e436486d7074a1a0a087c67d0d0a0a6c14e829f0d261a6c08786a1073e1b6c1b186d506221b746a186b708720ac45cd410f8d2619f434a83a9021e0da434a86930752036434043698d0a1a6c1e285730a420dc41f983e509961a4c25583a30d8214d429f86610d2e1a1c183862d09b619d45df83690d2119d6342837107e60f94265869309560e8c29a82fd178514d634a8693074614d41d48685095615cc34d83c507e60f94265867d06e2350c2d1810f0d1a1b5c23e843912f23452087c29d053e0e7c08786748d231a1414e829f078e350c34888368d870a7414f87d28d8325ac1e389728d2f0dc414c829b053e2e7c1e38ba28d2b1a541b186930d0a12ac34b43698d261a14255829b053e0da434bc3c70d260fcc1f284cb0cfa0a6414d829f1772350c5c886968d770764632469d88fa18321aac311026f0d5409b8be68d371ab434983f307ca132c33e868506e20a7414f86bf1a861b0c34d843909560e7c5e086bd078e20da349c6b90d9a0a7c14e867d0d3a0e7c36385210d0a15cc360829f053a19f434e839f0d8e0f0434986850d921aec35746c184fa02aa358c5db17f11a5e35883110b451a1e1b8829d175a0f1c5d5467d8cfa0964055467d8cfa1a5c06c86868d670f1c182467d97121a5c35986850772350c1b180d90cfa1a0c33c867f08720ac41db46bb88fa10e45f846b38d6619ee06c867a8d671acc342837105320a6c14e829f0d720e941dc86bf1a861ab421c8d7917522e3c07e8a8a8d6b0c4435d46938d0a0a6c14f86928d671a1436b86c70772350c35986bd08720edc15883630d9d1a5e12b80aa8d27136426d86928d1b0a6c14f84d909b61a32342c6cb07e60f9435a8d430d82132c36f86970db2043c34283a907620dc414c829b053e2e445c18a8301fa27e45bc82d705960eda34bc6970d691b0635a8b890db21a5e36086cb06e20a6c14f83630da60ac41888b97078e2e641d280d90d091a4634884390d2d370e0ec82188ec7158428e469586e20fb2346c6cf06d21a521b8c36b0ec60dac3468c9706e2036433f868d06d60f34055858104de1b521b8c3710d6a0dbc357437186e2370a5b0cdfd06860cac5b04dab827e040a1bdc37b18db17741524c5d8aea05245dac0a108fa31f2346cbb50d1a31741dd867e98bb1a341dd867d06da19e2346cbb50d1a02ac13783b90da91a36055826b04de095c62e869d0d1a31d43664c5d84de0db41dc86b697ff14a42bf84c508ee15325dac36b0ec51f4e34f839f0d9d1d8e14d829f19e90436086824a8d570f0c1e083188b5b053c20284510b5a056a1f6cc6d07d91aa63e9876287db1aa44eb83ed13fe05ec4d043ed87ca0fb422346a98d520f941f68acb02fa111c5b246a987ca0fb40bc817f088e2baa353c6b10b460c4435746a58ace158428b46a395360ce45da46778ace1532337c36b1b550d8e07583628c0b15e4050847d08762ffa055cb5101550d8e14d829f06fe0d8a2d1c29d053e1a641cf86b2876f0a6414d829f17422dec1988b9a821f0ed408740ab8d4a1aa423e866f014202ac35585750cee31f435140ab853a0a7c05583b70d4d02ae636866f0156019c35140ab8d521a940508e0b18ba18142d180ab0cef052406c86769c171aa41f283ed053e0ee43518447087a280c1c389fa98db008400c806897130a7414f83b78a4e0edc1cb4b8385320a7c5c44a8385320a7c5458b8306762a0a545c29b053e2ec41648b9906722a2a5d8cbb706722a725c4cbb117120cdc5df410f821e31b25bcc29905362e3c4f382d116f11a4e34983690d893826251831e8fa709bc658476399621d8c3e94e078ae20e4c2354e058722046a534c42f09e23302244c42f09ca3302100c2010911116622b84590ae1295e54d8a5703fe29a2701c47508e20fd2266c3e10999380624d8324898715b42b2851a897b12f426183f489ef2bac27b8aec9bff161c6f840d381a6040a415c275105537f659e832d168d37ee27283649a6f34dc10c4df980760a9a5ddcacf09ea2b4a596c0eb09ca0e041b247b9846e) (ReplayFast.packedGroup 6 0x195e3d08cea8b5b16b432b4aed94ba05bc4c545079b462b4a0b3c50b0a0e059a31bc4990a861a9a257c2d5058e27420b3c637092e1a9a079cde902ca35940b380f3095d161e2c381d49343276429b89dc8caf195c4d04ae5933606bc4ee40c18182094251dc203040e2bb20f5c7af03d50d8e1b18ae50fb11fbe3f7884504ea1d923d0c3f10f412886421843b10811fbe13482670eed0b0e51d82c28337327c0cd87ee942f285c5104ad98aca072a521ca0f02b528ee5f480d28f5f02f456c46db8f5e1b6c1a68a3a937f290c4df4b4b8b0a16042674b398b0a37c252aca5503f92c7e58f8d8288f3104c22c854108f12926246843f08761faa28ac57f0a291cde6b08a490e6d1e36269878d092d2cd67008dfa966710cc522427784ee09ac3f14b1f963e2d0c1638b4c963f0b341698b38941f00f45074b15887e10f442f4a499ac22ccc1a58bc4850f0a1c5244b0f89ce076a582c3e907c2111a505c0371415283e01a8039141d144e2b385610a25287608f8424904f09bc41347a187c611e23c4c43d087e1e2239bcb95069a2e3a36bc5770c5917ee50880331439054e0a985fb197d1b2623986d684ab095439b427384e61e8212ac26504a91b0e20286c28d1b15e4346452b806e1b220f0c52b03c129c601e8c948e9712943a54a3d8af230b2409c0c31479076e6b881da8d6f083c1088a7a865f29c4535832f167908de35b8813046e214a538c32b068a29c2078c2291ae203c2581cd7d0ed528ee19a8a3b170d2be61f4801b02d12b9642a82750ecd2b8e1678b3895c32d045a582cb13b12b66060814683c3078412647598ed608dc3ac482b81aa040a347c1df04950da61b487c68ceb19d441543658d1e0d92418c25710611ebe62087af189a1b6a4d8c74f0faa09bc3f747a58ca203ac1c08d5902091cce39987a193621e943d04a5594aa0b1c1004ad582960a32562c239047e12324d8c26904ce1d22231c56708c51e6606d80d500511cce3c7879904de1cca34acacb16ca05f44eb45ad82f205b44d84295994e30e2127c2950b59064e12781930d29034619a80d084db09cc3a6826d0ead0986130874c8e97091c06081ec84ab0954135874a8b1f27645b5817d159911061fe858f0881282e01d8a0a956f2be4561817116852a9e0ba817b154d1db60b68b148d0f1a1c50c422f845e1db2554c1ef099d288651081a7035a2ada550c3df07d6132a548c691005202d40814a8b9306266c0d889dc947306b451c435d80be0d740a347b995d605fc4d0476d891a08fc3dc427384ca09c4139876c8ae313ac63241438092050a067c34f019d0d7e1af857094ff103453f4a838ada159428b446388c61a8253fc45908f1133620984cd08f129a624f8c2e94af017c1614a4989d615c2522cc3902d528ee1a586da8f5f1b6c1a78c4083fb295c0fe87af15d91aa63548a3b059a28fa354c2d30d51290e5218ad5059a2b72521c2d3058e2b8a518c0bf185d27ee4fd834b069a2d1a4fdcb41069e2dba4f9c34914e913be06982c089d713bc27583f493d72b0c56782c9158926fe5758ad905922b824cfc1450fc203fa048cae5012227ac16489f2804f267c4fd8027137d27ee16482cb13811a7e34f8514894303e40a34223994e1284111845907e926f634f863686bb0d7415f40ed817200a2012cd0903ce03b401249b5846a12324bcc4250b6d25ce091853d0ead109601985a90b3634aa012c02504561094221496b96b604845184837806a022a414cc5b06e91b4630a83748c5706c436845a5894207a21eec0d708950346058812100661b142d280d0862f10042288295070e124431583dd0bee182c18b41fd94ae08540fe8b3490432864566812114a1138628b84e103d11fde14380e9028d1fce67e80c48fc3035406d80a28fa7103467947cf867a0dda3c5c58107660f323b1c35f071a0e3c2b8805f1a7d1d4e2c083b907991b7e0758bc68dbb028c0e5405d80ba01640a346db8db61b7454b834914fd1b761988333150d1b6e3c58aa08c8310343208d988db3371c26546d782aa15042a2846f18720fd236ac58506fa373a369c62107551b46619803519651b3e1f583e3088d1b360e081ba8d970fac26846c98356345a363c04101b91b165f7860719b11b0e0d2865a8d83335c68e46bf9a160ba235ec1c1036a07421a9c35305890c5e171800d062d12e625c83d9102d1ad635a87768d730ff401d82aa819f033c5fc46b7847e208235acd7f0ec914d629a87631ae912fe26384bf07e91abe27285168d5b196c5ef8cbe8d530b1c52146a7881e134a02fc05f1a791536293854c8cd715b42b28514885719ac30643bd8852111a069c42b0779006600c80d2897b006425e46a38032380a350c0191bb1044e00c81128d3f0064414469b803236420edc01903b51a6600c8c6e8d2f006460c469580321f82349c0191901190600c86408c6f006431b43f780320fda291c0190a4503c600c80f08d2300645e9468f80322f52014c01900510fd600c83f48d1b10e464d407d87b201f2344ca7702e22942152c03705491a1e5118171146d1a1614586a88d07329c24b46818af2371218dc3eb063519fe2078cd08cf319e44da4133806a04ca33ec4071a0919ee2058d9c8147006400b80a28a0b15cc282467982f22c0a33ac2531b11155e2c085568ce711545ee4671806e)) (q (ReplayFast.packedGroup 6 0x17c461145bf8b7e2732301cac102f62c9a2f8cb81089516fe5608179164d16662148d948b1301b42df8599183e305c04782630cb515e62bc8a0913da0b4c50045798af20b5416b8bc08af32e5416c8b8c87ef103c28784971bbd0d9640584d107ee126c1b24535836a093227cc5630ced125e2a38543092e14d2259c4110779122e01f8c3e88f726dc1554439996a31dc32d430d9b6236cc25942db977613ec27c8af485070a0c3a241378cb2183c2e7813685071d2439c873b061a0a0c3a3857908720b6a186c47d0e790b6e39f87490e721cec30686e10916190c324860305061d1c1b9873d0142310c3a0837f05b61d4c39942db8be2194c16d84fd055e135c6af42838e7a1cfc39d8589050611ec1c180d707621d0c18687a5022e1d0457c82b106220db45cb430d8e7e0e0c3708dff03be1cd43a0836d06191d2630686e10e761cf43ee8df508720abc1588a0b0e8d183630686e08a07140c2d1460d80ce1cea23dc7450e921d1c39d847b0ada183432486030dc21cf40858d390e820abc6af47498e7611ec3a283830dc21cf4050809d0e9215d426184370f4a122c5ce8740941719443a04317883e0c5a4fec453030d17fe01b8d210bfd27e65078a0a86530ca45a08b5b06562d8a4f8c33119dd272628786d8938f005400e806890570b5416389f08f5314dc25b8ce9016d11e621e889c84c3181c18a425b8f521e7a12ac25504b611e413040e581ca20aa197c32f1bd51f2635385430aa909c6603881319e9094e3e4827104ce094a196c32d13c5192e67088048947128c0bc864a936b05ec0bc89e893671e243ba843b0ee50876191821c935f297c5868339161526b66d289c68e9f1d3c3c8826b0fa9208e5a083ed14e91ebe287844a8f3b090468c46cb87be1b2a122c7af048a33e2138cd810ec909963ce826504e21d923cdc22d0476208a35fc9b50f8505ce2968d5b095e05cc0b689c5135e26b44d981f3139115860b68b0a88f31e6c12e8738818731646bb81ca80ff030c03f43958ace158423c425b84b6098203fc07f072a1afa2d2cb6b14ee048451b44b38b4a36c21fdc3fb0965140e21c850293472c5451044b389ea12ca2d2caef02da2c42173c2e707e909ce1fe82a284db09cc1364285850a16923e3c33516791d6e69b821e8b1f163c3ad8a0302f6268a231cb4d040d077e2c281de81db05640764025893a0092128c56d08c5064e0c98250862f0ccc18b422382b2088a36cc40f0db11d760e089968e6712ac3a4470b824a048c506427780da32d4607818484b709c412a825b0eb909b6399827704d903060f480c103cd09de13b87328dcf2f2c5a346b7835a2aca130c2550f8e09843c742078d6e080c103820514b51ade35b8ad304262942251c4a313f119d66c686e70e16095c37a46658cea123222fc45f0cc920d602a80428cf720d433d8adf07f62b72142c28503c9271e438843b10e521f64e28b2b05962cba3e0c4db0f8120c616489c68d431a8464248278a821514144449f94020cdc4fb435f893e0d7a04bc3bb1915024e049809700511f263e487d504ae1d3a3afc2d5059e2ca235ac6b51062209c12082630d691a16420887d04de1dca33acd7b16050da61b48cb10d0a19d21b4c68506d232c2129c2530ebd1cb63d78cf8871b11dc26741298252051a1afcc05071a0d7c4fe44b58e221cb413786ec8813102425a815a848f129464841eb828e091c0f548358cf610241ff8b948c97192c574883495af0df415f49fd893e160a41acad715bd20c641888448c972bc45738ada894727f44f1833313d9097e12f885504a620d2126c1cb03a5092e32583a6818b33f4062824d0496128c6b344878876121a5c7cb8f01892e460988c1b1a3d2e3e67e866495d30d241988ae897070bf41e6464b8c96121a5bfc2fd01ad27d60068de68fe71fcc65c4819930205fc50f46bb83b21aec2b3824c8f2f0f7c1f483eb1a3e15c23adc17902fe2bba3acc9f5174e2dfc1688b948587206443141978eb208fc119875a80370b0c00d801d170506463cb8191032d13ae275865c8533109c62a41978f2e065a0efc4e5174904e60ef813905312e2625789fb93ae27ec59f42f388a60bca5bcc991069e28024fdc2cb169127ce6c28d8b0dd126c63f789b0853727ec53589f314f5077e5a1829b139d04fe2298cde822b00c401e899a80c7045412681df04a200a409f814100c52d865a189cf02fa2b0a3fdcb610ff50bce20282f302b52c264ef821513152be624f831e93332be410581f513312be64e681f3135106460c883f495c7086c667821e895f12bc57189ce94770f04290857508fa09fc5f84047882e011a0e7c061039d106651d841893c30b644f04aab82ae117425f81668f7320240ea479d8f3a099c39d423d958a210c11e87d48d2b260c51b817d143116b65658aad167d14d66a483f48a5b16b46c9422b89d608aa0e7c0f5057a3504217822a83331a543dc817b16f1065e29683f4832b07040cc81cf0a6a065c57c8194833307040cc422789d6089a0b9c173059e0b545844a399472268c0b689b2947305e40b98aaa88bf0e74062445d88ba117c2aa44bb897628e45684b878282072a559c1a715652e0e08d805e8aff35bc2bf84c50ced1b462f084f50da112ee0d78dee896f12ec1e984b696f305e44ff4b4f851e07525a6cd1f03f5) (q (ReplayFast.packedGroup 6 0x2c6c6058d5491770b2414e882b92522f32368c2d30da20a722ecc3010bb202b23e5c5b90c4917660db819f05fa0bbc17c882b0bb2231c46288d1040636822ecc0350f960ae44ab85d912351f2e48b89370bb31f2c2ec42b986920ae2415c8bf11ea23c447f840700da20aa439c873114605fc480487382f605e445b482b86921cee092873a8e9f0df42c286ae8c1b0f041d5422986920d3c47440ad920a08a44be80ad11760be44a182ef12ba0c0446b8b1b17de176c694897b0bea17a4210895105fa25d43a789f105aa25942f8896c815b08a44be8da9128620ac482887312ba0bf4180897511ae2c6c5f785db015a27c419e860d12ca330c4b6487384520bbc4be482b920a2544114897d1b52250c1e283c306020bbc46b895d16361d3c2fa82c90bd225ec20683bd1ad224523e5cc0100e11d3e2058dd0845308a4482473f806e1d3a210c3c50786013416582b4845308a40bc8932845322ec11488d7006a06c420283c5084225ec65489430e7e0bb44ae82e1130a17f42ce85b9197a09d45f0473f9952250c11488d703620f0c4ba8d5912a21cfc4b6833d031e0b1c309473f81fa24cc2df82091aa5108639f894302e2108239fc22911ae06c420283c50f9625d4176895d0e7e37423e5c22911ae06c42ae83c1026a04ec2ac853d024a0ebc31286210b3a178431c808d1a5a15a663e8468884320d448a422984520bc44ae4229807e0f141e083c308a20b742fa85e91b6e0b944a8804b00aa0aec210891483d7159c0f58228892f112467080171bbe103c4028569092d15fe1bf8c09190a16143b180d684bf357456f418b895a062a12cc25f0fb21f2c12c8800831721cc43740a3802e028c0c5857e901f29f41668a848aa315444f7457f8d22051a2a8c55105a620aa2a8c551059e0b344f4455193c22dea292cd6f0afe13de2718d9489ab053427b447380ba29121aec3b90b020f3451187af05f628946dd8477077216042a885250aae31cc51184c118ea11cc00b80d9037613545f18013002a046c40781c114c20d741e64a25813a288c2398581144a1a0c2684a6198f210d422c4a25877236ec23b8a9290e720ec38e850110e5288e1dc82f90aa5285657e8a2314ba2bec0688b008dc31bfc3f287d51a061faa239c4730772105c2a94687942a1a1a2b0cab70dc2158250fca1f02da05ec5894a15942a05b40bd8a24943f2bcc0ba8aae942b287c0ba8a148f4b329c3d24459994e116222ecca708b91cce65387328a13329c2844739994e1ce224bcca7092d122e653848a87ef329c1fb4603994e180a122cca704891f2665387c886bf329c1af4129994e04a2396cca70e59006e653801a82cf329c0b34a5b994e29a21cacca7072928c66538a3094af329c599435d994e0d72527cca71521292e6538a568943329c25044ef994e13ba522cca714891d8e6538762937b329c4de405d994e0172364cca70d91017e653805e81a7329c0694a37994e381a235cca708d511b6653846c946b329c67c4a21994e3532509cca71a750a26653828886af329c1ab4415994e1052505cca7187d18ce65386329403329c5fd49f9994e352205fcca7017d1a4e653869280a7329c0294555994e155205acca70169051e6538146885b072421649cd842e2f62306c34b0c19205e3d380890ee50fd60208bd883c7130426483f4803303a400c40f1802a078c078478d994e1e322e5c3830995171e1a183450b7d09ee0d98816830f090c0fb84050a7a114c13d85c70b962fb42da81870006056a2e4c20f007217224dbcb9117b11d3e20182a68c1b0d242df42658392317a102c2650e9d07c610181f1040a293a27bc43f0c190b6e16d84f7159526565508d56904f14e461b47a9893632ba2a3c5430a8e0a523d2cd490a351e5e69682a707fa2b3a344c68914b91d562be8ad48e931d245098125153d1d26091811f149512e60d984b88e8f10043d447458296339a25cc539080212e2291c2430ce511fe4e38324837f11fc0df445987ea148c22c85508ad7100c618427186fe09c20f5c56b03d51d0e6538bfc8a9b16042a6405980b21d52347c2a113f10446088868e80c7005c0314167881e059a012c40f0049064600b8190893f363c24f41eb894a07aa3a0c3ef0f2d18be1dc8db489ff18bc27f470b80922f5a242c70b146a047c53a41a7943e069c55a445788ae12122b0c56115b91cfe39e82e08b7f29ec2df899502f2296a1c3c3870d591cf61ff8bef0c6a10f4618466f807e36da2dfc5bf1546296c0bd8a7a8b7f16fc6548a868b7f1cf422586cf138e2a6c33785bf14b519be1508a8f0ca20b1c6178a970cde34c239ec383089516fe2df8d59154516fe0b8806114c107ce0f985be818704c4141405b80b6030a373c73d0dce2dba39ec73d16b60cdc5a0473d97960ccc59e41838486060a1b2cb2d06c908d624687c5046a1f8a39dc03719051ce620988268a1310346df850908851cd60b6817b135d1cce00b86930d3513865e884e08a1314442848a7e8dc32a9c55b445d88ba2aac0e28dac83ff277c0ff89c28227044c19246cb835a07dc5564677806a068c665431f864a0c7c60289c702011926279844a8a7f14fc27e460d8af608fc6b14603981a130c5994145828a040a160c6cb058112de29d84b68b7f2b042df8af702da2c9a2f8c359022d16fe2df8603166e) (ReplayFast.packedGroup 6 0x1341148077196e05f4469422985f601da067c3c50786290203bc04d0bb202b403b80cf118e250447a82290b621462114cbef05e204ce62b8936819f033c03b81330bb202b41a48337126625c44af88ff0a3216c42f38bef0842315c4a5807f12ad033e09980cf00ee00c420e85d905e208a44b8828112ad08a60568407055614ec2f040cf826601342ec80ad118e2504114893c80ef04cc02685d9015a01dc4638941127a033c114ca4705e224da067c077115604cc49e80ad067e0d3449d80fd11bd01de09980ad00ee0d24114860d126501de25c81330bb201dc4b888ff007a0a0423d4077897217640568273007601dc45c803f019e25a414e82cc819f1764056803b00ee033c4bb8d331226187c4a7839d0bce1ac230fc37f1bc1033e01f80ad007601dc00b85d90da222ec4b4894f00ae03ec1ab89310052083405780ce84e712e4139861f11fa236407e88a28c3f1764056803d00ee23b445c80fd12d109ce2ec82731172240c699891302da24c2139c0ad080e322403b82730c4200f42f082a3058e2404451854d9ab223da25cc0ad026601344688349083a00f445f447b85e2255a03bc40700ed10760568407009a176446a88d100ef11ec644407180f201dc03844098bce1082200c031007622821fdc3c507860b1c1bb86110c2a179c2f08928859b36dc4a742819a26315a109c0fd119d04ce02685d905fe0bb446a88cb08a2315c5f78635009a22fc02685d911aa36f4056407d8c3608544bc404d859a013405682810802235c03e813305da238c1998213078e2552109c40111ae084a199c3c510c9084e16a82c7115e1f344a24133806e100415585e10c4232242f285b9026623fa03ec0ad05020b34026803708020aac2ef8c1f0bc218fc10984b8809b0b3414080ad0666102417582f7009a031c2a6404d815a0a04166833308120bdc17589571912188c32786210c7214dc20e88e3196e01344ac88f912aa06c403e83fa8a9b23e44ab88e319121f2c30d441d88120ccc1668281015a10744a98cc50c12187c64482f712ad10761758409866624dc16682810bb202b41e28409127a14dc64486210c72336c48b84610a9a221a204c64d06670b340568281078a0b842fc862119120ccc49e83c507820ec4440433385ee0f1417085f90c4232243058cc512be23fc1e282e10bfa16e42ce80350362186c6198cbd11d207bc08e870a859b0a0405683c5059a0ccc2048933127a0bac47f841d12ad10261998281015a102417b862b0c9b0bb449b462b878a11441708bef0c6a09ea20ec2e10bfa16e420081b11b0d102620083c5068606cc17689550a722612199c3c706650e761e283c31ad10cce19982cd015a0a04200893d045200dc5fb895f0c1a0e7401b8dd1054e255c2ed807f0bce10844a5439d85960b5c4a585f112dd0cce1668281015a0ccc25882f7078a23fc61985b117de0b844b24333850202b420082cd078a0bdc17588ff069e255a166c0ad050210041e2853706920ccc1a682cd009a24e417588fb069e254a166c33f069214dc20083c512760bac47e834f12a9013614080ad0a6e0e842008085078a0134166840911b20bac1ce4409878a0bac68683e3195e23dc1a78944859b176449a807f0609013629b83a108020b3447a8537036200d42ae83c5026a04ec1e18921041630cc61b85b10b660f541ec85e7183e102415982bb08d20024026842b0c550f862dc8492859b0bac1e282cd11b20e76471834f83622612166c3c5078632dc68683e107c630141ce82cd11f224041708985083a17d40cf81ab0bd223c415d864d009e23ba166c3c5036226144ac80fd02fa22ba140c5d9015a0f141e083c3069e2504166896910520bdc4b88333069a258c4768d0d05d632dc1f1895b12ee32bc03782df0502253a414c5d9059a25a41a789411052253c175895b12ea01bc2ec80ad078a0f0427a82df11da17e4024860b17c633141f18dcc905317644148977059a25a41a7894105ee25c44b682eb12b525b62ec83c507820f0c03784f505be23b4140c5f50bd20a0407e88b889eb01bc1e283c109e920a62ec834f12820f141e08cb711da0bdc4b882eb12b601bc27aca6512290b362ec834f128202b44be896d129e0b344bb82eb082225ec4ad42cd87860b3427a882917990fe61e283c3059e01341fc82b492fb1764056833f12e925b62ec834f12820bac4ad896d1b9622e24bdc06f0bb20d3c4a083c5078225ea4b6c06f0bb20d3c4a083c5078225b416c8977082225ee16f85f90c423434476891512eb0bdc4b8496d87860ddc3088bef16350d3e2ec80ad006e0d3c4b483430da225dc14e867d8cfa253a14ec0ad06860f0c1638613053919f61e28d5911720b54432434f815a101c2ec896d129e19f44b1835900fe256c46b834f069223b42c189711a020fac1c78a4a80ff0d6415f807f00bd19f62ec80ad080e0cdc46b8cc512b6182c17685e10cfa25c24b6c5d9015a0f041e389710cfa0d242ed85e10bce188421083ad1172048407e88ec92cb0bac4ab46d186861b42038c91700e224da4aec17d11e9254649f82d11155250e1de89068c1b03f445a453b8a76188430645dd99de22fa139c3c309ea0b4c1ba85dd04e524ce1a18dd4925334bc15a45d98bb236ea368c3c30da124561e08aba869f0d3c46b4905878222bc6e988b491af))))) (q (q (q (ReplayFast.packedGroup 6 0xd144aa42e997ca01da08cc04d078a0f041e18119194a22241bf80eb19ea30242768d570209046602681190936160c1bf80eb026a1e2c55081051aae0ec4603411982320ec41cf80d919ee0e5c19a856706fe302209ac4e50afd046617782ed026a01341748557188a046419a833701ae2654635433785de0ba42ab8c45026a046419a82ed180d0cd61e283c30ef6222c131883285d30f141e08461142e06ec3d542c181b2198a139c0d7058104d6176804d17a2346410b813b002609cc1cd813484e701345e88217093a02e42c184f1169615bc51b413b842e12744db4135809a0f141e083c305d22224405837d17e9048e28586a70c6e27e425e40d3801609cc0698123009a0bac17c8135195604ea14ec29d11d904ee0268d0f0276238c47683ab11b104ee17b813b120a05f4168c8ff09ea23e214ec97109ea256a09dc04d082e2f8c00a813b12ae23fc1d58970827701341a0833502760cdc24d8c2f06b60d6414e82d11bba0eac457435b92aa0eac4b4433792a60eac4b1429d929e0eac4a2413b809a228c47e88fb05a2126c617835911ed04d64ac897707562402091c0d305d601340698d0f0016048c17b813511da256c3a4803306b606b4481413585f2034a091c0d304e6002c02684171a1e0bdc09a83bd009a238c4ab890b0066048c14e81b30c3a18942f3859d073a32d44a28919084e11742214135809a0f141e082e1075617e446c88ff0c42048427a83af068214cc4e488fc81a709cc005804d066e24f4069893f081e0ef44838135126e2c6c2fe85f50b3a17a41ce8935084e110c47a845d006a0f5a09ac93d0aba04d409d8559024a0bbc4a0853d03660a7431286210b3a18e42b4808c87af348c48b43b5866a2a2219bc337001609cc176893711ea0eae1e282e117de18d42fe859d0aba04d409d8559080a06c441b8c7d18610d3e1da887484e709cc1a788df001603641eb83ab12790f5e1e283c1076221a21a7c27305ee04c41a7435b96362fcc65e434f80160d3c08f835a869f0bdc17582f9078a23a447688e306b60ccc1d488d9080a0d3a1d5c12106b50e2e1a083f886b70f143b7433785fa250218cc40f19e50b662ce8d1c859b05f447b429d8782049429e83ae84e70a7413940cf878a0f0c06782b51156012c693429d809a103c03d892111ea05b44a1429591ea05e4490427380f6094649f80d391ea05ec490407b9a1e0132008cbcd019e22da005c04d002222f40058d0f118d002e00583c5078601ec468833d01a6232416383fb0f9e0f3c297861081a7002c03d88d1067a0f0c06987cf0c2a178453888be81a7002c16982d511a6356444f407b8016004445e807b1192034c16a87cd113d034e00583c10786034c46983fd04a2184430a8bef0c0e178413988cd06560aa4002831484e7004445e804d09360e2c4658c5705fa2352128c0d311a6002c1e1837909f62312069c07b119202ce2138cc7009901ee0058011117a0f141e182c70166227c020807b0c22179c15a804b00d101ee00888bd0166227c462804100160b1c157804d002e0dac1e1837706f20cac27984fb119a234c381849b0176204c2078c850c660e2c666873300f60942059c8bf02f2231203bc49501661aaa005c8cf001601dc44f400b919e013400589c911a634a40bb85db1182179c2108061119101de00880fd1179002e299800b117e0f0401e8cef00ee178436988d08017002c46a80d3009a0f041e1848f0936127446688c3066202cc468831905da182414e88ca81a7013406987af11a5034e06988cd06620f1c46840d3801623542018011117a32bc46482c9179a179c2ed85bd01fa227a005c011117a0134209800b01a615242a0854511a2005c19888cd0e06126c657835b119211644fc829511a623041fe82c9073a35b417788ca81a701344e488d3117e05ec462400b809a104c00580d3002222f4026870302b327240ef8cba81a7002c00888bd009a1c0c1ac88c9078214cc2a488d101fa0eac44f84090c39002e0268413002222f41e283c1078623342ee85db0bce2fbc303829719da0c541ec83d7091e230c00582dd02b2085c6478d190576232c22d84d30a1a14a406988c8815b0b4c1fe82a88023013405688d1002209cc46989c90a1e14cc39c88d5056e0d7446342b787820d2c01d840318d109ce05688d104e6232415b88c70696084a15bc04d078a32ac44f82f905d60adc46a88cb0bd60a762fb8c5684e7004405688d1009a09cc19a834b119a231c24d83590cda31c2139c273113e0a7446382eb05f2232c45f833311aa315c0d7873c853b0b5c1994273802202b4468804d1956231c1a586b90bb6181c54488cd018f0d6467f4011815a23441e188cf06820044463803b018e234c114c3fd05a6184c15440c7919e004446380ad11a20d040638d5911920b1c19940c7919e004446380ad11a20d0406383c3113e0b54080886e802302b44688341009a32ac20b889f07f223245f1801106660b6461288d2815b02b417b88c6815b02b41a283c7119d084e164882b189d02b617b88c7007601de17688cb05fa0a0446a404d809a01dc11480ad05ee2342056c04d0452084c45e85d911aa01dc056834d148e0bac4654213842601dc02685d90452235405682f705d6234452388ca842701dc0268229015a22fc139889f05ee234419f821284e7) (ReplayFast.packedGroup 6 0x273448e407180160134039807900ea1fdc3198bd10e0602bc181807112720ba448e40af878a0f041e18399111102b6000800b001b0bec49a400586d6001400680ad00af002c022804d0936160c00b80bb0052164c399805704e102b6005804d0936160c03980750c65004617f800a801b003445082d5002200044708005078a0f04434886505a20f243b14011878a0f0c433400d80022384004c66f001500161e083c300122394195800d002223ac169811706ee00141308610802300046ac88e0801b0024472832b07861004450800d05aa23ac067864906e90036004840111ca0b4c08b4009819a02b41b5800905aa0044109800d007a002c1788301115e0a0445c400d802e002c02287430002002c1e283c107860bc467785db17de181c18a800d015e0b7c01480571289084e0058045000201344a388b112c2015c6f08743081e005c3cc83648013033401e800b022e002400ec3c30039045e1e1832b022d033605683c3120223ec19580cd114600c416a811786ee033e1e083c30c22185430385e1052e0f4c15440cd80021532056c2d3015a23ec1958332815b00f416983fd07860a9c2f0861506ee0de419584fb124d00763098a708023002c1958009867a0bfc4af40018022046400582ff000224ec49e81330bea17a41ce80cf120e237c1c581168003002c17882ff00fe004400085eb0bee0024163896918ae2552004c5e70bb600740048954803b17ac2fb83c5078235b41e882dc8013256c4ab8403067a0a8a000c00b05e200441e283c1078610841ce801d058e0ad4159800900020f3c15385db17de0b7c4578d3312150046109804d015a2724299807f00160f0417f8011051225c46a580fd122623b41ce834b0da617b2008c00b05fe004410982cb009a02b44e485330096033414c839d0bd617dc62b88af12ae03f415b88e28533229448780fd056e236a109c04d015a143c2078119026617d42f4839d088a241a056c011001602b41808119042502b608c82510016004414c804b0592256462b85f50bd20e74056429985320b2416588b6853304644a8428982320a2403f894085130044165807f1171084e1ad89408267002c18082f102662502008c0110232002c026830105e2250449b8c570bea17a41ce8bcd120e352c49f4011802217ac2f385f70bb634b403f890318ae34b447c804b85e2002a008c00b078a0f0c15a804b05ca0f141e182b30836013462a801082330bec00540cf873a241c067800b059e045e69988aa81a7085c09540cd9a960132056cd33122101fe180800a803b002c4598d331219002e00e82ed0232034c03f800b11ce02b416982c705aa23ac4708d59114102b605683c5078221a2056c07f0232002c4738289003a034c17788ed080602b41fd88e0815b013408c800b015a23ac207807f003a299c08b842706360b9a056c0d30232002c03f88e705120b4c199400b8512046400583c5015a0d3c08f8778815b02b400e800b08c2047c14480d3001617cc2f0862107820eb4295891a815b033405682ef003902b603f82890016034c01b83c112e225a44bb837d1bc602b2066c07f0512007406983c105de25c44b4837d075a18842f08313058e19f203fc289003a002c06983c10426033414c8121075a187431086070bc20ed42f982ef003a253c03f89628533046402688e100c20cdc46d88a102ee0a6447540cd8016034c00e8119009a0cd406688eb05de23b42f9839b0bb5033600580d3006e0f141e083c302420eb430e86250c42179c2d585e11aaa0f3c06682ba84270a2400e811901a6002c474829d066e252c109896f073e179c17785db0be625c219bc3cb009a015c69f8c1315ae13bc3418ddb0a4e132a14ec8b511fe05e4496428981a60a741a5828912ce0ce44af839712960cdc19a896e866f034c14e834b0512259c19c895f072e252c026849b0016103c28789c909a21ce40f78337073e17bc2dc8c3311fd0e7e026839d1a96243a14ec2890232034c02688e911ce0cc4472839711c20cd4475829d0c3a0e6e2f3839d1a96236a1cbc07f00390cd606983fd001600dc164882b054d0a76026811911d20a2447383c1139214cc1cb83ae8513046416880d2803b0464069801d05120a74168c345067a23a214ec00b003a0a7458d8bef0bb604640698cef05a2236214ec28906d6007408c80d300160f044ab88e3066a04841d686210bc233bc47c4289803a046400580d3009a0f04144895711c62554090834b075a18842f086b90be625641d5895a8513007408c800b01a600dc0268b1b0bf218841cd828905020a741cf83ab8a1e1ce44e4439f81a6002c46b83fd023225bc48a88ea8513002c00e8b1b17de176c08c80d3073e23a419888e5051223ac1fe8d291ba2228416480c711c10a26144804c873f0074069804d06960ce44af839f12de0a26144837f1b910e7e00e80d307fa34a46fc88b50592031c4a542898796103c4e4850f0a4e0a221cdc11901a6002c4b388e7069624520c7c339151100761d88ddb003a063a19ac11901a60cd4471418f878a0f041dd877c803b0f1c08c80d3001601341cd88e311ce2c6c1958bef11ca0bf42ed849b064a23b4651818f003a23ac61288e08737047c00543978232002c08f812511d10df608c800b11da04844b8435b859225da19bc11901a623b41a58970866b)) (q (ReplayFast.packedGroup 6 0x53c0cf816713ae01ac58c8017031e2d9465489c7077a111c3678b0509d6112c6798b3f15fe106c5a4805f0816013c5bf8b67033216c42ed8635186633bc32d81ef096214cc3538b688333114c0368bed0b5e003c60b81d7048207b4591418f886e06ec0b389d71b520bf45b18c1d167e059c4eb80551596067c0b389d700d201040048183841e354a0bfc5850c0505be01e8aca82d7271c363416780ca059c5b2806b077a14b2095c1ef03ee083c29e8b23001204ac5b14167886e01940cc415582aa27ea0b1c82307da1f1a0aaccad095d054e0ff899a826710a40aa81670c95049e2bd8577113903460f2824703d1030e10782110b7d02b601c81af041e334a042c1a505e501f610581f280af3794671404b85f6012c41a8ca90d0d012e41a8ca91b5232ac02582f700ae0bac1f38009042a00cc0d8861b0b6e166c03e8425197a0d345a9407d80120484186405785ee36a45688cab009602146548009159e2b34410834d0a6e0ab41f18057195602146548da900fa1e0c3b8854b0a2a10fc3c0407d90ea11fa02bccab00ae20d4654804b05ee0bac00480ad16b60d3403e40ad801200cc04280b109220cec05681b1042a169c50a81210b4a107c1278b52815b2b345678aa5158e054418b407d810a25ac56481b100f9015e0048cab009636a45af82f705d62db45ab80d1042a2b42026c0330242015a025c207043e0bdc5b7800905f60be40988b750aa625ca004c00900960bdc535404b8012012c17e8a788097002402582ff1419012e004801703662944025898b009a112c58286cf1ab229b41e38a73058e2ab40f78123040d013653b818f0096262c52881b3006e100c0048d2d155a177c34481ef040e162453181c1015a3182025ca51024e002402582ed14dd012e52881b3002e100c03784510096013455685ff04ea0dc2026c00905aa0134539404b94a216fc10388268013002453680c3009635644c5404b801229b4061804b141a058c528848502620a0c0b787d314ba375c0dd40c382fe00260258a0d001229ac0b18a5101860b241638a7714e6112c287829b040e3372061c04b141a058c00481331316054c1ee8689018629e40258a75090a04c40dd853d0eee070414781d2826729ac52882cb155a05f40b78a7714ba0ef42078206801329440b58a77026600220b5c411077a32a4576416394a206c40b58a788187012c24280c280970c040258a5102c61ebc53b80091a661a22025c2fb14d6294401e8a7514f216fc02583e10bc9058e0b183dd14ed058e53a82fb14d629cc19e8a7908060b4c15185df183e058c1788df714dd058e52881af14f1054e0c181630d1232a45358a51019a054c531418382c608a40c1842d02c6094412e86830d92339212ec54519c909460b1839500aa161c52b42299846318c33486410392161c2194153807a102c17782fd060207445378a75141a06f40378455034606140a982770b820e942f18d548307058c1098a6303060c045064213838207420c1ca5114ee0ffc17e8a7514a2068c0368da914d60a6c39d416382c636a45354163837228340db8a6300da294401a818314ee0ffc0cf82130bfe1e5c55684850bb6097417a8bed02c629ba109c18314ee063e164817f94da05fc344418396fe112a0bfcdd71aca1b7c02d416b834603345314133906a1a22093c17d14ed04660308550806300dc018803d1301045e08b82031611045e4cd8d4513110436214840d044503be5838b72819f05d455840cd836e36ea063c581079902ce0598c3513c60d144fb40b3931a2644195898e815f015469340ad8a8e37ca03fc049093a273410b83bf027901ee51883b680f30d8424d80ee80ef057c587407588a6060a039ccab07b501c64e2875f10f9017e148829316ed01762da83d91829015e362859719790136287867f089233841fb404b880e369a023cc210d8500ee20789f9088d007600b86968003000427f4011800218c2006c0010b15002e02e816a801305f44c54005833604344d84001800202cc0044001800223dc0008009009a00144a4850f0016125c4a5400b8002002c00482fb126a00f4002894900fe253c026850f081e00344a3849b0096377c26889450a6607bc0d78cc8801b000400289490012002c17d8935009a143c20789f10bb6181c0c7807711c2323c48f4009800200344a682cd001100360048065001a21cc497400d801a05f4004400d802200740068009078a240447d88ff05ae0cc4432401d80120074480817f11e50076002800900ca06642268678801b002408c895d127d002600680050002002c1e08009125622a4491801105e224b407e892511ba0c04063834b1262249c6888a88801321cc00e8001001205ec47b401d8002002c4a6866f116d0036026800d19560942006c00b009a011c4554005801a001401d8345003a0b5402f401d803a015c451401d80e2015c026801d116e103c45483bd02da229200ec005001a0d1416a801c80e30014006834500760f0c1144057801200044918057115a002c699890902da23da02fc3c318da0dda02bc001000a00341a282d5003a23da006c0010016003408c800b00ae19bc455405782320a52002c00b009a001402b804711bd015e00280ad0016005c0388057024e017c34c4057800a0dac038807b00ae002c022804d127204cc2fc860b00ee) (q (ReplayFast.packedGroup 6 0xef4225804d00d235cc3dc805101ed013620783bd089600940268446809f0bfc06b404d8f5e25fc21180f71b7500962078cf30f5e00940e18106804b013c0e180d91a1e005c3d7840f1b7635cc225819f0a4a0a3c06f86510aaa03cc38181330a520094026404f8386103c1de87af020e1b644bf8a05081e36ec6b986cf16a2074c0e580d701e602d406d80a2809b05cc129403382c6002200ac14d02961bca008c4a101aa046a007c01105fa27743d780150066260c027800e80231ebc0018015139e00cc4c180371b76067c4ec833d00222774177804f13a60a9416c85e480231ebc00a8033130611940088304802b0bdc17589d913a61ebc00a4033939e0c0417f82f113ba27644e98403133636ec0da89bb015a14f4291867300121e744e140158006343c17d82f90012260c4ee8341006604840378dbb033e32f4026859713aa2fbc1718c51070a0054700404f86322e22008c40f05d600446798b888023004417789dc8023273c39f85db0bce103c1de89ab089635cc223850f0aaa109c00189d106a60b144ea835107263822007c2ed13a6103c1de89ab02a2273c39f85db17de01bc17182e108a2177c60f85e50b3a179c20180370522229c2258d73088e15546dd841b084e147c0cf85af13a217fc045856b1aa20c24183804f058a04240a48575001e038426e8010809b02c402640df87d60fc41f189bd19c10036006828f01bd003600687ff01b21dfc1338850801b003406fc89501b21dfc5a8826f10a10036006828f10a2224c43880d90efe08fc3a285d50b4208dc394400d8e5221c403380d90efe052406b8383021e207c13f83b105fe220c44880a10cce04242cf800d01be038c082888f005a077a11bc0211105085638888511076211c11b88550ea602741bf821510a508de06c8c5d0ecd08d6050847d0aea31f2100c359040108c62a782550a5209b20f5c1eb086508b61bf8100845733045028a4a845308a441889ca84530b2c16b8b30843b062435d41cf846e087438e872b039e1c8c114810b0e4d08a61bf8c86843b087403289ad047e1f74442421d8e2208740508846843b1c4406c87670292019410e8846844b010436f421d90a620ec23e842a842b042c427416b99aa08720a3cc230c05044e06c816a817f051c05f811283cf2b8c0f3420b83de118a100c2bd057e0fac64941ff903205ec0bc898681bb02e406c80dc83e707cc06c828283e71bec0f987b103fe1edc5a8809d0f3e1e9c3da87a309b213520ffcb5104de1e7a0fec56f06bd07ce5a880d904b60dfc3a941ed847e10ec14f828d0ab6175a0ecc30f1659075e23c887e80f7127c03d41c3805a112a0d9c15f0cb9069e30082030271069611a82c3045a08ec41241a189c61e9201cc3ef0071049e2be812681e3008c07841998a6a07520bac1ab0871059e50f83e68253005c3cc40f38f922012077c1d9044900be079802f03a9033e077816702f6033a07dc00901f605ec0ba8a4c81f729640b68a5e81e703f401780f3040e087c404828f189629246d482fd0602033439b81290f2900be5a88383005e03f407d800901e6081c6d4819f089629245678b43157a2dca07dc47501f600bc11784710796005c11581d3038e10b40f58286805f00bc079c38301fa104c079818f88ee2d3a0b7c16f153a2a141988a9482df2e141a58bb082cf1db457a41458dbe372466a831d071e28c400a8a0b18cd048e00183450011029635487e680f7279419689ec80e701cc40a87df0462217a039c79b0d7d00ee3418cea80730f7c1f48161044d00c61b48189037500b62c2802d0706271c01884c71ae60ef41858039028a2d440e981d5039608640c48a3480731b3c4e3802d0062005c58284bf098a00ec60186930f32202401c80a503a500e612485310722035a018c02d0706300c4e380170d4a2a0c2198c2300621a4c10d8141048a20241264031843e00b600b86cf160a035c09183831806271c3528a830a2e1abc21984d7091200b40a08693028900b64e386cf03d2005c58280d7024632a421b84f3144201ec01683b9076200c43f887ff0f7e1ff451d8800806307f41008a5506f500be07e821e805700c4017899d0056286a016c02d070600e2016c68f02ce00b4654836b0d1e059c039802c8073284401c85fa82cf283c50d803314a5055e6468189170d053e09d80cd097504ee35b8a2703422862095c3c7000504a60d381a1035a28a203fc07f027503ce3ad84ce80d7130c1f2401f8ac6159c2b68c911425000e6dd800302522d8a001c16713ae01ac6548b65003e06d458c81b916ce2b2c0cf853d0d8618d431c8bed0c7e04ac0018039000e27f400481bd0482090c59180b91a322da46cd817116b22bfc25380f3185d04ae565801f036a2c640dc8b670d8618f42dc816713ae10140cf815b03de083c0fb80091646026c1fa412980d60c0c00f406b803e06d458c81b916ce114c565819f167e05bc035865f025616b2035c16713ae007c035866f1a660b9458f8051089635cc07bc8090a69017e1078008803f03dc02f81571596059c4eb801f138e300c02a81c1005232840208c7e81ef017c0ab8acb033e059c4eb806b1952271c60183bd0d9e2c14275844b1ae633cc59f86a11012074c0c481c303da2c8c0fb8cdd185e0cbc3fd8329140203dc0948e050aa9017e5658a33006a) (ReplayFast.packedGroup 6 0x1ea405d813901362fac556409f85fe02f417682a108ca027c4ef83430d66000a05ec2ff013e277c4c185f30bbe0bb460f89d308a209ea04fc2a109520bfc4cd805700990216150899b035e266c00489cf010a015c55e804c810b266c4e7800905fe060c4ec405788ca260c02b8085013e112c0dd87b8813f070400e81d2810b06c40ae89cf006e100c04282a7155a176c2f285df03de2fb42ce85cd183e027c4dd81c103a60a2c10886cb041e277c4e180090172342412080bd197a09e44e9853d05da276205ec12504ea27646a882ed13a5027e0d88c9d0cee19c404f81bf02921652042c43d13b5015e23289831516273c4cd8057137600dc2018dd7010a11a42338c270a660f544ef800f13b604e42208aad09e62aa2042c9cf0c7618f42f185b91a5a124c5c481390f5e277a02bc037080601b46148057027e021431a811d03de03245f68009193a27f433181bd048205a40b2407d81ae161434581fd1bf501c605e8071004a01f40fa825e826308ac213842f0a3504be06b844b177904b63ea87d70fbe04bc1dc809d091a031c1bf812c825f1f5437e80d90e9a05243ef87d7046a1f8a096c10b0fb5044e1578c2a81d307bc00240d381ae0e0c63f8bcf167200b45c0858509ce034c28b4031806209b205ec1550aa1025e05c84e080af06ac02b40739332054a02ec1a9030d00ee2028c3300ba30da005c18f00761e8417e800b06022e445a8826c807706e4005803b05fa04c45a882ef05f211d423b8d0706c6117c36d403b85fa002c00280f301720dac1e58b5108ea11dc2388d07058203f40668b8f07060dfc15f803b050a1eb411786e70272062a01dc24502c2088c0e484568017002c180809700e600ec0a7879103e61bdc3c9812d0f1d00ee01d838d0706001204bc00507961472039c005070600ec209838d099a11bc05e403b800a0f2c01d807308ea11c428e8237012e02f611d822e812f00ec0398475000a0f2c23882370a3a0be417e800b012e02f410086e7001a1c043f8812d0fb102f600582f900e6067c00283cb0a3a00ec23a8471046e025c33d830105fa04e44f58a2f01fa290c004829b143a16da04bc48d014210ec370407396a201cc06c826c80e700141e582fd00e500ee00283cb05fa00ec2848b5100e70364118403b800a0f2c23b851d00760d8c04b82588077002c00282fd05f20f2c28e803b08e211dc2068437000a0dac23283bd044e0e0c1bf848d034a01cc25585730f8214fa01dc437000a365c37386e1053617c407e8ae1025e0d2406f402b819a04ea005c1fb02c600143d783cb05fa0be407e82c104e62d440d3800b01b211dc102400b8826195c675878d0932191c0cd4005800a00ec00584f71931002e225800596a2074c01d800b03f6033401d83db000a2d4401580a10faa08f437f814d00ca0e9c2ea85a10cce1f92015c00505f200ac58f805b007308946db402b80760f6c0028b510016300c1178039189203a402c80550206010412140059b7600ec17c867b07b6002c0cf81cd036e06e401581fb091a292416d815b0b6e178c05e8477000902f61ed85790aa2016c608822f00062d0c6a789da80772d440ea8477099e009426185850075002e0a08113017a07a41f5800a8283044c05e81e9094a07945a881d503a606dc646814115b22e0a005cc3b140a002a05ec0b9017a040a089cbcf01d2044c081416182c2074a05fc06b03fd005e00b80be8127005c0494227802e089a122c01709d5090e00b8a4e8477005c2b84237802e1a7a0ffc017097d07e600b869a83e3005c3494029802e00a2087cad302fa2dca026c997004a01344ef810f135101366d1804c815302a43a741e39a1e012a0d1ca81101e0b1c1698a8c82d3198c3a0816881df03640d140a9804a077a050c0a110120284077884081432d440f187eb014200640e940a196a20364342887b01b21dcc5a888410e8a17542d0871f02961d4c1b5837f10d621dc0508501015212a4317881683c703643b98b5104ce2102023c0470c5100ce14d8cd50065076e00b869081df03bc3f5826701b21dca077c28b01b21dcc13582570d0a07cc5ff882c803b202422540199036006422581d5132e057c0b081c10d7603643d980170d461ad40dd8099012a0bfc63c81da8033005c40d8065180600740af8d33025203bc00c81cb805e1b340ea40ef81de210c38688411072068c30240ef9036072c6e181e2803b036440d80e901de07c400e86b483e3206c63f802f01d2036432e856d0ac60fcc07787b30896005c35a8cf1078e29820f1c257047e20ba0e5c23f0ee9068e0a4814d0ec905ce4c189bb0346266a0b1c1f10012083c0fc8ab882a3086c687821882670bdc06b4121824227b44c6834713c904862e38b78821f05b44dc407989ca01e2084cb3909ce009464c40f789461b9a03fc04900fd03ce02480dc81c310140ad40df805e273c2e1859916c1035617e8b40816307fc34a401d851e075423b8113008201a402a828f003a07540e98a0b0282271c30c84f90dba197410d81890b021cb200ec0411b6e044c4e3806900aa03644e6828f03aa00742a181d30c8e0ecc045401d898a112c26484c1051e005c0e9801d0dba06dc0c68c79086a078a045c9c71416300c08d406f8e060c8c10d404d9b3e141a012c7af004a01340838dab09150136012840f008a)))) (q (q (ReplayFast.packedGroup 6 0xbe429e8a06813f027c42e884907621c5c0508067000e218406c80d70ed2112c4d180a306fe215c00682b107522e8467f8a028147027c42e83b101ae268c42f80d90ed202840038861001a0ea41b9812e813f003438b80a100ce001c43080d90ed2052404f88490cce167c30b8c3d0712076442b409f800e21841d183850e2e0284033885f134615cc2558373013e215c6238c9b09b204da04fc44b000e0dfc4ff8bc11542355c047409b88fa34e42c88bda812f074c6a38708807300e4047c37f01d60d9c6038cf509d20ec418f408b89520f6a038c20300e102262088d0d0105021e10d81fb0025021610c81630025020e1038081843e004a011c4d906de0d52009c01316a204b2009c081029a004c5628233004615f401180d301021eec5da87bc8047034c3e140138102020c00980230142019c0424023810215f42d1843d0ba21f942e2862d00ca05dc01180d30fd208843dd40858102001c40686d70fe9004e040828b0dc2019c041800701b2004c2bb862d0109020e040814d000e123467380d90baa168404180210ff2021613787508107001c093848d0102053405084ad03d902065a8812d000e1c1406c86e280ff303401286a480fb09fc26f855e80e702cc09080791b9100461e38a02800f0ee46dd835d08ee155c03980c718ea2d4406c81bb012a026400381d303b6022c07f8253133e0042003cdbb06ba11dc2ab8073037602642c087d10c5e031c3d78c75033e03642998803037a016c0458091004e180436186350c7a2fb42dc8007034e0382039c461036a0c12038ca59041a2bd2037c065005501ae1a581ce80bb015c21f81d6809706342404023870603ac03e822c80270e0c2c280d300ae004c0118c6b020a04c4073805c8047008c06c89c70d8e16141c189c7009604c4011813301ae034c06c8057020636ac073848b028e00b41ed8b1f137e02940d1814504121c143ab80890ac21cd466e402380ae004c09983830b0a034c0f780e5009604c4011806d020636ac073848b028e00b403583db137e02940ff844f16fe30dc0b3406d8706004c01180e501ae036409481f105fe0ec402a811b005a2d4460684c303aa055c0e94023820e036c0fc401381ae0e0c0098023180625fc5028dbb05fe0bb404188090146074a02ec1330aa2041c094809700e21c144038801101a1f143fc836d1b71012e1c1813501d6012a02bcb51108a015c02e80d30466207202ecb51108a015c11f887e80af2d4442287210142015c681886c80af10dc5a8884501b21ddc39080a100ae21fc06981df103a21e443680e3010d015e21d80a080972cd43a740478de20c44377403f8246000a01bcb51006b067c0ea4033823e16a42cd89f5019500ae007803f1b6e00ac17882ff0602301c00782e500a2035c69989c700060a845a881990aca0f3407e8009006626b45678b5516d602b45b84003800600ae007802983860bfc1ee40038006003c0148a2d1a661582014c029000600dc5a2802b158637b401a804b04262c5c0e881bd0c4e114c03681bd030a2fb431a85c10b36023c13a865a8053000c0078037168a00ac5618ded0052011c5168057023e002202bc00f008233ec025c0030ac1011e0da8b1705e20bfc59d8b41015a14f400483870a4619cc3568b3d164209041c280bb1972129c02380f5064d00a6001800f005228b417f81b5162e00dc5a28ac3168201745908561008f00fc02a82f1012a2cec07680ad001100a6001800f006e2d140158ac31bda00d40238b41009614f401486c1167500a60408ac31bda158402a81c118c232840ce8431048203c42e4802900820022025c04716822b0c01a8037168a00ac6f68b1708a632d40ba82770b3614cc29b81bd0b6e2d1c619856103de37cc6304047808e010467d8560808f0024561803500562d0c1768b3b197a166c2db8d34806f00ac5618b43060203345168b17006a01b406f80e91a3616dc2cd808f060228b409280d4805700dc180802a806f2b0c0d78b448007003c02580fd001e00dc654804b05f60bdc001883503c60f6c17580d9138e033c343830d0a6e0cfc02386c703de00ec16d8d250e8d011e57d8ac702e22d5201bc00f1b5232a441a8166801f003c4e7803705f2277201bc99b08ca003c4e78ae5008e260c01a803700ae002403f82f705d6270c4ec89d303ee334a02bc00f139e015c00789cf015a0bac4e9405785ee276201bc037022e277c0238983006a1194572800f139e0bdc17589a11992274a01bc00f139e01244ef8cb7006e276c023898308ca2b9468d85b3183e003c4e784050a720bac05b89d2808f003c17d89ce806f07bc06e8072801f011c4ee82fd001e277c02389dd13b20d2402b81ef0602266c0158cdc801f011c4ee830100ae266c0f7800f13b6021401b89d900de2ab433c819f032a05ca037c2d3025500de02b8037008e2774209834b067a0cc4004800313aa056403740859306266c02389dd01b20bf44ec8125035a11dc1414057808e002c4ee4037806e276402382fd13b900de01b80470602277201bc04713ba033400789db07fa260c6aa85e50b3a00dc69189ba808f0a84023809f13b211944cd8a8b00ae0ae40264047813e27644cd8115035e14f4042804719ba26ec10886bd00990216042899b035e011404f89d905420d2419e83311b76277c00189d5001e) (ReplayFast.packedGroup 6 0xc44cf80db01f219e407b815f002d00c60f78cdd0035008e1b587af004500be556801a80570d5c0dd40298026080c02f401b800600aa004c21f0b0a0e0c06984c71b56039403f84c3003606840c840038052070c5a881d30052001c06c8003001600c2001c0650072000c5a881d503a600d40f7802f00ca00e40018b51006a002401f8cdc805f01040008aac801300e407e8009005e083c009402f805e2d440ea81d3005207bc36680650072000c5a8803517c216dc07e8009007a00a401986868073271c5a881d503a6004401a8039005205ec0b68239002600b40208043005e0e0401d816b00d200a45a881d30396010e5a881d303aa004411c8013005a01044e3807f1b563234021805502fd010e185801a8083010407e87e1015e36dc1ed804b017d00ee0de856103822e4c0408a3e80732d440e98da9005207540dd81c5031200441508065000608e400989c702a200b41c181090b0a28d2014c06f00520b9469980510406004c5a881d303aa06640258483005a07fc335402d83a6000400c402380261064006808280430094044400d801a0b041bf82be803f06d404980d1003e06ca006c013001a012463880f303f5003600680d9000e2d444d8400d802603f400681a701f20364214800100b214443318baf04ca07aa00ac8090001003600a800d08961b3c1858b7c802b004c006802503f5003607e8996800300345a8801103aa074c00080d9000e112c3b08665043a351c0c480c5002a00841378899112e209444d8233145500863c28781032e28ac3c3401580ba09bc3c4400d86fe00e42c9400196a20054008823f03a60754006857b04fa10fc06c8007004209a400980230cea08746a386e50de2136c290802d000211f4375402d895612d2011c23f0af605340f6853904950086008823f01b2001c37a850306e61e0a00ac02d001a004421f8007029609bc133823f0eaa17442ea85d30b76168432281810d3a1c9411f857b0a06121c0f6802306e600ea006c0110af610fc06c8007002a08fc14685d10baa194c2d08043004200344464043847e001c0068730805b00442bd843f01b2001c016801500ce08fc14687310ba2194c006c505001900b6032844b00ce31ac00881d503a610fc06c8007047e00b43a289f30cea06246a3811103c20c94376804716b900b663580070ba2194c340872f0a0a1c9a00dc01b010500ae4da8b608047019c053401b9b820212008c035000e027c008806501b2006c033871b0e221ba437c83a900561c642558c6b0e261a3432c860f0b9e008c13180970e2900ae04f80070022006c033871b0aea0364374871100ca035c069870707621c3c38a847d00fa31ac389401b8022019404f883b0036034c40880d7000e015c2ba80d90eca0ec441c883f08fa01f4635883c8037001c02b883b108612ac4d1809f0aea1c3441c809b147a0abc321808f0ca620f442c84d909f9004600880d703aa0eec1d8809f005610f400880730b0a001c1c180d3009e010c4e3802d00c201c4596803503a6006c0354071938e01b4363406b854226fc0d18b1f181a36ac0b6820908e601a64d78cdc80c30c7c1908abf08d5010e008838307760ec401580730542161400381d300c2010c2a8801b165a329408040618d9e009410a831f093d006e00d805a80870a84021401b8312006a021c6d50b0a0f1c2a88513082900ae052809f0022001c02b85750e1a03bc41d80d701a60ec44088839107e11f4615807d055e194441e4011802200ac06c876a80570044421809f0e32001c431857502922ed44254011802201a41bf806100860a8406c89c71346112c04f83c700e234cc01580fb00d60c32038c0710e6e33540b740718ece073c2d240698022010c03086df138e268c2258007006a21645758a99157a2f042678cd503de2ecc19c8cdc80c30044225804101fa01a46db8055011e028a008c0610022022c4d1844b06fe02844cb81d3038e072405a83c70796296c05540618896268c4d28011013e112c4d180d9011601ec01e840b13fe0a840ea8007006a0dcc2a88cdd055601840f780e90bb6269c1b48bed03a609040c481bd1ad62702008c9a30896264c03c807106fe02841a580108143027c41d884f0216211a03cc9a3089601e44ff408b813e01cc03d844b008601c44d189ff06e627a417c8a0705ee280c0038d0f141214dc42a407b8e1a03bc4218605107101e6080885880e701cc03882f7192d01ce03c804300e2027c03d89e9087a1c340778c9710760ec441c811300e501ee021807900e20094090821480f301c403c86cf192e01ec1d88c0480f701e40218071192e0bdc012807b042901e6069809f008601c464b82f713d210f4408800700ae15d438680ef05ee03643b283b1107620e441f808b08fa30ac4f6807d055e01e441e404380e2010c2c2813301a6014c60686550ac1014e06b82ff0059010e038844b0142010c6e5883500a609c4051c8590cc1028603889a308962e2c2b080af0dbe2162038c0a1005e03f41c180030896268c0388b930ac22b745428d33041228fc0e981c1037a02063138b1c80e3112c65580710101028605080a3000e015c41d83a9014b03643b240a381460e0c4d140a1813e10f405080a3878e279c50184b31472003a050c3a1013e001c06b837f08960284431885b02162132050c43d13d2)) (q (ReplayFast.packedGroup 4 0x94687800d03de006c0268aad0002200c0f78be10b622fb40028003037a01dc2c68229012201d4013400d800a004c0068016802b067c0028003003a07bc04381bb02a200943ae801b03a60054556401d800a004c0438017004a003600781790019003e001817b02fa003a00bc0030406003a006c1f716490016002849d001a005a002c00d000a03cc00680c30025005e002813d013a31ea006c00d05f60012006cdbb16a2074c002800d0042000c4cb81430d9900360028003043e127420b80070b96041a002c0050896005c002880903aa200c006800b0d9a070400980250006008c041807f008a1b3c060820b140a064a00bc00d0026000c108804c801b00144018003002e36ec502801d004a0034225401d80062f3c00bc005004a087c4018003133e036c07c84a1003a112c367801703aa0e040f3874b0312016c23681c900c5005e00e844b03aa144418581c9038201dc086802a801b01fc3678c8d03cd001601b8dbb1006073400b802901720034002802f1a3206240dd801f179100be0098011000608e40078211021d005e00b821703de00bc0048000802f005c1ed800103de00ba00bc017078e200c00180310eba1fcc07b4031878e07bc001801b0cf2163c5f087ed0b1a16d400087590c7e13cc25b401783ba087c1e388030006) (q (ReplayFast.packedGroup 3 0x1406c809d0fdd000e0008585070602a409881330006014c005400196a2036400380010fde0016002800f0011001606c8b510002112c0088015000a26cc137800700ad00260038b5101b200440418025001200040068057000a09bc4d940098012004a00ac02d0025003e0368012801b200c00c80128007000c4df400b8006356a002cacf0007001400580150005002e00681ef0015000e00b800d05f200dc001800f003600f45f085b70b3636ec0dc81b7078e02c42c78d23024a2ab44e080670119005e00682f9006e000c4cb801b02322ab200ac025010d00366dd819f000a000c00a81b5012a026404280870952) (ReplayFast.packedGroup 0 0xb5103aa000440480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18909 : (runProg 6 (evenMask 217) (s18909,get4 s18909 0) p18909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5571 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1298,Z6877,Z1298,Z1298⟩,(R u49 Z2546 49),Z3683⟩,⟨⟨(R u65 Z239 65),(R (R Z5818 u103 103) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7132,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2847 127),Z4172⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z6223 u82 82),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7339 u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3094,(R (R Z4819 u72 72) u106 106)⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R Z6714 u82 82),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u76 Z2278 76),Z7754,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 (R u112 Z3293 112) 127),(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5636 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1366,(R Z6915 u82 82),Z1366,Z1366⟩,(R u49 Z2610 49),Z3746⟩,⟨⟨(R u15 Z309 15),Z5959,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1712,Z7169,Z1712,Z1712⟩,(R u113 Z2953 113),Z4512⟩,⟨⟨Z689,(R Z6455 u92 92),Z689,Z689⟩,⟨(R Z2131 u106 106),(R Z7568 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3127 63),(R (R Z4867 u72 72) u100 100)⟩,⟨⟨(R u30 Z1081 30),(R Z6759 u82 82),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2348,Z7791,Z2348,Z2348⟩,Z3397,Z5372⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5714 u100 100) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1447,Z7004,Z1447,Z1447⟩,Z2668,Z3826⟩,⟨⟨(R u65 Z449 65),Z6039,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7226 u82 82),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2998,(R Z4644 u103 103)⟩,⟨⟨(R u79 Z748 79),Z6563,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2149,(R Z7648 u92 92),Z2149,Z2149⟩,Z3208,Z5082⟩,⟨⟨(R u88 Z1156 88),Z6790,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7847,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3524,Z5515⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5751 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1508 30),Z7067,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u113 Z2745 113),Z3873⟩,⟨⟨(R u15 Z525 15),Z6135,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1894 u38 38),(R Z7260 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3045 127),(R Z4752 u72 72)⟩,⟨⟨Z961,Z6663,Z961,Z961⟩,⟨(R Z2236 u111 111),(R Z7677 u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3248 127),Z5136⟩,⟨⟨Z1268,Z6839,Z1268,Z1268⟩,(R u113 Z2526 113),Z3637,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5578 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1302,Z6882,Z1302,Z1302⟩,(R u49 Z2550 49),Z3701⟩,⟨⟨Z261,(R Z5823 u103 103),Z261,Z261⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2883 u24 24) u40 40),(R Z4274 u100 100)⟩,⟨⟨(R u15 Z622 15),Z6259,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1990,Z7353,Z1990,Z1990⟩,Z3105,(R Z4838 u72 72)⟩,⟨⟨Z1051,(R Z6731 u82 82),Z1051,Z1051⟩,⟨Z2318,Z7759,Z2318,Z2318⟩,(R u127 (R u112 Z3300 112) 127),(R Z5190 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5656 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1390 u92 92),Z6943,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2624 113),Z3763⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5983 u92 92),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1736,(R Z7183 u82 82),Z1736,Z1736⟩,Z2965,(R Z4544 u120 120)⟩,⟨⟨Z704,(R Z6474 u92 92),Z704,Z704⟩,⟨Z2137,Z7588,Z2137,Z2137⟩,(R u127 Z3154 127),(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨(R u30 Z1085 30),(R Z6763 u82 82),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2367,Z7809,Z2367,Z2367⟩,Z3418,(R Z5380 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5729 u103 103) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1493,Z7031,Z1493,Z1493⟩,(R (R Z2697 u84 84) u100 100),Z3831⟩,⟨⟨Z478,Z6067,Z478,Z478⟩,⟨Z1821,(R (R Z7232 u82 82) u92 92),Z1821,Z1821⟩,Z3009,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u15 Z760 15),Z6583,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2153,(R Z7655 u92 92),Z2153,Z2153⟩,Z3220,Z5087⟩,⟨⟨(R u88 Z1162 88),Z6813,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u112 (R u104 Z2494 104) 112),Z3601,(R Z5522 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5763 u100 100) u103 103),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u30 Z1513 30),Z7102,(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R Z2777 u38 38),Z3882⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6155,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1923 u103 103),(R Z7282 u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u127 Z3056 127),(R Z4757 u72 72)⟩,⟨⟨(R Z966 u84 84),Z6683,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2241 u111 111),(R Z7681 u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3254 127),(R Z5145 u120 120)⟩,⟨⟨Z1285,Z6845,Z1285,Z1285⟩,(R u113 Z2530 113),Z3644,(R Z5545 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5598 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1306 30),Z6896,(R u30 Z1306 30),(R u30 Z1306 30)⟩,(R u113 Z2570 113),Z3725⟩,⟨⟨(R Z273 u38 38),(R (R Z5844 u106 106) u120 120),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7158,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2920 49),(R Z4432 u100 100)⟩,⟨⟨(R u79 Z656 79),Z6283,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2084,Z7392,Z2084,Z2084⟩,Z3114,(R (R Z4852 u72 72) u106 106)⟩,⟨⟨Z1058,Z6743,Z1058,Z1058⟩,⟨Z2331,Z7765,Z2331,Z2331⟩,Z3322,(R Z5330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5671 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1398,(R Z6976 u92 92),Z1398,Z1398⟩,(R u113 Z2635 113),Z3774⟩,⟨⟨(R u1 Z415 1),Z6007,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1770,(R Z7187 u82 82),Z1770,Z1770⟩,Z2984,(R Z4568 u100 100)⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z6487 u92 92),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z2141,Z7602,Z2141,Z2141⟩,Z3175,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨Z1095,Z6774,Z1095,Z1095⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7833,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3488,(R Z5405 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5735 u106 106) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1497 u94 94),(R (R Z7041 u82 82) u92 92),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u49 Z2706 49),Z3854⟩,⟨⟨Z484,Z6087,Z484,Z484⟩,⟨Z1828,(R (R Z7236 u82 82) u92 92),Z1828,Z1828⟩,(R Z3015 u106 106),(R Z4684 u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6599,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2189,(R Z7662 u92 92),Z2189,Z2189⟩,(R Z3227 u94 94),(R Z5107 u103 103)⟩,⟨⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z6820 u92 92),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,(R u49 Z2510 49),Z3616,Z5530⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5771 u100 100) u106 106) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1517 30),(R Z7112 u92 92),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u102 Z2789 102),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u79 Z555 79),(R Z6175 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7289 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z3063 127),(R Z4763 u72 72)⟩,⟨⟨(R u20 Z974 20),Z6695,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2250,(R Z7685 u92 92),Z2250,Z2250⟩,(R u127 (R Z3263 u111 111) 127),(R (R Z5150 u100 100) u106 106)⟩,⟨⟨(R u30 Z1289 30),Z6853,(R u30 Z1289 30),(R u30 Z1289 30)⟩,(R u113 Z2534 113),Z3654,(R (R Z5559 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5607,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R Z6905 u82 82) u92 92),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,(R Z2593 u82 82),Z3735⟩,⟨⟨(R u102 Z292 102),Z5862,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2943 113),(R Z4476 u100 100)⟩,⟨⟨(R u79 Z660 79),Z6319,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2109,(R Z7429 u92 92),Z2109,Z2109⟩,(R Z3121 u92 92),(R Z4857 u72 72)⟩,⟨⟨Z1072,(R Z6751 u82 82),Z1072,Z1072⟩,⟨(R Z2343 u111 111),Z7783,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3375,Z5339⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5709 u100 100) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1405 20),(R Z6980 u92 92),(R u20 Z1405 20),(R u20 Z1405 20)⟩,Z2664,Z3814⟩,⟨⟨(R u65 Z440 65),Z6023,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1789,(R (R Z7215 u82 82) u92 92),Z1789,Z1789⟩,Z2990,(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R u15 Z735 15),Z6547,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2145,(R Z7643 u92 92),Z2145,Z2145⟩,(R u30 Z3195 30),Z5077⟩,⟨⟨(R u88 Z1118 88),Z6778,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7839,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3496,Z5510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1504 30),(R Z7050 u82 82),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u113 Z2731 113),Z3863⟩,⟨⟨(R u76 Z497 76),(R Z6103 u82 82),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1838,(R Z7252 u82 82),Z1838,Z1838⟩,(R u63 Z3024 63),Z4704⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6619,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2217,(R Z7673 u92 92),Z2217,Z2217⟩,(R u63 Z3235 63),Z5116⟩,⟨⟨Z1262,(R Z6825 u92 92),Z1262,Z1262⟩,(R u49 Z2518 49),Z3620,(R Z5535 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5778 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1524 30),(R Z7116 u92 92),(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R Z2801 u120 120),(R Z4152 u100 100)⟩,⟨⟨(R u76 Z595 76),(R Z6203 u82 82),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z7333 u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3087,(R Z4788 u72 72)⟩,⟨⟨(R u20 Z984 20),Z6705,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z2267 u12 12) u48 48),Z7737,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,(R u63 Z3269 63),(R (R Z5165 u103 103) u106 106)⟩,⟨⟨(R u30 Z1294 30),Z6870,(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u49 Z2542 49),Z3666,(R Z5565 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u30 Z1299 30),Z6878,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u49 Z2547 49),Z3686⟩,⟨⟨Z244,(R (R (R Z5820 u103 103) u106 106) u120 120),Z244,Z244⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7133,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2850 127),(R Z4180 u120 120)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z6227 u82 82),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u102 Z1968 102),(R Z7340 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3096,(R Z4824 u72 72)⟩,⟨⟨Z1045,(R Z6719 u92 92),Z1045,Z1045⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7755,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,(R u127 Z3294 127),(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5650 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1382,(R Z6920 u92 92),Z1382,Z1382⟩,(R u113 Z2621 113),Z3747⟩,⟨⟨(R u79 Z340 79),(R Z5963 u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1733 u38 38),Z7171,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u113 Z2955 113),(R Z4516 u100 100)⟩,⟨⟨(R u30 Z690 30),(R Z6459 u92 92),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z2133 u106 106),(R Z7573 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3151 127),(R (R (R Z4876 u72 72) u103 103) u106 106)⟩,⟨⟨Z1082,(R Z6760 u82 82),Z1082,Z1082⟩,⟨Z2354,Z7793,Z2354,Z2354⟩,Z3399,(R (R Z5375 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5715 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1452 30),Z7006,(R u30 Z1452 30),(R u30 Z1452 30)⟩,(R (R Z2694 u100 100) u120 120),Z3828⟩,⟨⟨(R u65 Z450 65),Z6051,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1815 u100 100),(R (R Z7228 u82 82) u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3002,(R Z4648 u103 103)⟩,⟨⟨(R u79 Z749 79),Z6567,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2150,(R Z7649 u92 92),Z2150,Z2150⟩,Z3209,Z5083⟩,⟨⟨(R u88 Z1158 88),(R Z6806 u92 92),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7848,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536,(R Z5518 u120 120)⟩⟩,⟨⟨⟨Z139,Z5752,Z139,Z139⟩,⟨(R u30 Z1510 30),(R Z7070 u92 92),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2750,Z3875⟩,⟨⟨(R u15 Z531 15),Z6139,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1896 u38 38),(R Z7262 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3049 127),(R Z4754 u72 72)⟩,⟨⟨Z962,Z6667,Z962,Z962⟩,⟨(R Z2237 u111 111),(R Z7678 u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3249 127),Z5137⟩,⟨⟨Z1273,Z6842,Z1273,Z1273⟩,(R u113 Z2527 113),Z3639,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5584 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1303,(R Z6884 u82 82),Z1303,Z1303⟩,(R u49 Z2551 49),Z3703⟩,⟨⟨(R Z270 u38 38),(R Z5827 u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1606,Z7141,Z1606,Z1606⟩,(R (R Z2884 u24 24) u40 40),(R Z4276 u100 100)⟩,⟨⟨(R u79 Z646 79),Z6263,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2001 u40 40),Z7359,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3108,(R Z4848 u72 72)⟩,⟨⟨Z1052,(R Z6736 u92 92),Z1052,Z1052⟩,⟨Z2326,Z7760,Z2326,Z2326⟩,Z3317,Z5192⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5662,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1392 u92 92),Z6944,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2632 113),Z3765⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5991,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1737 u38 38),(R Z7184 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2977,Z4552⟩,⟨⟨Z715,(R Z6475 u92 92),Z715,Z715⟩,⟨Z2138,Z7592,Z2138,Z2138⟩,(R u127 Z3163 127),(R (R Z4887 u72 72) u106 106)⟩,⟨⟨Z1086,(R Z6767 u92 92),Z1086,Z1086⟩,⟨(R (R Z2369 u38 38) u48 48),Z7811,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3420,(R Z5392 u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5730 u103 103),Z88,Z88⟩,⟨(R Z1494 u94 94),Z7032,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3832⟩,⟨⟨(R Z480 u12 12),Z6071,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1822,(R (R Z7233 u82 82) u92 92),Z1822,Z1822⟩,(R Z3012 u106 106),(R Z4668 u106 106)⟩,⟨⟨(R u15 Z761 15),Z6587,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2154,(R Z7656 u92 92),Z2154,Z2154⟩,Z3224,Z5103⟩,⟨⟨Z1181,Z6815,Z1181,Z1181⟩,(R u112 (R u104 Z2497 104) 112),Z3602,(R Z5525 u106 106)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5765 u100 100) u103 103) u120 120),Z194,Z194⟩,⟨(R u30 Z1514 30),(R Z7108 u92 92),(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R Z2778 u38 38),Z3883⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6159,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7284 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u127 Z3057 127),(R (R Z4760 u72 72) u103 103)⟩,⟨⟨(R Z967 u84 84),Z6685,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2242,(R Z7682 u92 92),Z2242,Z2242⟩,(R u127 Z3256 127),Z5146⟩,⟨⟨Z1286,Z6846,Z1286,Z1286⟩,(R u113 Z2531 113),Z3645,(R (R Z5548 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5601 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1307 30),Z6899,(R u30 Z1307 30),(R u30 Z1307 30)⟩,(R u113 Z2572 113),Z3726⟩,⟨⟨Z281,(R (R Z5850 u106 106) u120 120),Z281,Z281⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7159,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2921 49),(R Z4444 u106 106)⟩,⟨⟨(R u79 Z657 79),Z6287,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2104,Z7395,Z2104,Z2104⟩,Z3118,(R Z4853 u72 72)⟩,⟨⟨Z1063,Z6745,Z1063,Z1063⟩,⟨Z2338,Z7766,Z2338,Z2338⟩,Z3324,(R Z5332 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5681 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1399 20),(R Z6977 u92 92),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2636 113),Z3794⟩,⟨⟨(R u1 Z426 1),Z6011,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1786,(R (R Z7190 u82 82) u92 92),Z1786,Z1786⟩,Z2986,(R Z4572 u100 100)⟩,⟨⟨(R u15 Z728 15),(R Z6491 u92 92),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2142,Z7604,Z2142,Z2142⟩,Z3177,Z5074⟩,⟨⟨(R u30 Z1096 30),Z6775,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u112 Z2377 112),Z7834,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3491,Z5406⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5736 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1501 30),(R Z7043 u82 82),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u49 Z2707 49),Z3860⟩,⟨⟨(R u76 Z486 76),Z6091,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1832,(R (R Z7237 u82 82) u92 92),Z1832,Z1832⟩,(R Z3016 u106 106),Z4688⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6607,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2191,(R Z7663 u92 92),Z2191,Z2191⟩,(R Z3228 u94 94),(R Z5108 u106 106)⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z6821 u92 92),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,(R u49 Z2511 49),Z3617,Z5531⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5772 u100 100) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1518 30),(R Z7113 u92 92),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u102 Z2796 102),(R Z4028 u72 72)⟩,⟨⟨(R u79 Z556 79),(R (R Z6187 u82 82) u92 92),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1955 102),(R Z7290 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3071,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u20 Z978 20),Z6697,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2256,(R Z7686 u92 92),Z2256,Z2256⟩,(R u63 Z3265 63),(R (R Z5154 u100 100) u120 120)⟩,⟨⟨Z1290,Z6854,Z1290,Z1290⟩,(R u113 Z2537 113),Z3661,(R Z5561 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5615 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z6907 u82 82),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,Z2594,Z3739⟩,⟨⟨(R u102 Z293 102),Z5868,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7166,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2946 113),(R Z4484 u103 103)⟩,⟨⟨Z669,Z6335,Z669,Z669⟩,⟨Z2121,Z7444,Z2121,Z2121⟩,(R Z3122 u92 92),(R Z4858 u72 72)⟩,⟨⟨Z1074,(R (R Z6752 u82 82) u92 92),Z1074,Z1074⟩,⟨(R Z2344 u111 111),Z7784,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3378,Z5352⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5710 u100 100) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,Z6992,Z1407,Z1407⟩,(R u20 Z2665 20),Z3816⟩,⟨⟨(R u65 Z441 65),Z6027,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1791,(R Z7217 u82 82),Z1791,Z1791⟩,Z2991,(R Z4628 u103 103)⟩,⟨⟨(R u15 Z739 15),Z6551,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2146,(R Z7644 u92 92),Z2146,Z2146⟩,(R u30 Z3196 30),(R Z5078 u100 100)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R Z6781 u92 92),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7841,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3510,(R Z5511 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1505 30),(R Z7052 u82 82),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R u113 Z2732 113),Z3864⟩,⟨⟨(R u76 Z499 76),Z6107,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1843 u40 40),(R Z7253 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u63 Z3025 63),Z4708⟩,⟨⟨Z889,Z6623,Z889,Z889⟩,⟨Z2218,(R Z7674 u92 92),Z2218,Z2218⟩,(R u63 Z3241 63),Z5125⟩,⟨⟨Z1264,(R Z6826 u92 92),Z1264,Z1264⟩,(R u49 Z2521 49),Z3632,Z5536⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5786 u100 100) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1525 30),(R Z7117 u92 92),(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2806,(R Z4160 u103 103)⟩,⟨⟨(R u76 Z600 76),(R Z6211 u82 82),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7335 u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3091,(R (R Z4796 u72 72) u120 120)⟩,⟨⟨(R u20 Z985 20),Z6707,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z2268 u12 12) u48 48),Z7738,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,(R u63 Z3271 63),(R Z5166 u103 103)⟩,⟨⟨(R u30 Z1295 30),Z6871,(R u30 Z1295 30),(R u30 Z1295 30)⟩,(R u49 Z2543 49),Z3668,(R Z5566 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z1300 30),Z6880,(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u49 Z2548 49),Z3688⟩,⟨⟨Z247,(R (R Z5821 u103 103) u106 106),Z247,Z247⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7134,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2855 u103 103) u120 120),Z4184⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z6231 u82 82),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u102 Z1975 102),(R Z7341 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3097,(R Z4825 u72 72)⟩,⟨⟨Z1046,Z6721,Z1046,Z1046⟩,⟨Z2295,Z7756,Z2295,Z2295⟩,(R u127 (R u112 Z3296 112) 127),Z5181⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1388 u92 92),Z6929,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2622 113),Z3749⟩,⟨⟨(R u79 Z343 79),Z5967,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1734 u38 38),(R (R Z7176 u82 82) u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2956 113),(R Z4524 u103 103)⟩,⟨⟨(R u30 Z691 30),(R Z6463 u92 92),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z2134 u106 106),(R Z7575 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3152 127),(R (R Z4882 u72 72) u103 103)⟩,⟨⟨Z1083,(R Z6761 u82 82),Z1083,Z1083⟩,⟨Z2355,Z7794,Z2355,Z2355⟩,Z3412,(R Z5376 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5716 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1490,Z7023,Z1490,Z1490⟩,(R (R Z2695 u84 84) u120 120),Z3829⟩,⟨⟨(R u65 Z452 65),(R Z6055 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1817 u103 103),(R (R Z7229 u82 82) u92 92),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3004,(R Z4652 u106 106)⟩,⟨⟨(R u79 Z751 79),Z6571,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2151,(R Z7650 u92 92),Z2151,Z2151⟩,Z3214,(R Z5085 u120 120)⟩,⟨⟨(R u88 Z1159 88),Z6808,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7850,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3575,Z5520⟩⟩,⟨⟨⟨Z141,(R (R (R Z5761 u100 100) u103 103) u106 106),Z141,Z141⟩,⟨(R u30 Z1511 30),Z7097,(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2753,Z3880⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6147,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1897,(R Z7264 u82 82),Z1897,Z1897⟩,(R u127 Z3050 127),(R Z4755 u72 72)⟩,⟨⟨(R Z964 u84 84),Z6671,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2238 u111 111),(R Z7679 u92 92),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3250 127),(R Z5138 u100 100)⟩,⟨⟨Z1282,Z6843,Z1282,Z1282⟩,(R u113 Z2528 113),Z3641,(R (R Z5543 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5585 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1304,(R Z6889 u92 92),Z1304,Z1304⟩,(R u113 Z2568 113),Z3719⟩,⟨⟨(R Z271 u38 38),(R (R Z5836 u103 103) u120 120),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1631 u24 24),Z7142,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z2885 u24 24) u40 40),(R Z4288 u106 106)⟩,⟨⟨(R u79 Z647 79),Z6275,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2002 u40 40),Z7385,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3109,(R (R Z4849 u72 72) u100 100)⟩,⟨⟨Z1053,Z6738,Z1053,Z1053⟩,⟨Z2327,Z7762,Z2327,Z2327⟩,Z3318,Z5328⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5669 u100 100) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1395,(R Z6972 u92 92),Z1395,Z1395⟩,(R u113 Z2633 113),Z3769⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5995,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7185 u82 82),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2978,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R Z719 u80 80),(R Z6479 u92 92),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2139,Z7596,Z2139,Z2139⟩,(R u127 Z3165 127),(R (R Z4888 u72 72) u106 106)⟩,⟨⟨(R u30 Z1093 30),Z6769,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7814,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3460,(R Z5397 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5731 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1495 u94 94),(R Z7037 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3847⟩,⟨⟨(R Z481 u12 12),Z6079,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1826,(R (R Z7234 u82 82) u92 92),Z1826,Z1826⟩,Z3013,(R Z4672 u106 106)⟩,⟨⟨(R u15 Z766 15),Z6591,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2155,(R Z7657 u92 92),Z2155,Z2155⟩,(R Z3225 u94 94),Z5104⟩,⟨⟨(R u88 Z1210 88),Z6817,(R u88 Z1210 88),(R u88 Z1210 88)⟩,(R u112 (R (R Z2503 u80 80) u111 111) 112),Z3604,Z5526⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5767 u100 100) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1515 30),(R Z7109 u92 92),(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R Z2779 u38 38),Z3885⟩,⟨⟨(R u79 Z550 79),Z6163,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7286 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u127 Z3061 127),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R u20 Z972 20),Z6687,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2244,(R Z7683 u92 92),Z2244,Z2244⟩,(R u127 Z3257 127),Z5147⟩,⟨⟨Z1287,Z6847,Z1287,Z1287⟩,(R u113 Z2532 113),Z3647,(R Z5549 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5605 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1308,(R Z6901 u82 82),Z1308,Z1308⟩,(R u113 Z2573 113),Z3729⟩,⟨⟨(R u102 Z283 102),(R (R Z5851 u106 106) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2932 49),Z4452⟩,⟨⟨(R u79 Z658 79),Z6291,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2105,Z7396,Z2105,Z2105⟩,(R Z3119 u92 92),(R Z4854 u72 72)⟩,⟨⟨Z1070,Z6747,Z1070,Z1070⟩,⟨Z2339,Z7767,Z2339,Z2339⟩,Z3326,(R Z5333 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5692 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1401,(R Z6978 u92 92),Z1401,Z1401⟩,Z2645,Z3810⟩,⟨⟨(R u65 Z434 65),Z6015,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1787,(R Z7199 u82 82),Z1787,Z1787⟩,Z2987,(R Z4584 u100 100)⟩,⟨⟨(R u15 Z730 15),Z6535,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2143,Z7626,Z2143,Z2143⟩,Z3185,Z5075⟩,⟨⟨(R u88 Z1105 88),Z6776,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u112 Z2378 112),Z7836,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3493,(R Z5415 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5737 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1502 30),(R Z7044 u82 82),(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R u49 Z2719 49),Z3861⟩,⟨⟨(R u76 Z488 76),Z6095,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1833,(R Z7248 u82 82),Z1833,Z1833⟩,(R Z3017 u106 106),Z4692⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6611,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2212,(R Z7664 u92 92),Z2212,Z2212⟩,(R Z3229 u94 94),Z5113⟩,⟨⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R Z6823 u92 92),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,(R u49 Z2514 49),Z3618,(R Z5532 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5773 u100 100) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1519 30),(R Z7114 u92 92),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u102 Z2798 102),Z4144⟩,⟨⟨(R u79 Z557 79),(R Z6195 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1958 102),(R Z7291 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3085,(R Z4767 u72 72)⟩,⟨⟨(R u20 Z979 20),Z6699,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2263 u48 48),(R Z7687 u92 92),(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R u63 Z3266 63),(R Z5155 u100 100)⟩,⟨⟨Z1292,Z6855,Z1292,Z1292⟩,(R u113 Z2540 113),Z3663,(R (R Z5563 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5616 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z6912 u82 82),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,(R u49 Z2597 49),Z3742⟩,⟨⟨(R Z294 u72 72),(R Z5872 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7167,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2947 113),(R Z4488 u106 106)⟩,⟨⟨Z671,Z6411,Z671,Z671⟩,⟨Z2128,Z7450,Z2128,Z2128⟩,(R Z3123 u92 92),(R (R (R Z4861 u72 72) u100 100) u106 106)⟩,⟨⟨Z1075,(R Z6754 u82 82),Z1075,Z1075⟩,⟨(R Z2345 u111 111),Z7788,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3380,(R Z5363 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5711 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1409 20),Z6996,(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u20 Z2666 20),Z3817⟩,⟨⟨(R u65 Z446 65),Z6031,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7218 u82 82),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2992,(R Z4632 u103 103)⟩,⟨⟨(R u15 Z741 15),Z6555,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2147,(R Z7646 u92 92),Z2147,Z2147⟩,(R u30 Z3197 30),(R Z5080 u103 103)⟩,⟨⟨Z1129,Z6783,Z1129,Z1129⟩,⟨(R u112 Z2390 112),Z7843,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3517,(R Z5513 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5744 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1506 30),(R Z7056 u92 92),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u113 Z2739 113),Z3866⟩,⟨⟨(R Z510 u106 106),(R Z6123 u92 92),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1892 u38 38),(R Z7254 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3030 63),(R Z4728 u120 120)⟩,⟨⟨Z917,Z6627,Z917,Z917⟩,⟨Z2224,(R Z7675 u92 92),Z2224,Z2224⟩,(R u63 Z3244 63),Z5127⟩,⟨⟨Z1265,(R Z6827 u92 92),Z1265,Z1265⟩,(R u49 Z2524 49),Z3633,Z5537⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5787 u100 100) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7128,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2814 63),(R Z4164 u106 106)⟩,⟨⟨(R u76 Z606 76),(R Z6215 u82 82),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7337 u92 92),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3092,(R Z4815 u72 72)⟩,⟨⟨(R u20 Z986 20),Z6711,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u112 Z2274 112),Z7739,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u63 Z3273 63),(R Z5167 u103 103)⟩,⟨⟨Z1296,Z6873,Z1296,Z1296⟩,(R u49 Z2544 49),Z3670,(R Z5567 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5576,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1301 30),Z6881,(R u30 Z1301 30),(R u30 Z1301 30)⟩,(R u49 Z2549 49),Z3697⟩,⟨⟨Z249,(R (R Z5822 u103 103) u106 106),Z249,Z249⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2882 u24 24) u40 40),Z4188⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z6255,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1989,(R Z7342 u92 92),Z1989,Z1989⟩,Z3099,(R Z4827 u72 72)⟩,⟨⟨Z1048,Z6728,Z1048,Z1048⟩,⟨Z2300,Z7758,Z2300,Z2300⟩,(R u127 Z3297 127),Z5185⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5653 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1389 u92 92),(R Z6934 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2623 113),Z3756⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5981 u92 92),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1735 u38 38),(R Z7178 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2958 113),Z4536⟩,⟨⟨Z702,(R Z6471 u92 92),Z702,Z702⟩,⟨Z2135,(R Z7577 u92 92),Z2135,Z2135⟩,(R u127 Z3153 127),(R (R Z4883 u72 72) u106 106)⟩,⟨⟨(R u30 Z1084 30),(R Z6762 u82 82),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2358,Z7795,Z2358,Z2358⟩,Z3417,(R (R Z5379 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5725 u103 103) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1492,Z7028,Z1492,Z1492⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3830⟩,⟨⟨Z459,Z6063,Z459,Z459⟩,⟨Z1820,(R (R Z7230 u82 82) u92 92),Z1820,Z1820⟩,Z3006,(R Z4656 u106 106)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z6579,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z2152,(R Z7651 u92 92),Z2152,Z2152⟩,Z3215,Z5086⟩,⟨⟨(R u88 Z1161 88),Z6809,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7851,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3598,Z5521⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5762 u100 100) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u30 Z1512 30),Z7098,(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R Z2776 u38 38),Z3881⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6151,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u102 Z1905 102),(R Z7279 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3051 127),(R Z4756 u72 72)⟩,⟨⟨(R Z965 u84 84),Z6675,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2240 u111 111),(R Z7680 u92 92),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3253 127),(R Z5141 u106 106)⟩,⟨⟨Z1283,Z6844,Z1283,Z1283⟩,(R u113 Z2529 113),Z3642,(R (R Z5544 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5586,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1305 30),Z6891,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u113 Z2569 113),Z3722⟩,⟨⟨(R Z272 u38 38),(R (R Z5840 u106 106) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),Z7144,(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,Z2912,Z4292⟩,⟨⟨(R u79 Z648 79),Z6279,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2083,Z7389,Z2083,Z2083⟩,Z3111,(R (R Z4851 u72 72) u103 103)⟩,⟨⟨Z1057,Z6742,Z1057,Z1057⟩,⟨Z2328,Z7763,Z2328,Z2328⟩,Z3320,Z5329⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5670 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1396 20),(R Z6973 u92 92),(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u113 Z2634 113),Z3771⟩,⟨⟨Z406,Z5999,Z406,Z406⟩,⟨Z1765,(R Z7186 u82 82),Z1765,Z1765⟩,Z2981,(R (R Z4564 u100 100) u106 106)⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z6483 u92 92),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z2140,Z7600,Z2140,Z2140⟩,(R u127 Z3166 127),(R Z4893 u72 72)⟩,⟨⟨(R u30 Z1094 30),Z6773,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R (R Z2372 u38 38) u48 48),Z7816,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3465,(R Z5401 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5732 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1496 u94 94),(R Z7040 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2700,Z3848⟩,⟨⟨(R Z483 u12 12),Z6083,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1827,(R (R Z7235 u82 82) u92 92),Z1827,Z1827⟩,(R Z3014 u106 106),Z4676⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6595,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2156,(R Z7659 u92 92),Z2156,Z2156⟩,(R Z3226 u94 94),(R Z5105 u100 100)⟩,⟨⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z6819 u92 92),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,(R u49 Z2509 49),Z3613,Z5527⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5768 u100 100) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u30 Z1516 30),(R Z7110 u92 92),(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u102 Z2787 102),(R Z4008 u72 72)⟩,⟨⟨(R u79 Z551 79),(R Z6171 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7287 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z3062 127),(R Z4762 u72 72)⟩,⟨⟨(R u20 Z973 20),Z6691,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2245,(R Z7684 u92 92),Z2245,Z2245⟩,(R u127 Z3261 127),(R (R Z5149 u100 100) u103 103)⟩,⟨⟨Z1288,Z6851,Z1288,Z1288⟩,(R u113 Z2533 113),Z3651,(R Z5550 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1324,(R Z6902 u82 82),Z1324,Z1324⟩,(R u113 Z2575 113),Z3733⟩,⟨⟨Z290,(R Z5852 u106 106),Z290,Z290⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7162,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2940 113),(R Z4460 u120 120)⟩,⟨⟨(R u79 Z659 79),Z6311,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2108,(R Z7424 u92 92),Z2108,Z2108⟩,(R Z3120 u92 92),(R (R Z4856 u72 72) u120 120)⟩,⟨⟨Z1071,(R Z6748 u82 82),Z1071,Z1071⟩,⟨(R Z2342 u111 111),Z7782,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3372,Z5338⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1403 20),(R Z6979 u92 92),(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2647,Z3813⟩,⟨⟨(R u65 Z437 65),Z6019,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1788,(R Z7200 u82 82),Z1788,Z1788⟩,Z2988,(R Z4588 u100 100)⟩,⟨⟨(R u15 Z731 15),Z6539,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2144,Z7631,Z2144,Z2144⟩,Z3194,Z5076⟩,⟨⟨(R u88 Z1106 88),Z6777,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u102 Z2382 102),Z7837,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3495,(R Z5416 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5740 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1503 30),(R Z7048 u82 82),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R u113 Z2727 113),Z3862⟩,⟨⟨(R u76 Z496 76),Z6099,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1834,(R Z7251 u82 82),Z1834,Z1834⟩,Z3018,(R Z4700 u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6615,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2214,(R Z7665 u92 92),Z2214,Z2214⟩,(R u63 Z3234 63),Z5114⟩,⟨⟨Z1254,(R Z6824 u92 92),Z1254,Z1254⟩,(R u49 Z2515 49),Z3619,(R Z5534 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5776 u100 100) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1520 30),(R Z7115 u92 92),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u102 Z2799 102),Z4148⟩,⟨⟨(R u76 Z593 76),(R Z6199 u82 82),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7331,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3086,(R Z4785 u72 72)⟩,⟨⟨(R u20 Z980 20),Z6703,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7736,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u63 Z3268 63),(R Z5156 u100 100)⟩,⟨⟨(R u30 Z1293 30),Z6869,(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2541,Z3665,(R Z5564 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5635 u106 106) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z6914 u82 82),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,(R u49 Z2598 49),Z3745⟩,⟨⟨(R u15 Z308 15),Z5955,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2952 113),Z4492⟩,⟨⟨(R u30 Z688 30),Z6415,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z2130 u106 106),Z7458,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3124,(R (R (R Z4865 u72 72) u100 100) u120 120)⟩,⟨⟨Z1076,(R Z6755 u82 82),Z1076,Z1076⟩,⟨(R Z2347 u111 111),Z7790,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3392,(R Z5370 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5712 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1412 20),Z6998,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u20 Z2667 20),Z3823⟩,⟨⟨(R u65 Z447 65),(R Z6035 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7222 u82 82),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2995,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨(R u79 Z747 79),Z6559,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2148,(R Z7647 u92 92),Z2148,Z2148⟩,Z3198,(R Z5081 u106 106)⟩,⟨⟨(R Z1154 u24 24),Z6784,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 Z2394 102),Z7845,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3521,(R Z5514 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5750 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1507 30),Z7065,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u113 Z2744 113),Z3868⟩,⟨⟨Z512,Z6131,Z512,Z512⟩,⟨(R Z1893 u38 38),(R Z7256 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3037 63),Z4732⟩,⟨⟨Z960,Z6659,Z960,Z960⟩,⟨Z2229,(R Z7676 u92 92),Z2229,Z2229⟩,(R u63 Z3247 63),(R Z5128 u100 100)⟩,⟨⟨Z1267,(R Z6828 u92 92),Z1267,Z1267⟩,(R u113 Z2525 113),Z3635,(R Z5539 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5788 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7131,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2815 63),Z4168⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z6219 u82 82),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7338 u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3093,(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R u20 Z990 20),Z6713,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z7740,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,(R u127 Z3291 127),(R (R Z5175 u106 106) u120 120)⟩,⟨⟨Z1297,Z6875,Z1297,Z1297⟩,(R u49 Z2545 49),Z3680,(R (R Z5569 u106 106) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18909 ok18909)
