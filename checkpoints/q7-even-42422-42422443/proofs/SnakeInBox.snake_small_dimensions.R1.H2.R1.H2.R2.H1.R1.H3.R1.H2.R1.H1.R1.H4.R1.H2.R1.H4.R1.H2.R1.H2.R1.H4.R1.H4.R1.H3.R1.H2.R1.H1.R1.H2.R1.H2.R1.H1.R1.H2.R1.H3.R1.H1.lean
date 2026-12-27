import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756683906732064784) (lf 57349) (lf 57349)) (node (lf 6715398561535624495238) (lf 14630469704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605092909203) (lf 14764728412) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798484) (lf 16375513124) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79790579942186610048679940) (lf 79169669234704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664260750) (lf 8855446074954330406990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389402717) (lf 801715505831755784) (lf 8389402717) (lf 8389402717)) (node (lf 1056831) (lf 129753781469226) (lf 1056831) (lf 1056831))) (node (node (lf 79724123619464) (lf 119852807454744) (lf 79724123619464) (lf 79724123619464)) (node (lf 516143) (lf 1062954524816015372) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 8560036924712169029644) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 8117450199120411656248) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 8264961092519480180776) (lf 15944730714125) (lf 15944730714125)) (node (lf 6241738821) (lf 134153237332016) (lf 6241738821) (lf 6241738821)) (node (lf 7584194667) (lf 108861583835156) (lf 7584194667) (lf 7584194667)) (node (lf 3195219) (lf 134153975529546) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1204363) (lf 10939334684) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 14228095060) (lf 31339370061861) (lf 31339370061861)) (node (lf 134705007206611) (lf 6789032397843495747592) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 97867675353126) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 95667175669776) (lf 10403029131) (lf 10403029131)) (node (lf 1515699) (lf 1080983765658763354) (lf 1515699) (lf 1515699)) (node (lf 778319) (lf 7453376393276635529224) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 891820483057057840) (lf 1958079) (lf 1958079))) (node (node (lf 14161240211) (lf 14227767320) (lf 14161240211) (lf 14161240211)) (node (lf 116561454579844) (lf 1044940126843371540) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040927463) (lf 8117450174931155845132) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 120958627840056) (lf 3309863) (lf 3309863))) (node (node (lf 778263) (lf 8265069178910537269288) (lf 778263) (lf 778263)) (node (lf 12249124504285802430476) (lf 1044940129259290680) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194287) (lf 91262686642212) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 127557442535506) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9463472261) (lf 1335354) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 954876376337989704) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211661586583) (lf 666607517010395144) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515448) (lf 11140726822) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171471) (lf 927820693310603280) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 860285394489851912) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 120955406614536) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1062960569982206000) (lf 3252619) (lf 3252619))) (node (node (lf 1677910023) (lf 92363808899100) (lf 1677910023) (lf 1677910023)) (node (lf 8486466157489704943750) (lf 120952655151140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 1062926485121794060) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 945863679390908484) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 131953073193006) (lf 6509830173) (lf 6509830173)) (node (lf 7583965263) (lf 909835989198389318) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 393252) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3441009))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (node (lf 15906201741) (lf 1008926169741606984) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855819) (lf 6789149491433807593480) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 1044928579018031146) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175854093) (lf 8265096187314162008080) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279021593) (lf 860268902083624972) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1099005860212703280) (lf 3457297) (lf 3457297))) (node (node (lf 31338296188949) (lf 123151745351708) (lf 31338296188949) (lf 31338296188949)) (node (lf 7181295691) (lf 105015306240048) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621449384) (lf 8707610881700160389140) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293509) (lf 8707773038774536716358) (lf 3293509) (lf 3293509))) (node (node (lf 10773348921001831055364) (lf 981884780365283382) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843385361) (lf 990902975072010314) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 1044942872669356068) (lf 16577896691) (lf 16577896691)) (lf 3539321)))) (node (node (node (node (lf 90119) (lf 927831143100301328) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 1015880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1744981) (lf 15839256684) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 1099008059235991588) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 92918464454789) (lf 79169669267472) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688745) (lf 8265123246295321624660) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820701) (lf 7231952413996934955016) (lf 6241820701) (lf 6241820701)) (node (lf 974943) (lf 945853783786012720) (lf 974943) (lf 974943))) (node (node (lf 1204243) (lf 92362869375000) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 105013292957716) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 76971183046668) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 108863999754296) (lf 3440927) (lf 3440927))) (node (node (lf 85837127537679366701088780) (lf 116559507521576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6241738765) (lf 12819251250) (lf 6241738765) (lf 6241738765)) (node (lf 16175177963) (lf 9932767252) (lf 16175177963) (lf 16175177963)) (node (lf 3359063) (lf 1062964968028782672) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 11274616867) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 136353804124246) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206597) (lf 76974940848136) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 8560118003799113007142) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 819734301850910736) (lf 13624270987) (lf 13624270987)) (node (lf 2007219) (lf 105013293342740) (lf 2007219) (lf 2007219)) (node (lf 1827023) (lf 8560181037701221892104) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 13153894448) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944596496403) (lf 16643981336) (lf 15944596496403) (lf 15944596496403)) (node (lf 1630279) (lf 12818186276) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7453376395475658784780) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 8707854095871248138296) (lf 3359023) (lf 3359023))) (node (node (lf 1319055) (lf 8855401018067335692328) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929432590) (lf 909834889686761540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 91264834125860) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 129757136912476) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221601413) (lf 1597512) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1080977167783411784) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951382) (lf 9002677715489687502856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 1098969576328790054) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301985295) (lf 1008885487811231760) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 891817738707189768) (lf 135802102669479) (lf 135802102669479)) (node (lf 942183) (lf 8560280116893024223240) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 127550328799280) (lf 3318163) (lf 3318163))) (node (node (lf 3691175943) (lf 475164) (lf 3691175943) (lf 3691175943)) (node (lf 57729796874311) (lf 882796792805621798) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803303) (lf 129751768203276) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 1062957271447371844) (lf 3277113) (lf 3277113))) (node (node (lf 15100813457) (lf 9150512897748741242926) (lf 15100813457) (lf 15100813457)) (node (lf 44535523123217) (lf 13288333382) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419347177) (lf 134148203610148) (lf 141303419347177) (lf 141303419347177)) (lf 3539313))) (node (node (node (lf 11208417415) (lf 123156241842248) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 1080987063388209224) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675162) (lf 93467615510536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 138004951548122) (lf 101166478721066) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 44533509398541) (lf 8855401004873196158992) (lf 44533509398541) (lf 44533509398541)) (node (lf 12416639145) (lf 860285394758287372) (lf 12416639145) (lf 12416639145)) (node (lf 1990819) (lf 828739301008506892) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 107764085456946) (lf 3277077) (lf 3277077))) (node (node (lf 10330428900450345598996) (lf 1080977167783411740) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 129207314800843) (lf 108864469516336) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 8707628896098669903892) (lf 7181262891) (lf 7181262891)) (node (lf 3375433) (lf 120959567364166) (lf 3375433) (lf 3375433))) (node (node (lf 56628003266567) (lf 14227767354) (lf 56628003266567) (lf 56628003266567)) (node (lf 63227757764691) (lf 115461539381328) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 111056043720740) (lf 16577880275) (lf 16577880275)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 1008895936393117712) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 123159127523406) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327135158341) (lf 16375513183) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498644) (lf 891803990382477350) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 92368641532038) (lf 756683906128085008) (lf 92368641532038) (lf 92368641532038)) (node (lf 11216124826914795094032) (lf 8855419057754612645974) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123160135155924) (lf 8560117987306438590472) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105583) (lf 882806686598234160) (lf 2105583) (lf 2105583))) (node (node (lf 5570453523) (lf 92367298560024) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 891817739512496148) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 97865930522636) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8117477220718175928376) (lf 3195173) (lf 3195173))) (node (node (lf 10478164982626875768844) (lf 136350717116456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5436383245) (lf 882810542673657912) (lf 5436383245) (lf 5436383245)) (node (lf 7584211051) (lf 1098959680724140052) (lf 7584211051) (lf 7584211051)) (node (lf 3359067) (lf 16375513168) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 92369916067880) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 136354072559706) (lf 57727649128457) (lf 57727649128457)) (node (lf 1098999269653364884) (lf 666607514057605128) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 8560172046994641551398) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 113259361976336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187349) (lf 127556167467103) (lf 16443187349) (lf 16443187349)) (node (lf 12987084341976450695200) (lf 945830694042075144) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1098986069003108400) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182981044251920580612) (lf 119852807815192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 98531217785703672605851654) (lf 107764957872164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 909804095912099852) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 108864805060676) (lf 3244337) (lf 3244337))) (node (node (lf 1564827) (lf 7822239238048180518958) (lf 1564827) (lf 1564827)) (node (lf 131405532684431) (lf 13154902084) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 909820588183601188) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342691) (lf 134156257230956) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1006706695) (lf 14362894422) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 981901273039798344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398278219) (lf 828737101985251336) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 129753513033766) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892722831) (lf 7822347307946563190800) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 9127321608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 9003074032256896827400) (lf 1925349) (lf 1925349)) (node (lf 3457287) (lf 1044950569250865200) (lf 3457287) (lf 3457287))) (node (node (lf 14429642899) (lf 14362001436) (lf 14429642899) (lf 14429642899)) (node (lf 44535120437257) (lf 882810541734133802) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 81367081975828) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473723) (lf 127556503011396) (lf 3473723) (lf 3473723))) (node (node (lf 352291) (lf 113261912113206) (lf 352291) (lf 352291)) (node (lf 6510223433) (lf 1098987173548294214) (lf 6510223433) (lf 6510223433)) (node (lf 140753663541480) (lf 101160438923300) (lf 140753663541480) (lf 140753663541480)) (lf 3342709))) (node (node (node (lf 1122313) (lf 113260637421646) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 7896161339924160348238) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510321755) (lf 882780298319101960) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419804) (lf 111062083518506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 82209907429028706310520840) (lf 8855419019271705673744) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 136351858475176) (lf 909832137485139980) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 9395535884) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 1044932977064804402) (lf 3424537) (lf 3424537))) (node (node (lf 1946378259) (lf 1117015860944044060) (lf 1946378259) (lf 1946378259)) (node (lf 981897982089117834) (lf 115455096930352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 1062930883168043028) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 8560280150977884684358) (lf 3359055) (lf 3359055))) (node (node (lf 88859811120682653817520134) (lf 16643981370) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 127556167467088) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 1062960569982205988) (lf 16309182643) (lf 16309182643)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 113260637044760) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 117661971955796) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132995510293) (lf 1099005865245966440) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 1044926379994775590) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 8043537100045640073232) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 1117010363654537302) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1826911) (lf 8117450172732132589576) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 945857082320945200) (lf 2056383) (lf 2056383))) (node (node (lf 14161191059) (lf 475160) (lf 14161191059) (lf 14161191059)) (node (lf 5704851525) (lf 945837291984273428) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 101164465455116) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 990893079265935416) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 1008898681950765096) (lf 221207) (lf 221207)) (node (lf 7315628101) (lf 12819300408) (lf 7315628101) (lf 7315628101)) (node (lf 7449731119) (lf 129752305074196) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 1062977062656868432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 13087653934) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 15033401440) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 6789068426640514777096) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 909818389563260966) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9887580933094851559428) (lf 123154966773776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 860268901815189512) (lf 31339772796967) (lf 31339772796967)) (node (lf 140752589668572) (lf 1062924286098538504) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303889133792) (lf 111056043720752) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 14295408773) (lf 119855089664024) (lf 14295408773) (lf 14295408773)) (node (lf 1035945575865442498) (lf 115455096930340) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642313) (lf 945832893065330700) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 909834882237677636) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140627507527822) (lf 113261375242286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998018190) (lf 1044942872669577284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722499121) (lf 101158828245028) (lf 62129722499121) (lf 62129722499121)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 981902372551442504) (lf 15771984011) (lf 15771984011)) (node (lf 138003542139091) (lf 9127100424) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 891806189405732906) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13892706439) (lf 9150512881256066826256) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 1044940126038065160) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 7305577262904345001996) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 15838576688) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 1015836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12101532530700077023240) (lf 12819185706) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9150666052579048063144) (lf 747678905225494548) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (node (lf 6510223377) (lf 945866978798223434) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 909834881834975268) (lf 7852679251) (lf 7852679251)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 1080987066810892384) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971431) (lf 9150548944137946316878) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241869853) (lf 990866690986606600) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 1062942977796210730) (lf 1056891) (lf 1056891))) (node (node (lf 79724190736521) (lf 1008885489690476560) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957843482) (lf 12818939916) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 6789149493632830849036) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 7305793459875714990136) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 7822203205952626606120) (lf 6107389979) (lf 6107389979)) (node (lf 5436432453) (lf 120952655151152) (lf 5436432453) (lf 5436432453)) (node (lf 16846250155) (lf 101165002326036) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 115462277578826) (lf 3490127) (lf 3490127))) (node (node (lf 100616656707719) (lf 1117012562409111610) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211795902611) (lf 14093639762) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306159701) (lf 129749620490276) (lf 66528306159701) (lf 66528306159701)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 10939924496) (lf 90117) (lf 90117)) (node (lf 8486322024707362447522) (lf 15033172040) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929188018558074372242) (lf 14967079004) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 1062970465587003428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 79791760605864921497911300) (lf 1116971880478343184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664227982) (lf 9150666037728258162766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321693) (lf 7748434226463977652232) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 9003074050948594499626) (lf 1007727) (lf 1007727))) (node (node (lf 87970662170764) (lf 123151744991256) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564855) (lf 1098983321835044876) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 828739301008605196) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 8560172056890246201400) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 11274764328) (lf 18143888187405) (lf 18143888187405)) (node (lf 7315480645) (lf 882810542271004722) (lf 7315480645) (lf 7315480645)) (node (lf 8389501035) (lf 8707754996888236507156) (lf 8389501035) (lf 8389501035)) (node (lf 3277139) (lf 8707908148962381332554) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335435) (lf 113260637044764) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 119861129461846) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785941) (lf 7231754255613330292744) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 7231952430489609371686) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 783705504831881232) (lf 11476770955) (lf 11476770955)) (node (lf 12416606357) (lf 1117012562677792858) (lf 12416606357) (lf 12416606357)) (node (lf 1843423) (lf 891787498379329544) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 909834881834975280) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161436819) (lf 14362001432) (lf 14161436819) (lf 14161436819)) (node (lf 125357547602052) (lf 1062954525352886292) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577798375) (lf 8560172032700990390284) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 127555697705016) (lf 3162411) (lf 3162411))) (node (node (lf 86441664369572614215221262) (lf 8855364989270316662824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 1062954527768805432) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 828753594659684388) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 129756465823826) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 1597498) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 963883575726948424) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804116066455) (lf 81372987424776) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259417144) (lf 990883183661285414) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154255887) (lf 954842291477479440) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 860288693024784392) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 127552476479496) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 115454224498736) (lf 3260675) (lf 3260675))) (node (node (lf 3691192343) (lf 11677319196) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453701) (lf 127556167467044) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 1098955282677628940) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473719) (lf 13153992772) (lf 3473719) (lf 3473719))) (node (node (lf 2214797329) (lf 136351119769646) (lf 2214797329) (lf 2214797329)) (node (lf 5436465169) (lf 108864469598278) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 120952453464100) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3457393))) (node (node (node (lf 13355786375) (lf 1335420) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 1080983764853276744) (lf 1941645) (lf 1941645)) (node (lf 120410684874907) (lf 91268592222216) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 1062942977795948586) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175854089) (lf 8855391997673941401616) (lf 26939175854089) (lf 26939175854089)) (node (lf 1405189058262908968) (lf 105012755988492) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1925315) (lf 9002677717688710758412) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 1099008059235991600) (lf 3490065) (lf 3490065))) (node (node (lf 31337759285257) (lf 131948912115740) (lf 31337759285257) (lf 31337759285257)) (node (lf 5302214667) (lf 105015708942384) (lf 5302214667) (lf 5302214667)) (node (lf 1925227) (lf 765693303735009300) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 13288210502) (lf 3342661) (lf 3342661))) (node (node (lf 1315106069256880132) (lf 8265123229802647207990) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62128917192721) (lf 1062960575552520266) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 1062957271447273508) (lf 16846332147) (lf 16846332147)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 954852740864573456) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 116562057658446) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 15838576735) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114405) (lf 801731996492890150) (lf 16712114405) (lf 16712114405))) (node (node (lf 79174032212100) (lf 927820693310242832) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688721) (lf 8855419056655101018196) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718556701) (lf 7305739390291907379208) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 11945787440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422724115) (lf 11274616856) (lf 3422724115) (lf 3422724115)) (node (lf 614467) (lf 860285395295158292) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 9395634188) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 8560181064089500958776) (lf 3490079) (lf 3490079))) (node (node (lf 10478164982626875818004) (lf 117659019165736) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7315480589) (lf 990896933328093234) (lf 7315480589) (lf 7315480589)) (node (lf 16175177957) (lf 990873288056635412) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 14764703824) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 14362312790) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330671253) (lf 8117197971152999383048) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 7453367402570055188518) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 7896026197850478526480) (lf 11476885643) (lf 11476885643)) (node (lf 16443138197) (lf 12818571312) (lf 16443138197) (lf 16443138197)) (node (lf 1843297) (lf 8707754990291166740488) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 990899676335603760) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496389) (lf 1015832) (lf 15944596496389) (lf 15944596496389)) (node (lf 47834058006599) (lf 6375735332) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 891789697402585100) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 8707908139066776682552) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 8855446054063609479208) (lf 1564833) (lf 1564833)) (node (lf 131405532717255) (lf 909834883244310596) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 11140382756) (lf 16040714415) (lf 16040714415)) (node (lf 3195235) (lf 134155183489116) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221666949) (lf 13825761358) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 1117005965339246664) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108007568553853078) (lf 747672307484622856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 115459861659686) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956875) (lf 1080943082922901520) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 909832137216704520) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 9003001974662858768392) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 129749620490288) (lf 3350935) (lf 3350935))) (node (node (lf 5838659591) (lf 589852) (lf 5838659591) (lf 5838659591)) (node (lf 44535120453641) (lf 12819152934) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 134149814779916) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 1098986069003206724) (lf 3359035) (lf 3359035))) (node (node (lf 15033704592) (lf 954858786836348974) (lf 15033704592) (lf 15033704592)) (node (lf 62128917192783) (lf 1044943978019749958) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 97861903990820) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178869))) (node (node (node (lf 13355901063) (lf 131952334995528) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349391) (lf 1117015860944044104) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956933029609626) (lf 8707628889501600137224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 7748515309948968140842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 44533509398537) (lf 9150548910053085855760) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622839) (lf 860288693293219852) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 882782497342259212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 108863597101106) (lf 3293461) (lf 3293461))) (node (node (lf 10330428900450345598984) (lf 1008922871206674460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 120410416439435) (lf 111063492804656) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 81369229557780) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 127556637229126) (lf 3424585) (lf 3424585))) (node (node (lf 88858040197222780681601030) (lf 14630469690) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102158438020456222141603906) (lf 1564752) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 13556596772) (lf 16577880243) (lf 16577880243)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 10938974232) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 131955220676686) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734814781461) (lf 1062970471157170268) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 91264834207782) (lf 2023543) (lf 2023543))) (node (node (lf 92368641532036) (lf 92368640737296) (lf 92368641532036) (lf 92368641532036)) (node (lf 1369155862660448272) (lf 8855446079352376918102) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15034196186) (lf 7305793433487435923464) (lf 15034196186) (lf 15034196186)) (node (lf 2105535) (lf 891813885987192880) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 11677319192) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 909808494965243924) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 7231952416195958210572) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 8560199078488010473528) (lf 3227941) (lf 3227941))) (node (node (lf 270363) (lf 11275305000) (lf 270363) (lf 270363)) (node (lf 7315628113) (lf 891817741928415288) (lf 7315628113) (lf 7315628113)) (node (lf 7584211023) (lf 115458653700116) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 1044956066809086032) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 1008898686447255592) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 14630748250) (lf 57728185999369) (lf 57728185999369)) (node (lf 1098995421161226388) (lf 6272559592575707807752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 8707745999584586399782) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 2007189) (lf 129755190755423) (lf 2007189) (lf 2007189)) (node (lf 106390194929471084095471648) (lf 9127460872) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 108857020432432) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182981046450943836164) (lf 131948912115736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 98531217821732469624815622) (lf 108864469516324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 111060070252556) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 8117459212916736180292) (lf 3309873) (lf 3309873))) (node (node (lf 1237135) (lf 11677417518) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 13154115652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 93463857414180) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178857) (lf 8707908158857985982556) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617319431) (lf 14631329882) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 1008922871206674504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104575551798932480008470554) (lf 882780298319003656) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360888) (lf 8707908129171172032550) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745222795) (lf 7896134284241535614992) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 12818907144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 666609713080860684) (lf 1990885) (lf 1990885)) (node (lf 3490055) (lf 1062964968028782640) (lf 3490055) (lf 3490055))) (node (node (lf 12282159239) (lf 15033171996) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 882798991828877354) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 81369229459476) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 129755526299716) (lf 3506491) (lf 3506491))) (node (node (lf 417827) (lf 116560447045686) (lf 417827) (lf 417827)) (node (lf 7583965257) (lf 111063492853834) (lf 7583965257) (lf 7583965257)) (node (lf 140753663525096) (lf 12348489764) (lf 140753663525096) (lf 140753663525096)) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 1008922875703066708) (lf 13745036271623) (lf 13745036271623)) (node (lf 91277957943850287122137102) (lf 8855392031758801862734) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725987057755) (lf 909801896485978120) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 11409162282) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 82209907429036952849072140) (lf 9150566924451595370512) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439015923739) (lf 909804096918732812) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 1044912086343516172) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 1062947375842721842) (lf 3473689) (lf 3473689))) (node (node (lf 1946378251) (lf 123153624596508) (lf 1946378251) (lf 1946378251)) (node (lf 1053955576127045770) (lf 1564720) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 801722102901522452) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 13556645962) (lf 3408207) (lf 3408207))) (node (node (lf 100617059377319) (lf 1015866) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222074355730) (lf 129757338239056) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 655396) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 92369915805724) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 123159530176596) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327672045589) (lf 1099008064269221996) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 1062940778772693030) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033287691) (lf 8264898028930557345808) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 8855446081551400173658) (lf 12282388627) (lf 12282388627)) (node (lf 794719) (lf 8560172030501967134728) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 12348489776) (lf 2023663) (lf 2023663))) (node (node (lf 12013723795) (lf 131948912001048) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 12819005460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 7453367388276404027404) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 1044936275599687736) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 1080956277062434856) (lf 221199) (lf 221199)) (node (lf 6241689613) (lf 12348809272) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 134150351650836) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 1099005860212703312) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 1008901984982138926) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 136355548954736) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672278) (lf 7231790284410349322248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393785) (lf 111061815083046) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731940491) (lf 131951059927056) (lf 9731940491) (lf 9731940491)) (node (lf 65424633258023) (lf 666607518017028104) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709958095008) (lf 1098953083654373384) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 13556596784) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 123153624596504) (lf 116558232961156) (lf 116558232961156)) (node (lf 963883583311200390) (lf 1564708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 9395896332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 111063828348996) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 116559910174766) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 1062957277017636932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 107756703318052) (lf 62129454063665) (lf 62129454063665)) (lf 3244397))) (node (node (node (lf 79187223900077411688054791) (lf 16107044931) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1053937981793255562) (lf 1008923970718318664) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510733439131) (lf 1044909887320260616) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180968632) (lf 93463857463338) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892968591) (lf 927820696397660176) (lf 13892968591) (lf 13892968591)) (node (lf 31339772715033) (lf 1044909887320743944) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 7453151215494289850380) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 16375513136) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 113254932742172) (lf 13745439023113) (lf 13745439023113)) (node (lf 12101532530700077006856) (lf 990896932791222314) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1080992019110461608) (lf 747678907372978196) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821))) (node (node (lf 1315073083908046852) (lf 136351656640566) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7583965201) (lf 13557555274) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 107757508788260) (lf 7852679219) (lf 7852679219)) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 123156242071648) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 963883578277150798) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 1044909887320358920) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 1098971775352045610) (lf 1056887) (lf 1056887))) (node (node (lf 88520417976457) (lf 9150666003643397701648) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564735) (lf 9396019212) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 7231871351402665394188) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 7453367412465659838520) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 8264925063722461151272) (lf 14698111123) (lf 14698111123)) (node (lf 6241787979) (lf 127556167467056) (lf 6241787979) (lf 6241787979)) (node (lf 15772246187) (lf 882786896194338836) (lf 15772246187) (lf 15772246187)) (node (lf 3211601) (lf 120959835799626) (lf 3211601) (lf 3211601))) (node (node (lf 127005875314855) (lf 13825065032) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361361107) (lf 1044950575089516626) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 14764703780) (lf 68727597867093) (lf 68727597867093)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 13087408144) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 16107044936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206032956583854226) (lf 15570821224) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114419) (lf 1062977062656868388) (lf 16712114419) (lf 16712114419))) (node (node (lf 79791760605869319544422404) (lf 756683904920027152) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959233624260750) (lf 1080977168588996686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057693) (lf 97865662087176) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 882803388063301680) (lf 1007711) (lf 1007711))) (node (node (lf 87970662170760) (lf 131948911755288) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564847) (lf 105013292859412) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 882782497342357516) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 8707746009480191049784) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 11274879016) (lf 51129237020685) (lf 51129237020685)) (node (lf 5033730061) (lf 891817741525762098) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 111060607123476) (lf 8389533805) (lf 8389533805)) (node (lf 3293523) (lf 14093533264) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597579) (lf 123156241842204) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 123159664394326) (lf 57727649128485) (lf 57727649128485)) (node (lf 134704470319301) (lf 7453115184498247565320) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130791) (lf 828753596270444582) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 9150368766067990708240) (lf 13624254603) (lf 13624254603)) (node (lf 16443187379) (lf 1117015861212676192) (lf 16443187379) (lf 16443187379)) (node (lf 1827035) (lf 108860778528776) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 107757508788272) (lf 2105473) (lf 2105473))) (node (node (lf 7748434236364146507923) (lf 15033171992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026937276495052932) (lf 1098983322371915796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 8707745985290935238668) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 129754720993336) (lf 3195179) (lf 3195179))) (node (node (lf 1319067) (lf 954855488301465640) (lf 1319067) (lf 1319067)) (node (lf 44535523139655) (lf 891820491177246788) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 882796790993436708) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 134154512400466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 1335368) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 981897974504865864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1108007568553951430) (lf 8117233999950018412552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710125199416) (lf 1044926379995037734) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301739535) (lf 963849490866438160) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 882810539452432392) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 129751499767816) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 655408) (lf 3285391) (lf 3285391))) (node (node (lf 5838675991) (lf 954858784151683100) (lf 5838675991) (lf 5838675991)) (node (lf 57729259987013) (lf 129755190755364) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 120955675049996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506487) (lf 990899676335702084) (lf 3506487) (lf 3506487))) (node (node (lf 6509830169) (lf 11677958190) (lf 6509830169) (lf 6509830169)) (node (lf 53331750412361) (lf 945864786217418822) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279994892218925104) (lf 127550328537124) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1597564) (lf 11208351879) (lf 11208351879)) (node (lf 15839084684) (lf 1117012562409111624) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029675210) (lf 8560036922513145774088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 801734197529428010) (lf 16846315739) (lf 16846315739))) (node (node (lf 26939175837705) (lf 8043744265628499492880) (lf 26939175837705) (lf 26939175837705)) (node (lf 11511308765289750265880) (lf 860280996711710732) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925283) (lf 747674506507878412) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 101167015591986) (lf 3522833) (lf 3522833))) (node (node (lf 84626873552489231146975240) (lf 8322088988) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7181393995) (lf 107764957872176) (lf 7181393995) (lf 7181393995)) (node (lf 7315742795) (lf 7231889370199221420052) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 1044943972181082182) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 589882) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298454544) (lf 1062960569982378058) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443662547) (lf 1098986069003108388) (lf 16443662547) (lf 16443662547)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870333050617872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 117661569302606) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327672045651) (lf 15839518828) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114389) (lf 828753594659766310) (lf 16712114389) (lf 16712114389))) (node (node (lf 756683911430455428) (lf 963849490866077712) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695639569) (lf 1008922873085821012) (lf 62125695639569) (lf 62125695639569)) (node (lf 8389369885) (lf 828737103596027912) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 1044932977064558640) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 92363808899096) (lf 5570207763) (lf 5570207763)) (node (lf 680003) (lf 860288693830090772) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 990868890009862156) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 909828285167910968) (lf 3522847) (lf 3522847))) (node (node (lf 10478164982626875817996) (lf 123156577386536) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6241787973) (lf 1044940128856637490) (lf 6241787973) (lf 6241787973)) (node (lf 131957302051044) (lf 1044916484390387732) (lf 131957302051044) (lf 131957302051044)) (node (lf 3473751) (lf 15570108496) (lf 3473751) (lf 3473751)))) (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 123159932829786) (lf 31339370061833) (lf 31339370061833)) (node (lf 134704470204565) (lf 8707493781512778776584) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 882796791798988838) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 9664151568) (lf 13624369291) (lf 13624369291)) (node (lf 1515669) (lf 107764958093380) (lf 1515669) (lf 1515669)) (node (lf 12987084341976450695248) (lf 909801896888844296) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034801) (lf 1044942872669356080) (lf 8658034801) (lf 8658034801))) (node (node (lf 46731190542357) (lf 113254932742168) (lf 46731190542357) (lf 46731190542357)) (node (lf 56630687883271) (lf 105015306240036) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 108861046964236) (lf 16577781959) (lf 16577781959)) (node (lf 3178801) (lf 7453376426261984362564) (lf 3178801) (lf 3178801))) (node (node (lf 1269911) (lf 9150666016837537234984) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 107764957970500) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1044926379994693668) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260771) (lf 129757942218856) (lf 3260771) (lf 3260771)))) (node (node (node (lf 882786900221427845) (lf 13826023502) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 58827831894059) (lf 113258019799112) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 765686706262540296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 120957419880486) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956871) (lf 1116971880478736400) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 74772159913992) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 8707908112678497615880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 134148203872304) (lf 3416479) (lf 3416479))) (node (node (lf 5838921751) (lf 13825064988) (lf 5838921751) (lf 5838921751)) (node (lf 57729259986953) (lf 990883183862710310) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 8707854071681992327180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391803) (lf 115461874925636) (lf 3391803) (lf 3391803))) (node (node (lf 303139) (lf 12214288438) (lf 303139) (lf 303139)) (node (lf 53331750412305) (lf 1044943972181205062) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124990184) (lf 11945787428) (lf 132507124990184) (lf 132507124990184)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 954876381639639118) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060971) (lf 123153624596552) (lf 61026184060971) (lf 61026184060971)) (node (lf 9224371956382669815962) (lf 801715503818473480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 107763548586026) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 82208726765350394861289480) (lf 963849493416689680) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 136901614297257) (lf 882810539720867852) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 909804095509135372) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 945853783786258482) (lf 3375385) (lf 3375385))) (node (node (lf 10330428900450345582600) (lf 116556554731548) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 129206509461643) (lf 12818448432) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 9932505108) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 129755660517446) (lf 3457353) (lf 3457353))) (node (node (lf 88859811120685952419553314) (lf 15033172026) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102157552558725185994768402) (lf 778320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 990902974870536228) (lf 16846315731) (lf 16846315731)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1335320) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 136353267253326) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327135158293) (lf 1062970465587028060) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 945847186716229670) (lf 8121147507) (lf 8121147507))) (node (node (lf 1138699) (lf 756683907067609104) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 9150666042126304673878) (lf 1466419) (lf 1466419)) (node (lf 14832845012) (lf 882780299124572168) (lf 14832845012) (lf 14832845012)) (node (lf 2056439) (lf 909828284765110320) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 12214255640) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 105013293219860) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 7453313345080875483148) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 8707773031077955321912) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 927833887450136616) (lf 270351) (lf 270351)) (node (lf 6241787917) (lf 105015709139000) (lf 6241787917) (lf 6241787917)) (node (lf 7584210991) (lf 120956211920916) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 1062970465587003472) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 92369916493864) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 131956428636256) (lf 101716168335497) (lf 101716168335497)) (node (lf 9003002017000365523092) (lf 666607514862911496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 7453376409769309945894) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946263563) (lf 117657408552976) (lf 1946263563) (lf 1946263563)) (node (lf 134152768077972) (lf 860264503768612872) (lf 134152768077972) (lf 134152768077972)) (node (lf 12987084341976450596896) (lf 990866690986868744) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 13288128560) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182981046451145187332) (lf 963883575726948376) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 127008023109831) (lf 111063492804644) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 8117477196528920117260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 8560181070686570725444) (lf 3162419) (lf 3162419))) (node (node (lf 1564823) (lf 954858784151781422) (lf 1564823) (lf 1564823)) (node (lf 999912930287337614) (lf 990899676537126980) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695729) (lf 11408850980) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211625) (lf 9003074085033454960744) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 1080980466318344264) (lf 11745452171) (lf 11745452171)) (node (lf 104576584825608357357895706) (lf 909801896485879816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284664) (lf 9003074048749571244070) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706443) (lf 8043708236831480463376) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 9127583752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 6567707499954620760076) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 14764703792) (lf 3178761) (lf 3178761))) (node (node (lf 14429642887) (lf 16107044892) (lf 14429642887) (lf 14429642887)) (node (lf 57729796874249) (lf 891817740988891178) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 9932406804) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 134153572876356) (lf 3522875) (lf 3522875))) (node (node (lf 1368227) (lf 117659958689846) (lf 1368227) (lf 1368227)) (node (lf 5436416017) (lf 122609103142986) (lf 5436416017) (lf 5436416017)) (node (lf 1990771) (lf 1044936275599491108) (lf 1990771) (lf 1990771)) (lf 3375481))) (node (node (node (lf 40133852209159) (lf 1008926174237950042) (lf 40133852209159) (lf 40133852209159)) (node (lf 91277957943849737030778894) (lf 8265105228598277226574) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555816989) (lf 74772159791112) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 990885382684540970) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 82209907429036952849072136) (lf 981863891926204432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949035) (lf 122604942393356) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 1062926485121433612) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 129754318340146) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 95668786282536) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 778288) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 97866467393556) (lf 16040943787) (lf 16040943787)) (node (lf 3440975) (lf 990902974870585418) (lf 3440975) (lf 3440975))) (node (node (lf 96218610196615) (lf 113254932742202) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 134153237332048) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 120952453726244) (lf 2007157) (lf 2007157)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 1335324) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 131955623329876) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 5460866824533992112136) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 1098969576328527910) (lf 7986798679) (lf 7986798679))) (node (node (lf 5033517067) (lf 8855193839290336739344) (lf 5033517067) (lf 5033517067)) (node (lf 16308953267) (lf 9150593986731289870426) (lf 16308953267) (lf 16308953267)) (node (lf 778331) (lf 8707745983091911983112) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1044936275599491120) (lf 2023615) (lf 2023615))) (node (node (lf 14161207443) (lf 589848) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182341) (lf 9932890132) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798631) (lf 882782498147827724) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 1062950674377605176) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 1116985074618269736) (lf 778267) (lf 778267)) (node (lf 7315431437) (lf 14966784056) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 8707908119275567382548) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 1099008059235991632) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 12215148598) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 16107143280) (lf 101166412513416) (lf 101166412513416)) (node (lf 12618104422856248573974) (lf 7305577260705321746440) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122617) (lf 8560199068592405823526) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9731940485) (lf 136349106503696) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 105012487553032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564941984) (lf 115457848393736) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 990902974870536240) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 131949717749784) (lf 1237015) (lf 1237015)) (node (lf 1035941177349128326) (lf 778276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129453998121) (lf 990868890010124300) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 8560199085085080240196) (lf 3359031) (lf 3359031))) (node (node (lf 2214830105) (lf 117659421818926) (lf 2214830105) (lf 2214830105)) (node (lf 5436465225) (lf 1062957271447494724) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184976) (lf 111055640854564) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 16107724912) (lf 9597689991) (lf 9597689991)) (node (lf 1400973) (lf 1080981565829988424) (lf 1400973) (lf 1400973)) (node (lf 138003542139083) (lf 1062924286098178056) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 945849385739485226) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 7896161305839299887120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 1062954524547579912) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 666609716033650700) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 1062970465587003440) (lf 3375377) (lf 3375377))) (node (node (lf 31337759301653) (lf 116553870278684) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663051) (lf 990885382885965866) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 91269397528596) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 9003074065242245660740) (lf 3195205) (lf 3195205))) (node (node (lf 1315106069458231330) (lf 12214829110) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 62128917192777) (lf 13556768842) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896947) (lf 13153894436) (lf 7986896947) (lf 7986896947)) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 79166716444688) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780147877691534) (lf 8265123242996786741326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510321749) (lf 1062924286098276360) (lf 6510321749) (lf 6510321749)) (node (lf 1056879) (lf 120957688315946) (lf 1056879) (lf 1056879))) (node (node (lf 720655664502898824) (lf 92361661317144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 14966423564) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 7453232280287582666764) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 882806687403638840) (lf 3440925) (lf 3440925))) (node (node (lf 14698111115) (lf 100066832859176) (lf 14698111115) (lf 14698111115)) (node (lf 7315529803) (lf 129755190755376) (lf 7315529803) (lf 7315529803)) (node (lf 9224444023324234301610) (lf 107762072190996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244369) (lf 127556905664586) (lf 3244369) (lf 3244369))) (node (node (lf 100617059360903) (lf 14227767368) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410819158163) (lf 1062964973599031378) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389332) (lf 15570108452) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 89619861930000) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 16643981384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206034056095482002) (lf 15570108511) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662549) (lf 1099005860212703268) (lf 16443662549) (lf 16443662549))) (node (node (lf 92918464454791) (lf 9663905808) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189333009) (lf 8855401042256591503444) (lf 26941189333009) (lf 26941189333009)) (node (lf 8389369941) (lf 9002812823478508863496) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 97861903990832) (lf 974959) (lf 974959))) (node (node (lf 87970662154376) (lf 8321728536) (lf 87970662154376) (lf 87970662154376)) (node (lf 565315) (lf 860280997248581652) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 909804095509233676) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 891813886658396216) (lf 3408159) (lf 3408159))) (node (node (lf 10477894764999764770828) (lf 113260972589096) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7315628107) (lf 105015306485810) (lf 7315628107) (lf 7315628107)) (node (lf 13429788193594314408036) (lf 8707773011286746021908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 1044950569250865232) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335443) (lf 92369915953192) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 131955757547606) (lf 31338833158153) (lf 31338833158153)) (node (lf 117112149942421) (lf 630578719991365640) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 101166210285606) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 1466517) (lf 105012756471820) (lf 1466517) (lf 1466517)) (node (lf 1827031) (lf 8117459179931387346952) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 945863679390810160) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 16107044888) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 105014769303588) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 9002893890470824935436) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 134152767569976) (lf 3309867) (lf 3309867))) (node (node (lf 1319063) (lf 8265105207707556298792) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929465358) (lf 891820484734795844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 909818389160312868) (lf 16040911055) (lf 16040911055)) (node (lf 3539297) (lf 127558113624156) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 589891) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237576) (lf 1008919572671742024) (lf 127555698237576) (lf 127555698237576)) (node (lf 999917328870719638) (lf 8707529810309797806088) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 1062940778772955174) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154239495) (lf 981863889644355600) (lf 3154239495) (lf 3154239495)) (node (lf 101717107859607) (lf 882780300131205128) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 134149546344456) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 120952453726256) (lf 3293443) (lf 3293443))) (node (node (lf 5838659603) (lf 12214255644) (lf 5838659603) (lf 5838659603)) (node (lf 40136939708425) (lf 134153237332004) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 127552744914956) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522871) (lf 1044942872669454404) (lf 3522871) (lf 3522871))) (node (node (lf 6509830161) (lf 8265069182209072152622) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434569) (lf 13289119814) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107241) (lf 129749620228132) (lf 132507192107241) (lf 132507192107241)) (lf 3506545))) (node (node (node (lf 13355835527) (lf 119857706909768) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 119855089664072) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 8707610875103090622472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 97867943788586) (lf 16846250203) (lf 16846250203))) (node (node (lf 44531361882121) (lf 8265105194513416765456) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405189058262794264) (lf 105012756086796) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1990851) (lf 76969035464716) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 882803388868755506) (lf 3178773) (lf 3178773))) (node (node (lf 10330320810210796666888) (lf 963883575726948380) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6107521035) (lf 107758515421232) (lf 6107521035) (lf 6107521035)) (node (lf 7315742763) (lf 93468420816916) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 1062958370958999622) (lf 3211591) (lf 3211591))) (node (node (lf 30239724216359) (lf 13825065018) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1062972121162809418) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 13288128548) (lf 16443662515) (lf 16443662515)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 981874338628845584) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 119860592590926) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132995624981) (lf 16376127604) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547861) (lf 882796790993518630) (lf 16443547861) (lf 16443547861))) (node (node (lf 92368171745412) (lf 6420223621556246741008) (lf 92368171745412) (lf 92368171745412)) (node (lf 1369155862660497448) (lf 8265123247394833252438) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709890978005) (lf 101164197019656) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 1062947375842476080) (lf 2105591) (lf 2105591))) (node (node (lf 5570256915) (lf 1080956277062172696) (lf 5570256915) (lf 5570256915)) (node (lf 1614019) (lf 882810540257738772) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 1062926485121531916) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178789) (lf 111063023042616) (lf 3178789) (lf 3178789))) (node (node (lf 10478164980977407000588) (lf 131952670539816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7315529797) (lf 1062954527366152242) (lf 7315529797) (lf 7315529797)) (node (lf 1957999) (lf 1062930883168305172) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 15838576720) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 131956025983066) (lf 57728186064937) (lf 57728186064937)) (node (lf 1098999269653364932) (lf 9002641686692668473352) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 107763280150566) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 9664266256) (lf 13624500363) (lf 13624500363)) (node (lf 2007225) (lf 1564767) (lf 2007225) (lf 2007225)) (node (lf 12986944728738600452128) (lf 111059801817096) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034785) (lf 1062957271447273520) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046451145187346) (lf 117653516124184) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 98531217821735768226848834) (lf 105015708942372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 9002902897670079692812) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 891820483728162884) (lf 3211569) (lf 3211569))) (node (node (lf 1269903) (lf 100067235512366) (lf 1269903) (lf 1269903)) (node (lf 131405532717199) (lf 122608700489796) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 1062940778772611108) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 134155988795496) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 963886874261880904) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1794139) (lf 74770012209160) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 127554489745446) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745239183) (lf 79173159288848) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 945860934235734024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 14093533232) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 14227767324) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 105014769352746) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803301) (lf 747678904554389524) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 120959433146436) (lf 3440955) (lf 3440955))) (node (node (lf 319523) (lf 12214403126) (lf 319523) (lf 319523)) (node (lf 62127843434513) (lf 1062958376529264710) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 891813885987192868) (lf 140753663541484) (lf 140753663541484)) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 963883580894396494) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 136347764326472) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810525) (lf 828737101985349640) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 9002893906963499352106) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907356971112272592904) (lf 8265123208911926280208) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622825) (lf 891817738975625228) (lf 16711622825) (lf 16711622825)) (node (lf 7315726437) (lf 76971182948364) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 11946033202) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 119855089664028) (lf 1269787) (lf 1269787)) (node (lf 1053962173398212802) (lf 115461539381296) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 1044916484390125588) (lf 15906726091) (lf 15906726091)) (node (lf 3457357) (lf 134153707094086) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 16107044922) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 127550328799295) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1044946171204288548) (lf 16846315699) (lf 16846315699)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 1597464) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 13825441870) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327672045637) (lf 1062977062656868447) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 11140464678) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885787659) (lf 7600815242275805528080) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 1080981566635507798) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15034196180) (lf 107761266884616) (lf 15034196180) (lf 15034196180)) (node (lf 2056431) (lf 101160438923312) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 100060390408216) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 945860935041040404) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 828739302619283468) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 12348686392) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 954855485617012776) (lf 778273) (lf 778273)) (node (lf 7315529741) (lf 12348547128) (lf 7315529741) (lf 7315529741)) (node (lf 7449927727) (lf 127553281785876) (lf 7449927727) (lf 7449927727)) (node (lf 3539291) (lf 1098999263142838352) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 11678277678) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 136354475212896) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098999269653250196) (lf 6567707497755597504520) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 108862791794726) (lf 2039929) (lf 2039929))) (node (node (lf 1946296333) (lf 119856431841296) (lf 1946296333) (lf 1946296333)) (node (lf 1499191) (lf 666607515869544456) (lf 1499191) (lf 1499191)) (node (lf 141302345474209) (lf 1044909887320621064) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248952545) (lf 1044943972181000240) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295408787) (lf 1008926169741606936) (lf 14295408787) (lf 14295408787)) (node (lf 118211393151111) (lf 115461539381284) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500754985) (lf 8707773006888699510796) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195187) (lf 8707755023276515573828) (lf 3195187) (lf 3195187))) (node (node (lf 1564815) (lf 11677532206) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 1044942878508122180) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084186161) (lf 97859890708516) (lf 70926084186161) (lf 70926084186161)) (lf 3309929))) (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 116556554731592) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439179) (lf 74772159692808) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 801734195516145706) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11745222791) (lf 8265069165716397735952) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 990896930509520904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 7231790286609372577804) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 15570108464) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 16643981340) (lf 14429905047) (lf 14429905047)) (node (lf 12101424440460528091144) (lf 909832139498405930) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1117024664621465828) (lf 1062930883167944724) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 8560280149878373056580) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 123157516910646) (lf 1400995) (lf 1400995)) (node (lf 7584096337) (lf 945866985240674378) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 1062950674377408548) (lf 8255348851) (lf 8255348851)) (lf 3408249))) (node (node (node (lf 40133315338245) (lf 1008926176385433690) (lf 40133315338245) (lf 40133315338245)) (node (lf 96218744414351) (lf 8855401038958056620110) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389369947) (lf 9127198728) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025498824900700) (lf 1044928579018293290) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 82209907429036952849055752) (lf 8855446040869469945872) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11585104751532957909018) (lf 945860934504169484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 747674507178983436) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 134152364916786) (lf 3522841) (lf 3522841))) (node (node (lf 6107144219) (lf 783718698971414568) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 120959097602096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 828743700665794580) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 1062960569982255178) (lf 3457359) (lf 3457359))) (node (node (lf 127005338443943) (lf 131948912115770) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092925651) (lf 14094426194) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867123) (lf 127550328799268) (lf 68727597867123) (lf 68727597867123)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 1597468) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 136353669906516) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785989) (lf 630578717038575624) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 801731998506172454) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 756683910557270032) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 9150666044325327929434) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 9002893888271801679880) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1098979471933243440) (lf 1958111) (lf 1958111))) (node (node (lf 12013756563) (lf 13825064984) (lf 12013756563) (lf 12013756563)) (node (lf 125358554259650) (lf 990896931314827284) (lf 125358554259650) (lf 125358554259650)) (node (lf 6912794663) (lf 107761535320076) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 115461069619256) (lf 3227943) (lf 3227943))) (node (node (lf 188431) (lf 92367298822184) (lf 188431) (lf 188431)) (node (lf 7315628045) (lf 990896933730746424) (lf 7315628045) (lf 7315628045)) (node (lf 16175194319) (lf 9003074038853966594068) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 120960372670546) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 16644014200) (lf 127555698237606) (lf 127555698237606)) (node (lf 135804116164807) (lf 7453151213295266594824) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 8707773021182350671910) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79174300680324) (lf 9664692240) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407757334) (lf 860280996443275272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 140752589668512) (lf 9002956938666584981512) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 1044946171204288560) (lf 3219847) (lf 3219847))) (node (node (lf 1677910035) (lf 11274616860) (lf 1677910035) (lf 1677910035)) (node (lf 1035945575395639430) (lf 120959097602084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500509225) (lf 1044912086343876620) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408183) (lf 8707773037675025088580) (lf 3408183) (lf 3408183))) (node (node (lf 2214830097) (lf 123156980039726) (lf 2214830097) (lf 2214830097)) (node (lf 6510223439) (lf 1098986074036666436) (lf 6510223439) (lf 6510223439)) (node (lf 111225344864161882050265136) (lf 5369102372) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3375473))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (node (lf 1941675) (lf 117656066375752) (lf 1941675) (lf 1941675)) (node (lf 121510733373595) (lf 1098953083654012936) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 11408900138) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 8043735258429244735504) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 1098983321566609416) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 1062977062656868400) (lf 3408145) (lf 3408145))) (node (node (lf 31337759301641) (lf 117653516124188) (lf 31337759301641) (lf 31337759301641)) (node (lf 6107553867) (lf 1062954526829281322) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465768) (lf 8560036929110215540756) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260741) (lf 909835981749305414) (lf 3260741) (lf 3260741))) (node (node (lf 10773348921001831055364) (lf 963870381587365942) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750363153) (lf 14966931530) (lf 53331750363153) (lf 53331750363153)) (node (lf 7718199347) (lf 990899676335603748) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 9663873040) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664260774) (lf 8855419053356566134862) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 1098953083654111240) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 127554758180906) (lf 1056863) (lf 1056863))) (node (node (lf 720655664502898824) (lf 229400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516151) (lf 1044940126306500620) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 747674509326467084) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 107764488110136) (lf 3473693) (lf 3473693))) (node (node (lf 119857170497674) (lf 7896026211044618059816) (lf 119857170497674) (lf 119857170497674)) (node (lf 5436432397) (lf 129749620613168) (lf 5436432397) (lf 5436432397)) (node (lf 1941613) (lf 8560172037099036901396) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 129755928952906) (lf 3162451) (lf 3162451))) (node (node (lf 127005875364007) (lf 14362001480) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 14765514844) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316500) (lf 15838576676) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p31512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c35f86c10f6a1eec2a18547098e132428b85191e12389c036802902120e4c79084571e3e0fc42fd8586a03f1e243fb86eca027404c790838d1e2d404e8188f27203e3f943918c8f06a640b43ae86bf0dae1d6c35e877f2066113c22b90131e3e35e42ec83f100163c5c1c88d19008e02fc06f8dd30456020a819cfe509aa13441ba501f883a105c2088d791e423c7c08c901ea05b13b426a84d10636105c208902d06e93f963918c8f20623c9c2768021014a346401690331dfe0c1c1a9903506363f9480f8f20a06b1c8c64780a51a3200b427687610d921c5c6e9822b03bd40ce0528d190a1640ae7929025872e3c5a7f2c39b070240d2391cfe51e4a142c77f8723204a3c3c05290279a320e4478b50259fca3c942858eff06f23c5a80fc4d509a610242089026a00f08940ef4fe59ba615fc39190310a66143c80f87231e1e029468c8037015e39a42b385330afe40c428781cd012a004427684d5204a1c5436286e9073e3c841908409083e10ac78f8d79021a401c0994723a0623c9c27684d709aa13447f28dd3039a40cc77f850b008a3c9401490391af200ec82387231c4e1464821870f0e2a1af436287a9205640de185856509991c8e8188f271fca135c26a8dd320663bfc0228029208e40dc391502ba0563c3a823c5d90bb63c7c0918ee4a07719bc20d86008e47374c81c8d79007640c47938fe5039a13b40f0870f0d7a1ea439187150d8a135c26a90331dfe0114014850b1e4a133c5ce903b1cd2159c8238f0f0616027426682510a2e099c7848209067e0c841fc9016a08f13b426a84d1205740ac1ba503b9fca374c8198eff0a163c9481c8d790076073427681e10e221afc39784d709a23a6c2da904720760a42823c0452083037c04550399ba640c47938fe509ae13548198eff008a00a408b8ee50bb60424276850b1e4a41040ee81191e3e40e4204832083bb07340ee5041a06e374a811c1cd204540e6186870f0e2a1af4362877f0f9a0fc4300844f0cde3c842158494a06740c479384d509a240e438786bd0efe40cc02080431a3235e41c2839b083a3c3c790901306e940ce81c87170d921d846e9803f060e3f948188f2709da135c26a8029207a35e420e9033063540f608487170d921d8438786bd0efe0c1c8188f2709da045c08c8ee51e3e176c20883ef063610e481e5039a072374a81ec4d5099e0d1419f8f089fcb40f46e980371a323f9412e8e689fcb40f46e980611c4e084c8208f25039e018c7848517009e3a6c1348fe5000541062858dd3007e3bfa81ed03d2082374a822c7d30f7541060308e27039e13b48205043839e13b46e990418426078281ecdd3009e018c784870f0d7a1c6c0308e27039e145c10981ef207a40fe73482691d3540f626884d700c63c2428b80611c4e1c3c35e871b009e073c10981ef2077099c12d5039807e13b481c50318a1240c4792503983be40de1128e9aa06b3c3c0528d18a0670d3c78b50318a1a3bfc817c38f1e2d40ae815841b082a40b679084571e3d40ae3c187cd202618043378f20a05318cc0ab82d283c707340f150279e3e115c20250259ba6408e01b81e2a03f374c80f8d790a163c940128011064210ac1c38f20a03f142c79285650616143479384ed012a00440e6830f172e2e6c01d901f1a32028c73483210812406438787150d7a1b1435d87230dd2094c1c38f21083e403c78f8175021a0142810c5b51d35407e285838b1e491b3e00c801101151b360108011027501460998131001a06f40a0818d0df21bec36786cd0e0a1bbc0d1805102d540762e485c70d45406e20a810d0265406627f81e2a02f18cc0ab8448a02b07040d184b10e0a1fdc3cd5013889e115c78f9011861a176408683f0a01f0734204841f1e3e04340f1900d8266402e38a90098f7a1ba2803c037039a10245cb8b9b030a060c0c08f210852107c7938f1f061a176408681e30e1e1c5435e86c50d761c8c3bf86e90f9a003412883f1026218040a080c70cbe11540d187930fd61c1a802c6470c961a8a801c049064540060a286191fff05ac7fec6431ff71bd43d287de9ff3167c2e74ff78b420a0a049c2ff0286186c15f86430e7a1fdc3ea40918126003c04844bf894612fa7fac3131fe9174e2938237058e01a410345cd8b9a1a442e94ff58af602bc1b94113822a044c0dc4ff38b560eda7f8c30505013fbe25483b68f7f1fdc3df4fed8d7a1d923b7c7c50edd3f861878fe09b63159c2b28db0800f1f8c3914003800e000c2b382509fd71b143c14fe98a2e0cc27f3c6bf0f691d9e2838fe28e731b1439c47378d7e1d9a38ec71d0fca1cda7eec033006200b40158fdd1fc633aa7f2cfdf03dd3f8e18783229fc31434216832684fb0c1413e4fdf8e3a1f943924fdd99d6141c6794fdb8fc61c6a7ecc7a10dc31f143704fd782a205540144fd582a6053c0144fd38b9e140c2e84fd180da081a7e7c74b0fee1f9a7e6c087011200a27e5c6930d2209541404fc98b7616e47954fc79f8e3c041c28f109f8f0e241cd8efa83bf07340ef4fc590ba201414588389f873efc46b8fc194d20f6446548d787a20f541de88d69f7f0f4c1eb83c1148d3ef6032806903713eee02483269f7300d47dc802d0062334a7dcc035186200dc60e4035805e00d401d8c1e9f6f3edc6a4839b1f513ede1ce83991a89) (ReplayFast.packedGroup 6 0x1f94397470d8fc61c3235dc7e30d751dfe3f1877e8d171ff434547b18ff21a2a3d7c7ff0d151eb63fd868a8f571fd434544cd8f5a13323d4c7ab09991c363d484cc8e171ec426647098f5e13320d1c70b03451c1638681a28da71c240d146d18e0a068a02dc6d300b51b1e368805a801b1b1c00646c38d86003235dc6bb00194256025842b064d0bde17e82f685f30bf417c443b893e10ea21ec49f08790ea625083a887e30c341f85093893612c2256c49b095912be24d84ae864b0c3c192506183aa41827ddc30f1f75419e0eb9066a0c70c5483150138626404a3d1c3130f45424627d90229dcb0c4c7724323861e0c8a801c30f20053fde1828ff684ff0c1413f4285860a0a121ddc4a90775423e1898fba88cb12942324321861e0c82193c30f064d0c7e187831e86ef0c4c1bb437186260dc21b7c31306dd0ed625483b4876712a41d943b989520ee2168c30305a10b5618182d485af0c0c16b420783aa081a101c1d5040508260ea8208880f0c54203420183aa080219fc311067d1136253844c8897129c2254449894e1122167c303059d0b4e18182d29f97034c7e5429f83b20a7a12dc1d704b50d061888340867b0c4419e433986220ce219dc31106750dce189837286eb0c4c1ba4405862a1012222c4a70889111e2538446897b128c25e446d894a11b2234c4a508d1119e252846688d7129423544bb894612ea25cc4a3097141f6188907ca02f129c80b5029860640a2846c0490ecd174e0ea85d29fc3012c7f0508b8b421742844c10500ca0812843c169210b1e7c378c7db0de10a0610082070a560a02383c70703451e3e3d2878e8e831f6c3a0508380ca06e2840c5a10b9541fe2ff831b0ec21f3a13dc6a304f606e283ec06d0a620d0283dc0d701a600a218dc3070635364e6c98415082235f26c9cd93083a3d3283cc91d139e0b6c4c24403862a100a83bc305019e3fda83ac5030ab91c0e3ac8702896b126c25a4325808a0c92839c5270ab941c62ce859b09d541be3cf87d98fb61f62836c49b038211fc258506ba0d6242c16f897ca0d70b8416e8914a0d3149c2ac44038be2100a832d0651251100e0918402a0cf0c4c2bd84eaa0cb264416d89daa0c70464202506180c2081a82fc52f0a561a8a14bc1d3052d417614589c2a0b70c5408c8402a0b30c5420147b78f6e1b663cc86d8a0af0b540a9808e8f7f075429382028e531efc3945055818609ca141c3050505414e2798544a0a309fc826c5a90b4a13aa129c1d1012e094a825c353068e3daa6a6cd1902c6337a690d04b209a34841c18d4ca09b412c82683811a49413e1a984f3063541361c3904b9a6e34d41cc8d1aa093412463780e71a05412607480eb1841411e34a868d0cb11d863cc8760a087043401d841520321e0e80581308dd71e6437541e189fe07343c1877f0f7a1f8c38a87cb03c20b842ff4d418a6235021dbc4a301a20eda81ec0cf020540e627d856703a2025c8118251206f001c387503583923c9a819c6490c9e1a8a818c09d04a11cd612a825706e9041e3f187348203041c0d48100a05f0a244504f5d81a203fa6f2cde509fe13ec7ae4de59bc613dc6f242bd85fe0af22fbc5f70eb940b6188806701b60d02812cf4307323e2a810cf43073a34ea809c0a506e1403e3fb87289fe735441088d589fcb126c25981891fa31e7437dc7eb0df53c9e06781049e3f36fc709821118e908160ea82049dcb02941b94d4183aa3f42698cecb07063ae23ddccad1e921eec79c4cad995a0e141c18d40995b3ddc1ce8d30973715dc1b9836f004619942754b97992a32e41c18cac933b05dc22a47bb87160e0c68e47b58952036c7f947a3814a0dd2391cc9519720e74613471b8aee13aa374c7a50f451b5e023811300510c8e02583228d97107408581328d8b13d40f046c184221afe0ef86bd8106196e38885f78fca1b5a2a3c5a10b9d01460288f230a0e3bfc28181f1a05e3c92028c4ed0e46323c3658dd3039a08ac0288e2703e23bfc3b286bd0e3607841a987110d7e1b5c3da865a83e3142c7928723191e014471380530a32374c11581cd20621b2c2a38f0f1e4e13b426b84d303be1c3c35e871b0f5207c481b82b70bb6411c14f8ee480a31c8c6478dd304561b2c2a38f0f09da17dc2858f250aca077c38986c10f760144810858680a31c8c6478dd304561b2c27685f70a163c940ef87150d8a1ba438786bd0efe1aec2a38f0f20623c9c26a838b1a32012412e8e69013a0c8420481cd06162e5c5cd866f1e42107c2158f1f1af21764086900f071601440bb83f08d93113c24a45f78e46323c6e9822b039a1b2c27681e10e46323c77f835320621b2c2a38f0f06163c9c27687170d921d8418d8385081210742fb8d191af201b4023903d027517de3918c8f1ba608ac36584ed0eca1af42fb4765839a1c3c0f045f78e46323c78480550a2e14cc77f83532062374c11581cd0cae1b2c2a38f0f06163c9c27687650f523fa4123899f133a0d842fb84cc8cb7073c28c821f00a607bc041854305163a6a32bc65b0d1e195a365c0311ba5151e7f284d509a2151c183830d1dfe3c7c2858f2506ea115c79083931e2d151e3918c8f09da404c77f850b1ba63c9411590251a3201240ef87190d961e1c78b85b30e46323c1aa84d509a23f941ba844f20623c9c27684d70e22)) (q (ReplayFast.packedGroup 6 0x75413f45ef8d6615542e545eb8bde17aa8d2c9d7139e0f7c45351a38cc219d2890c02920f644828d0c03b03b5467e05b81bf031946762869002a3373fc4141825703ee13aa8ccc1c92219465e25f81a91fdd46562b8858ca32706b42365101819244028c8c68f0d36172a8c7c619028a10f28a0c1c7018a450425a518d810a462e32d81dea2771aac89d51898d6a19528c3c0cb019a00a28c2c0b502e606328c1c1750cc20bda8c0c1c707be12d28bfc621029a0afa8bec485031945ee0a28619087545e63a0874ea2ef12343f951758e9a1ec28b9c7190e1545c676f8ccd044638128b7c2271b8945b6280831aa0cb419433b4c6f98de45b46ea82231d3945b6118822b1b7131be6378c91044a31428b5c75521251e9e25a91650e8f1d1c3d351699faa00a414d82d2a2cf3f5c22546d78146075c36b412185be04824cec6611339459616f81430c360afa8a9c7d502ea19848a9490782ae1132239c473120d458e0e2816aa2c3186432041218286455a08ec121023a06e28afc3fd092525be240848308e225ba8aec045011d456e1fa8444a2b30fd42194fb79f6e3d3a4b6c481090611f44b651578d5e438e0e290e28f2701ec3c951558b56036c1dc5131829a44c28a9c74b05f1443e1df83d907a223022b0c1bf0d5202dc887455f8abe133c2b0515181ae07f4141514f87ea112282ac49b028a415425a416582ea0bf40df914f030e038407286d30de205928a7c6fd0df21bc436880e302c944ce2d59132a29b01ec0b5514b83820f5c87751498cbe19d22e0c28b0b81451e893818a92e312042468970a28b010c0455143829e0b3a8a0c3a7227f1ddc3d0513d82ae112a89dd09320ca19ca4e4c0c50186272283fc6ab20fd44e683d8282a26f1a542345135862a0c4c233513381b60a0a898c621057943968728774a25f05ec0dc512d8d1a1a44235912b835e3fba894c7030319449e38087528fe705d433087f30319449637886d2a2471c0c339512184aa3fc288fc2fd0e961b4417b813d052a0b4a88ec1af08d544660f9827f04fa1a6c88c511b83e60a0c88cc1b305a9428606d90a0a22f09842a35115a0ca424a889c1af020941b6022832082db0704096816d20d9444637d818c9a6334c475240f381e60e9a86ed0dd0635443e2c29042a21b1adc25f4739828204fc14b87390d85442e12490ec8f27050c0b547738f261dca884c4b502db42140b65107870a3aba882c62b0d45440e1af91018b320e9a2f5c5eb0d4543fe7f38710a1fb1ba425a50fb8af2096a87cc6bb21ef1c3c0f150438186165482150a582ea0632079d0a501e543d63cf90f38ed60d62878c1bf219643be24286ab096543b60ba866105f143ae2868326a1d31db43d050e783e60b540d98ff6a1cb1e2c21e40f580f603d2871c4b5210a05aa870c0490641437e03881e50481437638c8762a1b7198c1af8454a1b3022405e8100a1af3f5416a50d581920ea2869c263020143462c584eaa19f02f405d8028a19b11b423583f5092d432e0ba848503821e7437d80b70319432602380bea18f033408250b78b0a1aa424681770cbe0d7c33a90b708a91fce33a87038e061fca076c21101d9431612d8264a187092413250c180c2081283fd07f096542fe2938204a17b142c18f50bb8b3e03442e88fd3213e0ee285cc531067d03fe0d780fea16f1d5c3f850b5825a062a3cbc69b089519f637b87968b8b0be41248ff08b7f171433e85bea167033c7f850b1819e428a857c38f1a0942b60c68fd1096542ae0e484bea1530cac1ac50a78dd21f1a852c7710db9428e2d08ff0a14316ac7f8509f8a4a157284ec507063d426e37086fe8ebf3fac3af5099870a376a84bc7cd0f6141fe33a90658f9a1e72384c7610e11415e3d5879aa0ab1b443cd505180ba017c0dc504f83461eba821c0f30b8240ee37287c8a063167c1dc502f89fa41fa80cc65f0f8940566dd84fd1b91401e3558fe9890a424a7f2c0d304f92e6e2d0827e933b0be43aac7550f4d1d9627e876484f70c1413d47ff8a1216323fec49b20290a060ea82808ff70c0c82b47f9860a41423fbc1c11fc91b0601886c089631abc25847f589ee40ea049c2df01251fae019904e8fd30c0482a47e5a0d641923f1c28d205d1f6e0e690428fa715a4818473586261cd23e2c49d13391e961848fe88f3300ec80c46c5839a1b123cac31317351b2e01e86ca8eb313d480341db839a076a127c1d1049d09460e882508967126c259432f86120cba199c30906650afe17f82be83db073c0f641ef839e07ba0f5c1cf03d509ce180827284eb0c0413a429983a60a621f7c30d07dd0cc6184833087d70c341f543f3861a0fca1f6c30d07d9114e24e845288ab127422a43a789420e9a382c7590e091d563ac87548e8f1d643a346f78eb21bda372c7590dc9068e3d281a280b71e9402d47018f4a1c023bcc7a50ef11d5e3d287948dc71e9437146f58f4a1bd238cc7570e3100363cc800c8db71e6436d47858f321e12363c7c50d8d1f0e3e287c28eef1f143bb476d8f8a1db2395c7c50e551e2e3ed878a8ed71f6c3b547cd8fd61fa23c9c7eb0f251d363f5874c8f571fdc3d546d18fee1b423c8c7f70f211e263fb87888ee31fdc3b8474b8fee1d2a39ec7f70e791ef63de87cc8e931ef43a4477d8fa61df2398c7d30e611dee3f2877a8e5f) (ReplayFast.packedGroup 6 0x47d45d28517235a08d41058b65172216d431f81dd21fe150201ec32f007a481c6028581168a00fc39b8add235a08d41058ba303be18fc3b1c7111fce470239bc03f068a145c2ed81d3060e015411592190ec63fb4386831b0662105c20883a306c2304c5fe8be308ae47ba2c0cc051676176c18183050b02082c1158201040646b439b801909b2159c12d8abe807b0cbc8fa803d17962d0c5c6803f23aa16c45fd820b08222d3c0ef4765814a02fa01ec30723ea00f45998b85179e073401f91d50b622f1410585d90822077c38787170e2a1d843de87eb0c022cfc2c1870c807b0d1459691d50b62082c01e8b4517fa00fc2088709a1ba077a01ec5b1041647541a28517060e0c0c1828581166e176420887650412136426d829f0042045c12d8b05164e00f40e885670e120c6a3b2c345060e0c0c182804f0032006c030829f157a13843f5825b0eb62c9c0e892128b630c0c18282010406006c9044581807e07341a28517060e077c3b287170e221d847f3831b2382150c2fc85810e190cbe8fa8303060a2b5c5908b55165a0cbc00d8061053e136c2f38203177e2f4456f8b471836082c01985b0865f2cb41818305040208241058511065e2cc45dd81dd0ebb1c447f3854307d316d45b2432f86060c1410484db053e045c100820b23aa47d43ae832f16662f141f48b108ebb2d145fe8b2307d300fc362841321b90cbe18183050412136c14f81170042144426c8201041647541978b37160a104c01e831b0eba3f9c2a185b516510cbe18381cd007e1b1438787170e2203cc7f687611fce0e0c18d8543159616041b9921d0e1a0e8c1f4832e965b47d4181830517062e145968b8f007e2dac100820b0d8a082c28b87111fce150c2da8b6096d700fc0308ac1045616c25aacb55177e0aa45c14b55a3ea0d145c282a917a12c865db8bcb168630645c6803f23aa0aac5fd8b210826078c5a7c7170ec20c6c1a18bf095af2b5c6024b358146096a56bd21b166a2ec4604803f167e47d41c18acb242e2b5c2b38abf235a2d3c2da8b55068a082c90781e295af0e0c56587370baa177c56b4acb807e2cfc8fa8acb178246b41a2820b16d52b5e1818305243a082c1008203235a006426c8acf06ea115c1cc8ad6a43b00fc8fa8303060a48845648acf068a077c38b876106360e641ce840915ae487455a5221807e2cfc8fa8303060a018410484d903be1c447f392210b6a2dbc1cc839d16ee478457352218a861ea61a28bc68e6f0e0c01f8307167e074c3d4870b0e6e1c6490f820b0d89487e8fa8303060a080410191ad009e006426c8ac915960dcc1a283a30f492cfe8fa8303060a144428b820900c22b2259ad21b23ea0c0c1828b31157a2ccc5a38b45068a46b4030851704162ca410485b509b6150c3d98b3f07062cd259fc30703a6485c5938567167e1c3290dc1d323ea0c0c182921b041608ac100820316622ccc5a38b45009e006426c84db0a220c1c1a9825b164e159c1c18b3506e60e8c3d287370f522cfe2ef8b3f166d486e903921b16752cfe181830507320e7459f8ae30842487622b80a5080a0dd400d84d9041103ce019838f073a0e0c079521ba4362ec23b1c0310ec5486e0188c090b630e3c1ce83830d8a03ce28b834d00aa1c3c38b87111fda1b647f387a5010a020c2a181c3018a16d42d880f2a43300c438786c4a42f0c148fec57b015e096a5b5c1df0e222dac7f385b50a851d8e8fe8762a42b47ec1f752138a2e0c2490b409d969647d404e84ed0a0e143428583050606133c101820b04120184268801904b6134c00d829f2426013c6028bc7060a096c5ac8b3b069a00c460781d10a2e0c2490a86c50e1e485e7f6870d0f4a15a42b383a306e62f8a90ac5db1711484e56f8add15922b6455e8abf1582159c1848517039a176c38692118e1e0772907d0ff0a8548362b3870c813b02748d98ad2813b02745a551fd8e321b1204ec07123ea0c0c182832320063f8c0078011002600ac10082090416136426d852704b60a7c04e8c05178e2cec58d8b5917120c2402a81cd09ea025c08591fca41708ac362520989b60a7a903d1f5178d481601886c4a40713fc0ef51ff8d260c0c34e91fea403128406481a2a3ff0bc43068650a38b042c8e24aff8e1e1c5c35d86eb016a04ca04ec30504b62bfc5778ab515c602741a6805506e61b141d1870f1fda1e928fed1f903bd47ee3c2871695e3177c386409d95fe2b845778ae915e22ad45718ae50612074c0858055013a1b148fcc00d0e2d443e88788d7148e0f0c46451f7853e0ad28fac303060a47ce298806d041147c65cc8c0f0c7e30128f7c303060a0dbc1b884d923db006410451eb8ade1e8a8f4c5070645479e04591e5803202fa8f1d0dd03c5478622b87a2a3bf018c19f51d78a1a475a8eec303060a476e4d782df122547662f28610a3af10a47dd51d58606474e09185f1053d47462b7858ca39f141c7dd51cd8df2063a822c0b32185161e8228586a397115c24a51c994760b7c4ec51c7830a04ca8e2c13120161b12192c50d0649470e01d81312016077a8e0c3450a2e414a8dfc525067d46f62ef811107dd46ee349869d0ca946e60f191b78bfe46d63de8714a36701147f151b18bb617fa8d7c6930d3a19428d6c303060a46ae03082008b8316542e051a985fa19843d551a783ae))) (q (q (ReplayFast.packedGroup 6 0xfa42ff85d908f32fa41c7826317f90fa62fa91d5052a0c0c16f89cd13a605d421a846f031a1be43a582f72306175c30043a797620a9c12183a716362e648ea82a5007e303c5578bf70137026c0ef43a7807a0834584803d041a0e9c5c082a516c50e9e01e820d007e47540f1836596de2aac04dc5d9082a0434186803d039e0bec38787170e2a1dfc37587bd07de0fc480d81310bfe180430c81450cbe11ec0bb81bd0d4e190c80087df00a61d5c0d186bb01361152155c05302c60202151c23d0ab9090e01e8213048600fc1b282ab05461b143888fe7007a14642998abf069e2faa1b2cb1b048600fc183803d0a32084c8ea81cf0d8a1c3c38b87150dd61d843de83a7083a1fac5fb877f021a176480d81310e1a0fbc1f885ff0c0206f40a283650cbe11e43e2863f0cfa05aa1d3c03f007a084c36291d517ee1c5c3b0841306360d3c1548bf4848700f410981dd15da1c3c38987111fb61cc47f38243158a16045dd83e9007a14641098541074e0aa45df4581808216045a8859116ca00f428c821304d207bc148804f208116465b285bb1759090e3878fdb15da00f428c821300a607bc1218bbb0b022d441348b648b030c142b88b34848700f4109851900e21c447f3824307d21502121c533007a079418183a7177e0a94121906b17210e9e31f82a117210d8628b85b306c10cce28b833286c30d242a1433386920cbe2dd8542813b145c2a140858516244a01ecb4b06060c1404e803d0f7e08e41b0808517620cbc01f803315790cbe19782b3168d0cbe2808303060a1efc10581df0e2e1d841978303060a1efc11c8ad2865f47d41998303060a149c104801b001e0cbc18d4363939e0b7c503414789c2096a042c14717620c0c18287bf0472149c1048019009e003c10591f516762c6c042816315a5021601f850103be1c5c36c8ad3010a020406f80be86c3051c18183050a4e082400c804f001e1efc105823923ea0d841b184fd074e2ccc55e8b05068e00cc0b1841d0b0217dc18d43a7874e2b4c0b18b1a8ad318dc2ff43a789fa00fc0ef87170db21bac1d380df01022ae420e81310216043456091d5159d0e9e27e803f03be1c5c36c8ad3017e02121b1cb31158a2d9458784ff0062058c0ef87170db2020406f80e5017e2bb21b0cbb109fa0c0c18285270412006c00c804f001e1efc105823923ea0cbc1b080bf01be2b4c199803306c50d8627e836116662ca455e8ae300660d1c0728363863617dc041436189fa00fc0ef87170ec20c6c5698333868e2f1a042c08501020d1c5b480e515dd0cbe204813a828f0c0c18287bf046e2e6201ec09d007a051c27a84f31661051e5db8501168500f66028b4b013a2cec01e91f50d260c0c34e8305028e18dc19786530a120d841998ba50fd21ea41a684d9158a0184104433386c247d41818305007e077c39b87111fce0d8c03883330a22091c1014363a3ea0c0c1828b3f1592150403085af164208221b0c20b045208ac8d68ac2865f2d2c31b91f506060c1419782ef040614441b0833304562b4a199c03f06650d861828b4b06060bbc10184cf065e02748fa8ba5158a08ac1a687e88667077c39b871115923f9c1a99052828f2d2c04e8b3b039a051c1b18307007e15a40ef870f0e2e1c447f686d90ec23f9c2d883530fd6102420e8411166e2d5482985430bf21c342c88b1100aa1604198833301060f041b080c522f60e9c3bb878c96232d2c8fa82ad16212d568fa8303060a2d5259bd1f506060c1459b8b558a22145c1048b11169f003c00d813a966f0d4c2fa8abfa3e2414a2d8c03d167600fc2b481df0e223f9c8fa8303060a2cfc5698061065e082426784d90b6216bc2c645b18a82150c31f8345172515a601f8307039a0c0c182820b0456080410191ad0b622cfc00c84d91582096c2ed8abf03c61c3c7f6870d0ad2487a3d4d1f5174a145c0ee858d0e2216bc7f38540828f2d2c04e8147176247d43d441479696027459d803d028e102459b8b45807e478a59bc09d16962efc28487e9041608ac8d68ac48fd32d2c8fa809d174a145c0e6857f06060c140ee870f0e2e1c440038fed0db23f9c2a285430b5e1ab42c684d90ade15c41048ba916a2013c03087d306622b142ca83a500621704041414796962cec3f4814715971ee438c81dc8fd30c0c1058229045646b41788ac2828f051c1b1478f82221aea3b1c5090c2213842c64363813a2ec20a3cb4b013a2cec01e91f5007e077c38b87610636051c5e8836305662c421b1c509082647645e241479696027459d803f007a077c38b876106361c3c7f68307039a0c0c18285170e6e150c2d787e908261d8c16c8147009e2cb20a3c6ad06620ccc2c983c10c3245843ef878f0ef210ec0cf8147074e0d8c00647638b5e2d2c04e803d06060c1459387628fd32d2c04e803d16761cdc28b803f03be1c5c36c870f1fda15fc3f48b1b0b5e0c0c1828acb00c22cb61048b27899e2c8626c858c95972b2c56f47e98d5a01542c0808306620ccc0e183cf0b2617048ee814522c21ca67fd81688b830a2c2e087290fd12b7614589ba95af15bc7724acb8a120c0c18282b10c22136c3b1c20304120184123475d8a12184239bc03f0ec6077a2c0c05501090cbe11a91ac807b0cbc8fa803d174a2edc5988bbb0a2e1604562834d045600c43ae81de8b03) (ReplayFast.packedGroup 6 0x17fc337863f188a30e41508c370d921322039c4d100560044007871f00e631642ec810d04e617dc1f8844f06ea30942288495185509ce66285d9021a424438787150efe1ef41f887f5089e125466040738bb2043426884ed0eee19f4039822b03be1c3c38b877f0dd60fc480d844f030a0dd424a8fa907163dea039c5d9021a134427684cf061a37fc13981d300e61bac3c2901b0fd2015405a800c84e70e5c6e5415b8a2e0d3402a833080e701cc373877f0f5101ce3e785d90bfe18e431f8dff0c0219ac086830d203604c40c0815b0f4a3fac6e6873b03a60a5c14c80730a6e160c26640738e4201cc28c805303de1334133856704b636d2039c7330e4e0afc39f87430e9a1cac17c8567012e133412886c30a2614d40638073052609ca33ec4ed0d9619f410f8233041625143f58906928b133c10389078542368a3f5c2c118dd1fa61f78439067e379a33ec4cf09da1b2c2ec810d0fd21f2c3e7877f0dd60fbc09884390cfa058c19f834d0542373a3f4c4ed0bb217fc31f82a100a11ea62ec810d0f4b0fc422783751bfe1e361c58dea8d97043418681cd04561b2c0ef47778bb20434678822b03be1c3c38b87150efe1bac3de83f120361804227847b0eed1e0e16082068eef12546a2471f8e3e352a39bc517069a151238fcfb1072e3e4238ec34d0f491b2e38b86eb02622bfc03a867d932e19b615082468bf3365c7d7810d0bb23eb46fe81cd0bee1e641f88715089e1ef43fa84951f4d17de0e687870baf1c643cc45918f0642422a0c633120d147601b803118450d9638a81da85e707bc14887310e3d07ae10681de839f115c831413397622cec04d8133056a2be412e81cf161607ac58341cf84ba2e2401f803d17320ae4107810b007a07b401e836516b104ce59d8bb10266102404d851d15d22b842a08501007e00f417981cf16010bce2ed810b0a0200fc01e857f04be078c5728ae70e1e1c5c38a82f3041a041c37587bd238a0a6436586010bfe06f435391768a3b2cec5d881330136098c28e8b23071e2c5228ec2af08122e2428e8c1b071e2fd228ecc090a0200fc01e81cf83c6176c0858307039e1c3c38b8715020e1bac3de86cb0c02160c386851905e61472099c1331761160627f85db03be131614b82a3820e1c3a0f6c2a30e1e077c26284c1052e1c740f642a39fb6041c15141339676026c0998af88a830abc58141338266150420c8b1a8a8304cc58d8bff083a1604280803f0b22077c3878007007a073c5b982690fa615048e58bda8b2300f4106820f17020abc5b141eb8a0200fc01e82af04c6078c5868b2316121c3c15c820f0ace09a40038fdb03d609422c0c25d16b104ce12e8133160e0974280803f04c6078c5af870f0efe0e0c1cc8b570b022d6a28ec5db052e0a6430085ff05720aec876866d0c860bee3ec874e82672e242c88501007e0c1c01e81cf05f6042c28e82130a3247140ef870f0e2e1c5408386eb0ec21ef4099831b037a0d3c5fa85db0c0217fc3868299091a1a9c2b387f28a3b164417d851d1832042c2c88501007e00f418281e30e2e1c4c13186eb0ec21cc460d8b81056a04c418d820d04d2272c4bc858504760a4403d8ade8a3b140401f803d039e1e64179c5db02161c3c38b8715020e1bac3de829705321b2c09886010bfe0ae415d82f3037a1234353818d0c861f6437e42fb8a0200fc183803d039e0bec1828aa9164a176c13181e316462c2438a87190ace09a43de870b136a180428e851b05e60bd44a283990cda1eac8e645918b220e0c2eb45918b22098c5f1838f17a516462c885d784c62e3c01e8303060a2df413489b1055e0ae45d145918b222c2c2d8870f0efe0e6458f8495089e115c58b84c9822213222d8c501007e078a2c8c501007e0abc0f1870f0efe0e642c0803d06060c145c58b9f057226c41348b768b031254227845717ee04345c484c98bbe0fc21f4d2010f5d0d961348b7284df00f417d826f04e2413a155c6d10df20632151c1ed09920a5a04dc09b1675090e7ed81ee8137026c2808bb08137475401e830304860a9c5d8803f05560a8c57b8ae1021a104c04d8b030bce0a9414f8aeb0026006c10781df0e2e1bac098816301162ad204dcbb1054e090c15582a315c2475457b8413021a2a9c01f85d906ca077c04d87170e2a1bac3de8131026617fc0de83e886cb00f41068ae68547475401e8b1b05462fec1b28581041a2dea2c0c413021a2ac401f81df01361c5c375813102c6139c56c4365a3aa2fec209810d007e00f41818c190bce0a9414f8ba10026006c10781df0e2e1bac098816301162b62151c2a30c6e0d941818479053e179c6074365807e4754181841d06ca077c38a87bd0bfe175423c829e86cb00fc01e81cf041a083c1b2879885470a8401e81e5060611e414f84db09a60a8c273c04123cd11e60098021017d0e9e10881de83d700240f542ab854e2c6c01e83a7041e037c5d8803f054e077c38b87150dd61b643de82ab15f211e4273454188262fda273c2a917ea0e3c1318c1a88f3475420e8479159e04342ec901b026217fc0b083e888f3107423c85d50bfe18dc2734479883a0c0c14f810908f2150409844e7808210748ea81d906061f9404384790a8204c4084810d053e2fa42738379005202945eb4541883a05842a04479a3aa406c23c4541a3aa)) (q (ReplayFast.packedGroup 6 0x1e863d087c30b792cc61c7839719d52c960a290e29647018c19e4b218bb6042c14c4b1f821624022c8c0370b212c5e8d39120962b41348cd4b11838a4422587c1c520a92c3614590428bfb13dc2fe40f389f203ca585c3cd228117062ca85c0961307048be479383861e4a2b0c3db0ac12b0e2908ac2960f00ec0ef436189de0d82582c30124012c0e0649102960305e486d44b1893612c257fc6af01252af60a98abc8a3b00fc28e47d3838243ba0e8c1d10fa52bde068903095df39dc1348e4495db06940d7810295d70d246f34ae998de08841178c5a95cf115c1ba4ae58c6644f2571c5210a461a8a570c50723650af630d82bc95bf028c04f8ff095b31ac42c2906522952b4634d86970be641c2567c4dd09aa155a564c06b06752b16562835106963cc2562cca50686325a561c56b0a0613aa560c52906792afe03381b891ef0f441ea83d311ed2af60fc82d4957708b4119916e957328441e48a02956b2ad455bcab701ce03ac6854ab7985203a463b4ab59d8a2aa665980e51a752a9e55a8aa720960d345544aa7956a2a9c64a834919352ad655b904b156a2aa255bcaa719252ad682583551e5d2ac617582ef04052aa65548f46955714640f74aa986aa0d2c79a4aa7954e32dc1a28ca2954f0d3c1a18ca89547462c04049cb895203440dc49b588fe36524d8c5a309d525e634b8fee928b02b422f83749277129489749398392040a483c60d0cad17160b781af0b89240e0e0818a831b07040c649018bb60a5a3fac1850fdb00ec80681de8fd713d42a147e98f121f523ccc1cd0f3240dc3e947cf878226823d4c00f064d1cfe805873e8f4b14fc2ff4785882a17fa3c1c9ab078a268a3bbc4f5044a0c74197475782160a5a3a1d1b503bd1cfe01d81308e1300fc384473b80a64632399c50b20050cbe27a8225065d1cae2b2870c8e4f0744277920c8e4311c455145fd8cde17f2360c0530d811c7e01b87588d930e94364471d8dda05aa385d12502cd1b9e030808e8db313d481146c980b2147c19846c7838a1b0e35790930d1741bc3214639894e12a40c1461d8a1642522fcc4e1080d175e25184a5092511d616982d5053a07ec27540ff81fe11d449b8485127111d623a847b1275165e2598517a14e170a239c119080d115625284a905ef15bc1b7418380c60cea0adc1d5047d043e03690b881ff24042398902818f1acc32c4057834a03fa006c639018e056c28b810f001a1764204804500224244387877f07e2113c1ba838b195d0036015810f02b613fc28b84090bf207342ec8045061a1e643ed870f0e2e1c543bf86eb0f7a0fc41f7901b0c0217fc24e8145030606040c286a70cbe186433a87ed0fe21e2c3ab843d08aa0264006805715a2068a129c05903dd07a62ad855d0b3e40ca0a5c5270f05043e0258045021d031e022804b018e043e0868c42818f145c0ad80c70bb21024022804b0056003c0878c31187e073427f809921ee13642b1830d0efe1c3435d83ef08720cb4361410f82b6145c022810f029618e42eb863909fe0114087814b0ac61764204802b061a1e1c38583ef03d20cb457f879883d3003c26c8439067e0114652414b839a074462e85711899043e022810f039a3162087c4f70ac61764186810f0e1a00ac06384d90bb21024022800f061a1dfc1f78439067e07a40a586ba83d3026462a80b50d91052e196838b1941043e38787990c71031e31c814b052a00ac0258045081215ec2b785630bb20c340e684ff018e078c086810f0e1e1c5455d8ab7188e30cc003870d0f7a40e412986010bfe165c33086a70c2e1ec43a682f6829701140258639018e04440868c36818f102427f800f005601142ec856f0af6078c38a87bd0bfe180435381cd0ac60c34387870d0efe13641f883ef093a10e432f833f0db231a430e81cd012e40e435d83010b2e052c06381e9065a1b1c34546d998d632ac04b832d0d751b2e292833c8d93403484846c3867e30f228bc5170bf301140258c428a2f056c31c802b039a145c2fc8045030a33022fcc1cd0f3210542ec810d0bf119f62b783728c73011462c45f98e1e1dfc36483f08a6f07343cc453589b2081228bd01b20121c543cc45138af60dd21d1c4ef06c20c7687f81de82b70114663407380920114025802b0022003c286850b063a141c039815b082a331c00780110056056c20a8d4b001e0044015815b082a0e8c7004451846237221d1c00f002200ac0ad83a3082a3ec21d1c00f002200ac0ad84151f5e08ac27681df0e261cc420a83970746134476685b50522099c86243f387163e021d1c0e501ce3b320adcd97188613442678cdf08a2056c1cb8d8882b7367c6ab8d870bb208ac139837506e61c3c38b844f07463fb43bf86d902b6360c19f84391b1e0fcc1aa80e70016020a228c38b1b3109ce115920480e7134c26884ed099e00ac0098011001e0c341f385f900e609cc2288ce119a6338c0e685d924161c3c7f6877f0a6a336c2b2870d0a2e336419f84390a26335480b829e8a6b0dd41b9844f07460fac0ad8439067e3362228c4511b31144e11585d902224854902445189a213b42678d55072e364422884cd87163612228c5d90456077c387877f1fda0dd41b9844f07460fc41f5800b08720cfc38e8d8084e713b46238c31189230742ec90910e1e1c543bf87bd0c02) (q (ReplayFast.packedGroup 6 0x3d0c1a98f8ca487058c6c45241a4763f8a91fc505225d48f6283912ea477004486241698d6205a291cca35038a249a91bc52906712d560d38b54a283133c8a04fc78482091c17492169a433f1c6905235a33204042cf859b1dca17348469233a42248ba918d0251f1d48be7c78f7307063d0a89fc9291226247c47f89230d5e44fa4efc1450286277a8b3d0f322cd45f60d3917ca45b24940de8952a427179c909522b928643544a6522983ae0992913cf731e860e047c54bcb9f7e2f2a912c503225d488e35086970d3e1a44571912f228313442d649f982ee05d44fc44dd89ba4502910ca07145228547ec89daa42f1a8434b869f0d22485a7b8c57306e53d5e7b883471ead487e050809f037148760258427064d486e033833ca43314fc4c75217a0be082289fc1c1227d444e0d29112a42b15cc7725213a1d210ca908d06b14220ef4501520d90ae0efc426520b929e0c644a55209874a27ea903c2df2059481660c883ca01b14cc8065201825a122c3558168a2eb069c8ba501f9f9e468a6a1c47f203d2c262428d4316111ca63948642a05b1a9c0de812d0bf640b23fbc4830fed47d640b82df107d47c634d8abd2052055c56090e9089947be6f9820d1c8144fe1e2832b227e12d28f1c5210ab544fe89f90d4a3bb007419e51cd81920f147ec51cb83aa08f28e2c3ff0be547060e383cd096946d61118c62a05b050c30d902ca337069c224518d85d243928c5c2d305a2054c102517d836604128bac1b3020545be1fb8448a2c700948385161841208f28a5c6192351452609683191af9450627185ac983307540ec82d082d306f4849879f0f3a1bc437d8c1902d144f62908558a263460c0ba9146a25f14842ab49b18b4e26c27c0c1c31f0112be23f812d095e42168428166a24b0bbc3029188a2433c9477f839d1a31445634b869b07ee181c2f95109808e04ea33bcdcb0f3a1f3435885850902360431f8676a2070a7416850f787ee0556224844502aa0cf2879c31506221112877c15705ae405c874c1d9062a17c427550e5853a0b4a86fc041011d10ee310814d0d2e1a6c3c587410875436e79182251ba52d5e5ab875a8f131e243ea8642a17313ec0ef50a983ae07545994b9397260894854443b887644c41f382950be542a61068e4ea14f18643214ae995d208b4637506fa0de2712256c6ab090212b20c6c18d095d380e2258e030889424672082691ce542267c68f43068a3d8a581cb010ee71dcc581508788da06b4226507d81923f660a68fd88e071c0c0c5506f938617ec4dd506b877e0f444fd5065a22a468a7ecc32b0c423f62831c14320a54156112820d18c9414e35590e2a09718fc7c650438a7e0d6a820c2231bf940e68609088a06f1cbc38850318462085c1118dac97172a9c5c5824097070bbc5c14f8180f63e02816c7290c81408e35784b4a03f421c257501b82ae0b5a73dc38b1989392673d82691c91048686f8120a01b01c4120497f828605144bf500b83e608fa7ffc1c50386226a6a1cfd1212506367e8818c9a7f34fc31f8d42966b14e459a4d9f87ba367a7fec1430d5a04848b185bb1ff71bd43ef8b469fd70f7473b4fdf834a11a27ecd0e507513f2635780c5186d3e060a2843d203e05aa79ac3cb1cef07146c047c18d5a1f02701c151080937c60f98ded85d208fa21ec1450879377e0cc87f69b9f373c118822518ad0af60a182bc9b9f37dc1118cb6887b0cac30c843c9b9b07143d34dcb8d6212d2635c53918d5367e29c8d80987330e465c4d9182360ad26c1c61b05be190a6c0c6b10f4212d267accc30b6a3312671c11f0371338630d81431ffd336e35883dd21c53366148872f0e22077266ac66b0f55334e7b183471e8532ae3608e50995300c4139834d00aa1af218ec31d013932860b58ffb0c811ece3d98c9b9fb6094a64ac2691c8d324e0ab82d498d71ab40494c4d807e077a121c2430e1d312600d808a8c8b17ec32245878b0e1c4a61fcb570e1d30f6003921098733d241a38f66986f071c25a8c339fb203ba129c51f04a530c61e4807b196530960d384be98371cbc38881de832705dc8949148832333147a983471ed9063e0c78193032130660cc818a982743b4330917497fb41f4816827c97f70cf406b827c97e32f1c03685ab15812fa611782151b592f8e7e48f1d0b6a3c6a5ebc2e1124d2f4e034820695d737cc5758dfc97a301140454b319662378c1c88cf4979f31646f983511bb92f2e51a83bf14252cfe59f8df11bc60e047014bc780da08125e2cc4b0432316a3c1c78313352f0662c82171b552efe30d8ffd0f252d7e0698b5e976f16d47a44bad976e2eb25ddcf8d0b6a3e3a5dbc5bb0b7236725d6cd8f0b6a36325d4c2a90a1d2e96348869b0cb12e8e0088019011d2e863538b9f8c36050c8274b939bfa08646d54b9180c2017c16b4b8f838a12d25c6c14321c507be7ef81ee971701b419e4775a1e61dd25c2cc591bba0d1c6f34769865642a421e87890ed12e0e348869b0c16154c3294b7da1d212d25b5cdfd0b6a37fa5b2c07102d52d7e051827c96b7421c25a4b57800e07425aac1b301f91ede3db808296a31a4434d865096971a2c25a4b478c36190a5a1cddd070637aa59fcb3f1bbe0e1c6ec4b3f87060e646f64b3780c61b2a59ac6ad0c361f062de86430fb21f02599c0cf04f9) (ReplayFast.packedGroup 6 0x2416772925701d648ba3cbc0f30b3e48dc2cd8797120a15449208ac48f2f03cc2cf92370f2e17323d3cdf3212239cc7b98d890f323e423cbd08d158903ce07980b91f8e091c120806d03f20794652894b037a280c5028797139e1ab43d385bb15fd03ce07986a10d2e1a7c3488ae32446489413291fd19a60064053926881e702e4079922516133f1c49ec00f23c903ce05c80f3247a2eec5028049247a329429491e5067d03ce05c820b127a2eec120810f01e62b147e0493d817224f44fcca05136e0a2c457493d8172488c48dcac5075623dc91749059f8e099400c8cd28f2f28ec5038b0900f622f205cc0b923321e5a481c6970d36421a3cbccab0172167c2d780df04161c848d9829324221cbc7a187110b6237ca3a8c34501391c862a8858b0b9919de0ba818c8b5b1a9c51c44dd806e42e21aecf091e460d1477f42f39fae1e5a05cc4dd06ba02e42bf858f124a24a492886af05e6241448d843512790bce6cf891c80b3016417944dd8172098c4ce914108a715ac2c6435d817215ac1ae8263133a45042c6435d88a60d7405c92650afe255451e8a35247210d44f7445386ba28ea21ac48520c90d76655835d0d5a02e4912856b0afe021c2c78263086a16b4229893b0376069c93682950cee280c51c895313da14e41e984dc8cef367c50483d70ced13768c185bd0f861d42229c0b9086a15ac028858c886b32ac1ae86ad017215fc04480710416163c16c82e9086a280c29c8453037633844eb4453855a163c038857f05b210d45018263244a040c06884dd1b22461c08482a1055e114c1e38a1088a714e46fb8b351f36363221ad2511b3e3ff44e7435d9956021c05c8a3712ae098c928885f244a15ac0389175161216b411f926d01a2485c14e829b1276069426e8fcd1362142c28482a70d62097c058835d06d6124c39089f921261e6c3ce87910df6240c0968a1f086a0f9c2298a3096130b641748a0719b6050c4ed4acf8d421a7c08d8ce2933b072449dc0d1020502e605c81c91276099466980cb02051b6e169823505ad06668618274817324ec9148cab04161a5c34d82650aea334c8fe8025019602ac0cc80b90db60b6492d85ad020606ec0d382d521ca0b4c11c89b10552143c06f9265249228d450289ef0526255451e81750e5e0f442418b090e2237d438f8f928db732ac49d80b9140a06641328cd30156032c01291fd0aea48a4044807104161a5c34d89270206069c56786db027e050c4ec82e921ca0b4c2d689b105520a9c276850f06424924204899d16fb0f4451a499d9ba2345c78c87f51aed1b6e9328a3507a2438a05cccab127609942ba8b7d05b216b42d3819919a602ac065809523fa021c06f820b0d2e040c1da81bb034e0cfc8668493133a2dac93682a9054e2eb401d91a10e2e1b6c05c8be387a60f5c50140b99a7e02e40c28f7507163e524cec2d91956163c34d85330472267416a8e7712492df649d826519a6032c05591fd0aea32ac04386a10d2e1a7c3488b7d17c616b45718ae1076a0cfc86684931a412df6655823b17752b3e897823b00a106660cc8a3a8b5b488c2d6852b047d06666558a3700e224ec13282490332494466980cb23fa040c0d38bbb133b1ac416c8cab00e21a6c299823924460b541da836306520f744b8cb7d06b1066651b9251125228ec3588a0719b60f7451f89f10332267425a47218e4225c2552c5851b3d24ee65584dd0176021c348893b159e06b4935926d21562a92936c69b05a6485c11f4f9b80763e6c2c08ef0a4d7076408f8fcc954b32ac12e893b046a2a92934c33f07692b3e34890ab1956022405d84dd12761a8407c869f01f606e4567823504ba2a926c8c4df09ca16b2567c15b047e3f5491a4aa5977628144e08a3507a2424249dc93b2445137618884dc9277168c2d38cab01f203ec05d80870d421a7c34d912f04762b3c91f84d71f9a04740898d9112761e8c1da8449067d25c64b88aa48e4325c43905267823204ea655c10104c632aa930d26108d9137618984dd24c703441da4e7785be275c93183d71ced49963578a348f1318643c4917aa4c716144ee526188d60ff424b525f8062160292ec0550d7f00c435f525ba392249a35ec0310d7a076a92cccb31f1e37cc78b84fb0d8208dc7205257995e331492ac383192d494e7878f2507063bfa91ac069242d38de02a80531c6d43f612e8e72995743f46558fc700da0902655d0fd0d22040405d90ab21b248d406f858f0a6644bc27684d724aa0b64174823724a632ac4a5525586221a6c11e924d00da485a929d235225e13b41058101211a2f3c0ee87130e62037c87e9223075648bc1e98292a49f102424b50fda46a43f45dd8a05194b493c929835506923292929ccc306963daa927ccb31ec60d347c64bbb977616ec2dc8faca1fb040405d90d9246a1a6c897908d159e135c56290fd05b249341b150fda46a0404348908d158a252c89784ed0a6642ac06f858f249e0ba411b8caba1fa28142dc8cc5195637fa87ed0fd037a2472928c1c1038a23fa927c24700a244ba1b1c3631239493655e9168a49710cc24b50fd940a273c50386ad0c362d1c3e087df21fa161451c5249892e124c20f846ca48f39f41348e4ca297127c8a54cd38aea096a562cac519a632ca079ccb31e863e347c78f631be603cc13952459966))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c45888ad154a1214180872d019205d4330879b0ffa041c89d874b0e7a04fc48091828ddb47f413246df946e23144ab8a3f0dbe0f643e946dfa19627c20c5d0cb1549024e05c80850dbe024c174818b01fe1bb456e89ee9957122c85a4add8172246c0e186a7138232ac6cf4aa58d4e3fa20c5c2e9038602e448d858f0d5a0a2c07f86ed13662a9456e848b025a062a552c0b912361ab40e182e9051626cc2c78aa5091a062e0ba913103160a5437c9029229626f2552c9b301723f140798127154a32ae3a9848d0e0205d48cf46df8172021404988bf017222ec05c888701720ba44568b65123632ac0ba88a11a42367c3a987010dbe062a6cfc1750cc20bf42c7869b230643b414a826b20520b4c4de813d093e18648274d21817203cc48d8cab115a3f14093812d11662a943a587e71a4209942bf86df2345348605c891b195609246904aa58d360ba460c918321da0a5412482d1056a09940fd860f0c0e15ac27542f38b0a468a049c0930172246c042888105e603fc37689ef138205d439e86f915490bce0e186ad0dda03fc05b82f28e7b1cf43a591651a7f09a48764d218b0a221c45686df19c7407c8764093817222fc0428b65123632ac44080f31176221c456816b04ca02e448d8cab05be48944578539012505ae0a182df049215d412d90ed00321d3c90b86f10fb205ac8068b46910322044534b0388ee2c0a4e3c0c50186271a66dc48d147130de73a82691c851f7e50b87f313cd1b7e24688868127050c0498b4703ca1f7c36f8240986716ec2dc8fb498632b7450e4b65837a221a079c0b901e62d92612cf1720963e425b2c93d09ce3f1a5a5c1c720452c2e8bf892e961301442754acf848e08fc0308cd49573091c11f8061242d19c63e6867082431abc0908dcc93ff2b3c014469f8d421a7c91a908304111cae61984b28d17426c0774617915e0ef445846158246101203bc077140627ec4ff86af0c321a2c8e0407780ee284455c8b09144901de35783df16963c746468f071ba2185430b861900ee0c240e684fb141a077c585872b0e1d2c261958f069103336c4ec4769877a236a376c9550cd70a2c4a142f3851619ac8bb89b281ff28f414589c481e703cc37685330d3603fc2a8859f11020bcc60c8b5b0f8241c44248861102e2144426807b0c3205141e4876885e71bb429080b905e5220607f855101e61bb429080b90d360bcc60c87c1100a41c23e0c6910d361bd661290e48dbf1bd45b242f3927a139c8b040ff8dda14cc05980b90d36246c042922505e61f040e1807b01fe2af466a8881147a270406183d501de1b7c37d895513de2b360ba8aa5891a467a440ccc50cd70a2c59a40ff81fe1f04584828b18610bce91280b9115e22ec45f83d30b0a3e3a07fc2df19b64722079c6ed0a4202e434d80ff157a335417985c70aa2166c2cf8b5b067a03cc801888085e72a9405c86ed0d3603fc55e8cd505e602cc2c7891b010a241491f92250f82126c357807b07be460465d8c37159a32e43cd863b01861eac33589c4954b02e4376869b01fe2af466a8aa516b603cc43f4aa58172163c48d8085120a22bc0e288bb154a22fa66ac04101152d6e29085510b36167c8f842f38dda148469f80510aad03fe3768521016602e467185510b3e367c69082f316b647d42cf858f0d36205448f891d124a44fc83883c902aa0fdc1ff85e51256248424880ff0bf63e5a5adc2df139e27444eb91a500f63f22179c59f0b1e24a442f8cd516b62184367804116460bca6cfc0b90a421bb46718d3f1b2322f443f8d7785be229a69fc59f0dda02e4690d10f1e2d338e48d80850aae01448e482df114e336e14589ae9697071c35783df16951e4e4fe879313a533564e49221142a0f245034cab8d5a22ea618ca3d0faa2762584cb091381228e1a38f6e8ddb1bb4451859b0b3e3b9411b823b04ba0ab415787a701d6318c62c8caf198e310c6348ba184d21e625adca0718622852451c0b910fe1a4445186ed097e06ec05c88c50b3e163c17488ad110e228445888a7117e0bf40ba8661094203245d048c5817222f23eac7930d4e3fea376d2250dd91f064628a048ddb1f5405c82d90a660ba404287c106020a2c05c891b05d2276430d808504760b642c7923f140a28f403d87930d4e2b546628cc719aa1bb23e0c0b9123627040e1858f0d5a26bc30d8143168e1f7c37a816b01d61f0459ac58513892c2635689b7177e26ba3eac0b9010a14cc05c88af12360b6417488a111761ab444388a7117e31ac5a382690faa1d2c87688ac9147228c2e39224937b26f445a4905920a22e24dec9bd0516289a482c9051469246e45e905d14750216493808510fd241614589be915718644554881958a241444048a38172228c2a8859b0b3e246a57fcc590696379a48dd0031dca443c91748a3847602e4911923d1146246c50248a384760b644518a0307ae4964462c28b136d228e1e98ac5075648ba444c015004602fa079c6a10d2e1a7c34d80f30f2e407412380f30d2e1a8434f869b0f2e40742cf9237194a02e416c8aff1552228c46088cd111223144648301019206f40a286af221e120c5ad87fd030234ea57fc0f30d2e1a8434f869b0f2e407405c8b08956f32cc9218f168f2f02e43cb8aff115e2aa655b8aa895ff1e5c07980b90b9a166c2cf88af211a) (ReplayFast.packedGroup 6 0x3ad463b834d1dad0efe4ca83bf13312c2663b8ed7043e385a56ec483031b07040c649c98542272255cc52113ff140c2ad49eb8512244a4f3ca35051226fa4e8c4f504561afa4e4c2d705e1271e4cd83c1132926d663b8dc104563b5a4a4cc8f1ba60844713492990f221a41eb886a90f30f441e98878919f32cc6f982111c81231617882a12035218677e8c8d06a63c6a3fec3bf14911f7e63b83511d511f566aa81631ba51f066be81631dfd1e5e0ec89fe8c2b17c430a4793807630ea3c4c4f91bc91da61be838f1d4519163b486451d5a0d0c75b47699d4a3acc1a28ec88eab1ac428b447597c611d233bc1c10ced1d361e983bd12d11c0e16f89d08deb494491646c189f61b02378c5390b851b7e34d852902aa48da369cfbf14d11a066858ea9070a3aea33dc235166519161a4834f1d41188674d8ed70c7e3b6a2a0c12d136911d65be8a0488770ba460c847487f70a9c02643f384aa02ec13243e78cc205d43818674879b09e411e43a98fa61d548764275a29e124a0c9c17b24c1016628f805883170fec24b416b870a3c320b2c3471a3d024e0e380928243070487680f3890a1aac8b540b987e6352a049c0b7090642b203bc12111fe03cc0498077024202e449589190cc2167c48f80c5094224a4353869b037e05d40b282e9223e1f9c0c5857f02d5062e34d82e9183203cc049872104ca062c8b18cd282cb24ac48c86610b3e247c25086a70b1e05942bf81932352186c48a419392561a9c3f3816b891a19d20b2c92b0d4e167c2c782650492247c489891512321284180861b182502e605c887f0243048403b80930b3a166c05c86910d361c840b2895702d6171c40e881f09d6064c16c83a883271c842cf894d078620742ce859b103e13ac4ac85c70d36252c7c0895121ee253c18f920b0bf6121c5c58f4b1e8a2c8c36785e5092a19f4481416b824205944ab80f3012601dc390859d0b3648a41328cd30b9a009429984eb03160b64174895912961f544a3416581720484443413f9a2e03946464121827e04840de8077012603cc0b286a7032605ac012884319a609940ccc57f04e9064e2cf81d52452212c2bf85c702b637b416c819282d7024c03b8121027e1c840b2859d0b361a4434d84eb033205ac16c818b0b8e0ea637a8ab8831702e407980930b36099412d80190d9e08f43e0921682d703cc348869b02d615fc0c581938d4e06f40c98275816e45da0c9c6a7037a273481680b7091a0f0c4f48d3d0326123c4f5416b82d60ba43e0416b812602e42cd80f304ca096c36780190b9a14cc124859d0d4e06f42cf86970d36485c11e82af054217cc1f3878904ea43b40b5874f13aa1bc43ec90f70c8a1e4a13ac9cd177e27920ccc0930d4e06f42cf827503320b6416f87c113a109d62bf80b7091a1f7a0ccc59f0b9a27ec299807b177e40044e88a0d05d20a7481441658e4216742cd86910d36218c43284eb13e606640b282d905be1bd44ee41658b3e285c06284a102ea06f44e283010da61e2c432859d0b36218c275869b02ca04b4510860721ee28ac8bd843b07ce277414e8ad0833304f40a1918d13b904fe09081bd0126167c2ce859b0172163c34d8721027e1a9c40188a11162201418080c9094213ac45681750cc22e7c45382e904e9062e17486f4827f024c09f80b90b3e1da4467413f824206f4049859d0b3602e42c7869b117e1a9c09f84a10e42062c0cc82d91aee0b7c90288a1100a22b4275830102ea198413ad0e5027a055c0d188b50c321eba0ccc0b90126082c07981bd0316128435385af0b1e228414988ad06021cbc0ba86610e222e7c45382e91a2e374401b81da83170324450413f8b3e22c2090c077147e231409082d90126167c4e4885f10c21a4434d872120e227c437a817513860c042cf8a15094206f407989db1572050c2e3870704ca1d3488541218126167c50a88c5078628fc049859f1392217c50a84a110c206f4079872120e204fc090867b0d02270c4f889db02ea050c0d187450ea634fc15f413f85d202dc68b4121837a163c4e1830113e2276c0ba86610286068c0b287530f5e04b48c18621143e0a5488a8a2880ef01dc492813f00ee28e4049859f138e1b7c2d6858f0d36070c4f6895314220bf40ba866109422e7c4eb82e9223e1be466d919e80ef024c09f859f00ee24ac48f88ff12320f348784077a4a21b7c357849b01e6024c09f859f0b3a166c2c781990316030c03b82d905be04841d48ded07b2091c0f280710ffa408c4a4879b2352403c3b8861904ea48ac4a88249065240a413285410b1643a21d4c69b157a024c2cd80f30172171c91d8b5b01161e5a090c94707522a9203bc09324a2062c2cf859d0b3603cc05c858f0d3604841748c1900ee0f64123807122ae04f487287fd103e2c223fec0c30d5e121439ec0b70e5501de34d8abd0b3e166c105858f0a66171c365923b16b6022c03b412186021abc24d81211292251c4a686610c36415c8e041218d5e2a943cf879b0fb20ea439e8b4713ce14cc1e681208753432c4e6418b9286062c4d941998936167c2ce859b0b1e1a6c50b89f312b2271406283cd23820bf40ba8b0f0f3628ac80787710da20ea409e81430652277422682e92052324c87481e50b16066209fc0b911721b7c049859f0172494443f86af0b5e082c45f88871142)) (q (ReplayFast.packedGroup 6 0x1cc1f28355039d0f9627885b300e63044250849b06fa2fe45ee9095163a10541f587810ef60f941cb80df15f61d9602487648d8b13c41c7807317660e4c1cb8c0115f6107c7dd44f189e21b1458c4b2b8d6a12e258cc07320062bea362c4f10d8a01cc8d946c589e230441ca8b1908122b546008b3d083e09cc3628bf8963313c485e8c0a8efb106c58e475f8ade13aa362d1fb07d513c63628bb318163044278837917ba0e441c68afb014a1d7c3be841d09e20de45ee80a50ebe15bc60091e116322ce45b88047017e037c902477d8efa2d145a0477d8ade47845a28b388ebf13c4250849b08221d7c1f5802b007e1e04595877b0b761df405f478784ce47ca3bec0df07c91b16039834f06aa2ecc0e7d1b315a901ce60881cf0a161df46058507180e0d5403986c517f2107c88f46c5a0da2b52039c4ed00e617641908409167a0fac88f87870efe10ac38c87cb0d8a2c7288fc39318011b1601d86c48efb073c3be922496ff1acc88f477d89da2dfc8e48b750b66012459e82250efa128424d83e506fa037c3b28bdca393142c6054b7f967a2bec28591c9072e2dfa912c1cf0a0e301a8e4c4a1093616ec38f80e923914816250849b0b7608941f2877d8efa07720e7cbb3039e4812911c38d182948161c68c00839f2cf4608920507220de4276803f0ebe134c2688b45083a2bec0e78b199626478458c41cf8812105c6008bf9039e2f723afc41106361d7c1f5c49d093e17641f55205a40a1e965d9834f180d1b163d286c4a44303ec4e5521b814a00a2902d2051765482e0518028a40b140c8fcc38f181547d604f80a51fdd47c62048320a3cb046401451dd8d6e12e28e4c3e50efb1df438942978bbe0a5a0f5c50103d5470635884b2a3730c0c31486a2a1a316248684513815e144a8d4c5a10ba2173c292914d21421ed42b880af06ea129c2d083051fa6419c2f591410bd218ac33285f2a34b11044e54e4380da390a8c6c54f0a9213aa7decfbd0411390e298833c97272e4c72151818c5e112a8bfc4d909a21572893c17521da449c8cf517b89fe46e28a3c175228e43b28b7c0d7040d45ae7fa80d306e517a62f685e90d45458e2858fe2a2c319f47fa80d381a63fc28abc41f217945363658525243601b47fb4c1b98360a3a8a5c527040d3f3e33090ed1f9e19ca8a0c5e30bc21a8a88bc23720e52e76359854697332e745cc81b89b4342c435b91171b4144fe3438642a277140c2ab51318c4a188c275511f8c4e1942885c59f0d6e174287bc1c3229943c635881c707c612d2872c02306e9437622090d580d60cfa6e2c6270895368606789389a4b31dc76b83531d5130c6843898e845330c4459421d9a4a3714114821d1b41430e29686a2a16b2b8c2ab50ada0ca157a848c5270479228e7aa88a3198d421e4ba828b1125421608782830b5648da841d1a7005241ec03082829c5308341108e28811b005400e808c8de31ab43785065847a149c2ab505d89b6155a82bc4df23b9415626d921a80bb023402e80630771349674e8d251b71019e19f80671fdd3ab67688ead082635ba827c04b0641412e2bb836e98e731e41c38c72a0631a5c34685caa05b1a3434a8650a0471a5c34685ce8cb71ad425f41358aaa04be35985d08103039432d8080800b04d4002812ea03f14942ad5015839a0844029900fa3f2076a806c1a91fed165e35881c10b2d346e1888d1aa0031ac43558a3c93cf279c4c64ffd883a31422b0c28b0ac113e628084f88f1315fc3c445ad8d5e16b25b2c1c316c93fee315916e9fd31ab49324fc98c5a439215ec2df05793f1e2cc90d4992718cc6494bc78a622f1a0f4c4a903d11ce60a187388ff71fec3f247558eaa372a6e2ce19041e371216ec985140e0b744e74bf18a562fc23fdc7fb05aa01048ba4ab98b8e2ae2692c2131c19346e29484ea8f771eec692838f072e0df468d4fc59e9e35141c28f7a9f7f07148424f9b8026006c0474f81871a0dec7514f6f9d523b141a18eb49a6f15cc1b74d259a4a0dfc1c88f3e9a4b34941bc8d369ebb266c1eb89989e973d0c783c39b1a753ac600a801d011d3a860318ac09cef37cc72082131f19394e69d8f73070a3d0a721cdc11dae084c70b4e05930a281414489b69bab0f4c4d54a8187a60f441de8a809b9b142c8d94ced8a520eac59149f7835a11a23a6c74d1b991f3e677837919d91e0e3c183d70f9d27d64fa83c113ed37364ad83c112c536be0e48f5c9b5b033c07e4da39e4608647134d438a56080a4eac14513a92f164eb82db12492c265e28b088f431ac43d084b2999b07040968d4298cf31f41158dc698cb0e5c1be8d32843f087c7298e050422333210fc21f18ba084c633421f8456087a630cf17191e0d547914c5b882e40ba5e2d03120aa2f1232dc65b03b531462d88501007e437210fcdaf043e3812625c4f51f6908ce1198c6118b6312c10e8c5098c33184114820f18c931866308c908467368c119821b044e36b26d1cdcd1b46087c6ea4dcd8456084471444f989f213cc7024d9f89ea13ec2808f589aef0de471f4d3f9bf20e0c6f44c6184263182690d01509fe14047584c838bb2176c6414cdb8bb61802627cea918773b6c20e8d6c9827011c2119266971731ec1148c4e96fb17643004b5b98ee385c1088dc0968f3ad4754834718ed1f7e3ef8ec4961f) (ReplayFast.packedGroup 6 0x2a142fd8a8291b70df41c78baa901f236c2fd88d8839f06841b583b70d1e23ac40786b70d6a073c60884a11432290c5258c0714a22cdc4bc4a4394820f4c5394a1983420dac1db868f16e223ae247914f11d3069c25d480f80e606841db868f21e6234c1b586b70d6a203a469c4db09be0cd453f480f8aae203a1dbc36b00e6128424f83b711a61a4435a86b714f22a6454a83db0b0a2a2c47548d386d6128424f90ab11d2234c1ea8a4291d30dac0d084b9091e42ac24f8a4f06d612fc0d481a10972123c0398c11063e110c7f785a30b3e1634446caf316262eaa1dbc36b034201cc60884a1093e2a1c44685fb076e12fc0d48a7b0efa3fba1dbcc11111a17ec543836b034201cc250849f0d6e29ec53583b70efb1df4221488d86d60684250849f111a29c424784b909761adc0e48a7707b6234a446c36b034201cc50c848f097212ec89686b70392474424f888d07aa0f6c52e488d893e23b4474888d0b0a123460a4a8b876e47446054a19893e2862543c63706d60684608849f0d2212e4855848f1526167c5438a6b8c6e17ec59c8a5987b62a5a3bec409064e012c3be8c0108ae239e58e841517f105ee0bd802888872ecc208841717f2115c600436b80e6128424d836b148e110c52891b317920d2c56a486987fe239a221c8690885239e315815490d3073c5454443893612841b58a4700e60cf45918a5886d706840398c110932126c1b5831511ce0fd41ff844310d2294c4d88a7f087e0cd45a684eb06d23fbc0db80d10d4623245358a6d87b629a2535c49b0d6629b42fd8a6a94ff26c41d983b906d206cc8c084ea88870dac0d088e707ea01cc221831f14a32ecc1a18bc888870dac0d088e707fe0fd418a807309360cd45288369063e110c2754a5191ce0dac0d083f500e60c7c40787b511ce0cd41b5843f03420c54039849909362abc5d9835115aa29fc7f780d115222a7c42a8b4d14a21a8a54fc6b30aaa1a8c0468b4c9523126c4828b7494ff1a442cf91e3225e08ec32a4a5b8a4a477c4bc48e7893e126c52d81cf11cd0dae0e7849f09360dac52d88e791ce29fc545c525180d29fe039833f23be29660078fe312f32ecc1a88ad492c306b40d9897908d90dae0d0871b06d61a6c49bc6970756464c224436b8e360cd418881a100e6126c49b81b31fde0dac22e8b4d002a21a47f1842f088721cc18c8bb286d7073c603871b126e110c24c81b50d4606840d98fef06d6054419b8335062201cc608849b14b200a453f896115162f8c5344a8b8d6629ac53685fb14a604e421949618936400c8d98b5512c2232405b8afa94ff01cc24c81b50d46126c53f900323662d541ea88b894ff01cc52886b30ab6436447b4a5180e629442ab4a5980e6126c00a84f11fc629462e489e3a3f22eca49bc71b0342112434a88f31fde203c38d8073089206841b4831107ca126c42a48f3835e0eb4236471b888e11140d9869b07710fae24e849b094229f42cf912f180d068660880730e3623cc24e849b14a2073c24f8a8f202e278c1f58a9d0342124c21841a1893a126c093893705be06823e5c2df177d0fae24d88f3093a127c547871b00e6189c22483eb024e10cc24d849d14c2400c8d983d516aa23ba1f5c71b0c6e10240398c1117f22c742ec83eb0efe1f2c1918bb309fa17fa528c49d09362a245fc8411082a2ecc59e8b1c91e723cc3bdc49f093a1dec35b8a9107a629623bdc49d093e42ac3bd4a0f8cb6189c8cd48f38942127450788f30e3611240d384bf0d6e1a4432d81b3088a073c039849d066a3fbc463855723a2305c5289003236636ba528c1cf071e2ee2479c68f0d3612fc0d48a511fde23ca528c71b0d1e12fc0d38447062242ac317862b0d3601cc24e88d50ade173c46348f38942239624e8a0e91ab4394275477b91ca0f5452c471b8ef62f845508315039e01cc250849d093e1c6c34886b50d6e231c46a8a59148a219c5318a6707ee0edc1dc8585066a155c275856f182d235603984a1093a203c2ab852507720f4c53f480f839e301a38dcbe1154201cc24e90ab097e231c0d588f111aa167c7f783b907aa12642f48315093a127c40788e5087e0cd438d86a291e31274500477b97c2304424e88f30ef6125425c48d5894212741ea88d4918f23c44638a6291e30f541e988f091e7072424a84ba8ef71ad435b877b11e629441f08a9e94a32a2c5284aa1835212fc35b911e953f2a7c2fd8aa091e7237c47985fb11e9447e250849d223e0f4c52280d1118f0f6c463511f8942127453f8a6301a20f54478511da36604027ddc31f17652f8624e849b14592f767f78bd981a20f544774bcd836611321dac3b3076a1a5c88e4b7988ca119c34b912a96e301cc18f481190d20f544084a938942127c5494a8791ba0f6c5434b1386fa2ef2579c38d08220e441bc841d17c22bcc5898c1317b1292e52585fb14992d7648183b29517237c1f08a8a969b199433384ea8e532d745a6826916f106863448197034219fc3944b45979a0d0c5dc4b4181a20ee259ec04b064d2a4e5388a790bf629ea473c4a1093e126c53a8a5b07a60f545498af711cd2ce647685fb11d5293e52783d511b92c6653083d315352b6e05683748f031a6c1d5844c8ef7294453385fb14c91b161a88ada89e321e443443e58a4618ac27541cf89e20e3c5d9911f0d8a))) (q (q (ReplayFast.packedGroup 6 0x24c416f8641180e1f5c2d9867087d7126c1d5849d03421a4403985e5093e2a3c53084e107aa23bc0688fef0f461a3c8ba8448875701cc2f281a10d221a341d783ab076a29521dbc469034a12ea1dac60700e50eae03986070756125a1d7c3b311e63fba1d5c3ab0342134c2708691093e1adc2c683af077203441da877d144d0ed652c88ec875f068403984b70756179426d86930d221a3424c88f31fde117c86a81b88757068403985e509a61a44346868f075623cc7f784970d6e4744039875f13c50eae5e683b8834301cc0d0867511ba0ebc1da85e50bc20eac1db896108910ede03984d3093a126424d8a8914c210a4301880f0f4a14cc1f543ab80e60ed42f288dd0932203c1d5871a876b01cc1da84610cea068424d860f14a50ed646e83b50e5219d424c849b10aa0eda394c31506260c445ae43b79362234c53f8b4d09d60da47f781b714861a8a1dac3af11ba19d40d08073093a126424d8877151221d421084290e360cd453087a508c226c427583b50d2a1a7431390b51ff20a145ee43b5889206cc0da8fef0aee1a8a1d7c8dd0cea01cc24e849909360ebc43a83b5076e0cd41d58a61101e0a14433446180e6143439443b791ba01cc1db85e50e350ede24e867509360ebc43b887511ba068454483b713620ee40d983b500e61c6c8c08425050a231a1dbc073093a126c2868505066e29821dac675075e12740d0849b151201cc3038675075e0edc24d849d10ea21dc4d8849b075e19d424e8bdd14c10ebe46e8675034201cc24d83af16f20ed418a85e507ea10fc19a887314a61d742308fee8ebb01cc2d18d1b111a1ca628287a4875f237433a81a100e6126424d8729035e06dc1d783ad2282118434a862f08d20fd443989368e530da446e867500e6126c3ae87810d2a1a5c2f188db03ae0754278881110f642c441d8825091a1ca246dc31300e613ac142850d11b51e0624c807311ba1e043ae83690626257c4ae88eb09d5257633a81a10936005426b895c92bf126403988dd0f021d7433a81a109361424142801512bb21cc7f1895c8f03179423481ad03621e048a0495d91ba01cc24c83f508d206b40d887812282257428488c692bb23743ae8369062619d424d88f190aa13aa46fcb4d09d60da423548dd8cea202e24f849b144919d625c86751016123c3bd480b8cea068424f880b21562372405c49f034219d406f8a4e8ceb12e446f8675091e23c233ac8df101612e423781a112ba295c1ed867491bf0f54405c4b9093a202c24790ab116d202e0d08073093a126425f90ab034e06a40d588df1016143428287a51185110e2218c0a8efb161460541a183421024039875f00e617d4342819d032e19fc24f877d12be24bc4688a5e8efb294452d87a4876314948ef41a1893612741d8877d14c20ec40d0877d093a126c5ec477d834206a425f46c594321b145dc43b1834206a425f81a1036e126403983b12282034424d846114860ecc18988110efa29fa49bc31300e624dc53f4a5580e630041c6839517662bec286908e949729b44644a438d2a10fc479446181a206dc0d984990d4611841888335075a126c40883b716991186226846107650ec60d081b30d360ec42254a19869e0d545634937850a23ae28688c7918e23aa46dc499118e236c351845d11d72ed41c78c1491b72ab41c78ab291a3122c8918caa918f0e341c98bbc911b1434193801509d5203628286108ebb169c19a83b8866f2d141a78349174d0686039849d093606843ae869b0b3e0cdc2f28449034e12fc58c43378d3643cc2d1840900e6380c19b83ab101a143419380151a35203640683b713611d760d0807309323fbc1dc880f066a1d742bf849d111a42ac7fc88c6911b15fc24e849b14c2219e1e98ff91535203624e849b002a219c43a89792156022a3afc50d063d1d761898073181614242b788d4850b0c4c284875e834310240398499093606847f783b906260da419a877d063e2034605880f09d6419c0ea8285111a2d4c5a4875d107609a45b3475d8972115c507875c911b0c64422480fa2821794407480d8efa0e3c406480f8bc206d4224480d88123eea3bec0730a1a073e5d980730a1247e20d0c0730936167c0e781a10a1a142428283b708ae0eac25c8a5114d2110c9118bbc88870e3c2d98bb8834301cc0e785e50d3643cc2d185a7034213aa1dbc0730a1214341b5c8db17ca0de45de41cf8d3624dc38d41a18b3e1a6c2048015064e068485584bf1112069c229844b07561eea0d0c59f093613c2039cc1100e606841b581cf097212fc24781a9101e0edc3be831f1fde167c2298442876f203c1b581cf097e06ac0d481a7034212e424790ab076e01cc24c888d1017203440588d311a21a6c4d888e787fe1122468cb4d0d463fbc315836909d52236407836b039e068425c848f08de0f6c1ea895d14ae19d6342819d0cfe467c38087f10cea15fc7fc8a54901f0dac0d081cf0972123c85584a1101e23441ea8a40901f2234608836b039e42ac25088e7101e0f5452548e786d6073c25f81ab034212e424783b700e612643138a0f16fe116418f901d088522361b581cf097e06ac0d084b9091e42ac1db80731822128424c88e70c4e283c22c86a308a60c7c221cc1100e606841b581cf0972110c44648e7901e0f6c475444388ae110c84a88e691d7) (ReplayFast.packedGroup 6 0x33ca469c7e313820a1c45d48c7853640a2446c0d101960dca445ce2704d239a243dcf1b06f23c4a436c31103aa14c44368d4090e70894714487190e621c243bc38d1e0d21d62d080768283050435d487386f20e1469d48719ee60e44699486f8d1e1a6c2e8436d86da3fba436cfc909d51c262808708845f08bc1108dfc90d31ad4313865890cf033c141483b81a2167c7f748238c4e112240cc3dd21ea372a408d10d03523fbc2b78ff8901f1ad4855480b8a7248623ebc63320351a1612b87f88a6b0dd431e853488bb15dc22e83748cbf153c898463d8a2642841b8463b89b6134c2ab459788ba412a2c8c42b209d1266086859088f7115c202436b837e02dc586426f87ae165a0f0c011008243120d8c22b195105860b0899282ef3e9c2da8fa882c30a3445f415d83620dac5c491d50d3205742348bff03561a4c25e8bf7007a06d40db83030d3a0aa415382a11676303c58d84311732195427f803b081a0434107849923861fb423d84850d0a2a720aec36b171247545fb8aaf007a06d40db81ab03620c0c18287d7181e176415382a116762c6c5cc84ff00761054086820f03be12648e187ed0e2a05740b081e10f7a0fc42ff865f02ee18f431d82df135e09bc5b947d786d62e243eb8bb10606179c14f801303290dae59d803d035606c40da81b706d60ab45cc820f05720acc60784ff0fae2ec402581dd0e1e041c480811117ee109c933436b901e2be458d8b3b00761f5c5d8803d1022011456980530422202c01e825f16b20dac5b948118fae2ec48b1880f101730244058264901f2cec58d803b0fae2ec401e81b7035609740248b5904c62dcc604820d04d242e42b3870f000e3f6c1288009012a2aac05f8c0515c204123ebc80f0fae30241318af8901f0e445f5480b84ba2be418291fd07162f6a3ebc38f17d5129e25391048f4b136c269855c8f0317ac14f477d89a616323bdc43715ce10ca0cac42921d503de02191e481e303c40ca80f68e0b0bfc0a187048ebb18b414e82d681270f6404942f38d520bca28bc28b0b2a1ac487883e30a2d0a5e08882968e8713d40ee47378e6e42646f4473786fe0e446ec47298ade0dd238dc3c70b263f62362c54d0aa613aa0b5c16b1a26345c1bc8d1482d705ac77e837f1df505ae1c8816a8d13137c26b85568d0b0b7c4e985fb13b919fe27192288ceb0e441ce8df88ce713cc27e8fae8ce340841cb838f1a3d19063208c651ee60e2c69d46419f1e35241bf8f7e8c1f1364268855889c7139426b858c89ab138c26a858c8c13133c19f460389b213442ab45e395ca2f1c64945e1860a1adc2d086a28b6718a416944f185360b3a263c507213d130e83885ca89731acc2e7449b8b3241f21b5c26906d5126627f874316f911861eb91c08887043420a85d907e10fae28591d0876f012405f436b812e07be1b584c3098207bc128436b83be090c38784c7000e094219bc4f5045609cc87f87368487090c0ef42858c12180c27541cf860a16a435141a5a0e217420cec2a92051065e292833880e70cdc0398197033a073c28684bb0972069435a84610bca109430841cf832e01cc19b819d091e1d7a0d0c4290ebd065e0d084a1093a0fac0cb8a44833b12840d088e4832f073c19b83eb034201cc34284a1033a065c33f849f050a136c24d895b034201cc2fa8685094206740cb867f06d60fd45208a4d11a224b21b5c1a10942127c5064285866e06840398685094206740cb867f093e0a142f185e506d6259c221848f076d110e53d8a710bea16ca1b5c1a110d10a1619b81a100e617d434284a1033a065c33f849f09360a144378871104620641fa88d110d90a1624f867f032e0674250868500e6068419b849b062a110c0d28b4d09d60dac2478285118d0dae24f867f032e0674250868500e6068419b849b088606ac2fa84990c221ad425c845709e20dac2b586a30c4e29c453d85b391a224d2278c3370d6a07240d581a10942126424f89671116189c1ed86a30b3625a224dc443034a17d4230848f0c22283c5388a7b126a23444b3446188d21a3425c44438976196c247861082f705f40bd43af8082486a19bc49b0942068452383eb075e126c0d084a1148e0cdc24f8a75093a29f403983f50852235c8d9900316aa015c89b914e87d706844bc87a5166e29421d7c75f00e50a165a6828508d50eae8948672866f01cc282850d099e0684250849b148e0cdc59186c4834301cc0d085090a0a17340d0846100e61414284850d0b66126c2218a688343068434785e121e616cc1f583ab0d22126c46983af09e213ac1b48fef01a223dc52543af83421a3c2f090f307d6234c2d983ab0d221a34039849b0c1e0fd41d7836911e1183e35986108bc3202c2d9c3eb03421adc34680730b66123c89684bb06d206943ff8469084a231a2d9c1a10d6e1ad41d580730c221434039876313c512de11c855e87d72f843bd81a10d6e127425b8a6303421adc1f5863707561a3c03984610c2216cc52887a5066a155a2d9c425085223a422444b7893a0f4c50043eb83420fac0d0849d09362a743598b1887d7127435a8a30876b072425d43ab87560ed424f849d14450ed60d083eb0d6e1ad41d580730bca134c26d868f0892405c2ab81a7097611bc1da84b70ebe1e9225bc0730bea1a24342849d0cfe29945318a6713c2)) (q (ReplayFast.packedGroup 6 0x1cae1bc8e948dff0f2c2c987a086d70f6c1b5435f86be4062370c6e1044208546d546e19b82083c70b45658a0231322b0c62905a1135681f8e2688cb42241a1834f1ed502660e68037013243e21e7c1cd09f615948b981e2874321c47298f3b06fe347a18ac1f11dfd0c4e7e283131e760e2468f431387020e6c6994311978208348da430f8d2a1a3432a421d816e342a077cd931eaa366c2098fa4804b07cc11e401f90e6087200bc865103e005c26a8025003e4664402401f802e1354232884d1086007c41c80c90afe12340df80b70786237437c86ff0ee21b843b78fc701de0f3c1d04025802e1354246831110ae0c3c35581c115ee20a440280c1016e0f64395884900f6205a00bc311002e0094187831515ee2172187c85703821aac246801f1072213490684b30f361e743b886fb0f9a440442190a50716468a012c01710ae0704355848d100a0f64259879d0df623744214017804a0c3c00b8313062a21743dd9199017d119618883130c710c5600f883906220c4c2b08805062a498c4264315803e20e42c285950d52123418783c110860bcc3f887ef0ef21f0c7e385bd10920d147a9401f861e0c441898315105a007c426881f10ca239c42e86a91086198426a848d0b0a42dc1e08ce310a6290c124885708ca42cc424848f1206213c428831906563cda473c01f103e368442b90b10492219447383a91085239e00f8da1105a4832436c2c9040d20fe05990a4905f0e0c7ba446586260c5489a8465035e1a5c7f845c58cc2290a00fc5c50b42007a2e2c84310ca20bc402882d109a009400b83130cc2207c05f81bf016e123446e8d350df20d7c3a585c5226a214a417c80510ca20bc0e18816905f11bc17e882d109a0f0c06284a106220c4c18a8661103e02dc0ba912711ba092437c86ff0e961e4436886e1160204f407788530b8a09fc2368695089a21440a6883f03e621b441748dd816e429200fc82d003d0f3e1a38848803f2014426885d079e007c18780170622212443284d50b0a022c61c486d80fa2122416c5ab06220c4c06d83ba90530c44189859f07751d3e7cf8f4f08223eaa31cc59f076514d61a68f328987133c26d8549098504a609488290c7229048d38063062220b472185311a82293c0ab8ba30e9e4344048883b11ce14d23a7c86d025218e42e6874f098e018c86f88c5872a3eda436c1290c7220b46a08a4f1052055c0488da104e920b631c812922662cdc2e6825f173520a6087913303051d3e04886b3019e46a48424639812218e40948b372142157c124853300e20ca440786f510521d3c40c882d14111d3e85082491406254c51c89ed21da1d3c3b5847506b120b64a585b913c920a637a8a35147a2554355848521261e6c3a590ed13dd16e64bc85b9075118e609483050c72018c1888091011e437c5d18eb1019e01143fd8e430a622fc46a090a1133a293c41482eb04be0abc35c850f0d462d3429a8fee905304a404880cf210a018c3fd8d4102ae390c850808f008a40a412b886d04be2ea2405c8f71eb91fee8998ac1050509d613a8496825304a404841bb8b9e174429290748283293c16a412980c6023c0228ba321be259c5e389710252060c4628c930fca19f40b541299496237409483d1130904a65e389671016290452285d10d1e1fec352806321be24ec0dd85af14962374047802b01be01c425a879d0df620b44858829052624fc8718b110e5a120c094918502811fee16c87fa9017292c4b388dd1322242c70280710652202a4b8ca4b12ce2374522807106521734702890b1322202e1e886af038a202c4b84a4f8a5a18cc8ef4a4b80c63ac486f8a4512ce01c41948311149e2374528833d099e136c4c68a55132238144c38a4b131d295635b81a494a326744c64a4b8a72292a527c8dd12e923161788633118926561e58994949b3d0c7c8841d1b11292e1e387758eea3f1a46eca4511b9291e29f8970948b259c031852522fe41d40f0808e948712140e0907e946314b431391de90e721cc5f48da2934b2e8c1b948dd978e2e4a46dc4590cd1235e46e88db070a269410688d6934b34041128ce488fb120423e89a486af1dac18c835692cf259c3598a4114621742520c59f1d4128c635980630622149459b91df01a2167c7fc883b0ade1acc86f8eb122ea040c8c68823035617b4253496780c6023c4b3901f09a2140c0f0496780c628c40478045008603ec702880f178e279c1e88e77127e120c4b38e531f1615bc3ff88ec9463018c511810301a20cf426784d9111a46cc2c687ba9447018c86f48778ad615b4351439590ee3d2c1ca8d1e94330f6c1e08896941b18cc8774a0192160a3443f49e3a09a13ac2b88ff093c315ac2b890b292f31aac2428ce292d309e41324961a2663dc44b049678ce23e3a4b0cff504fd257e0a8882286db03541b644f99b3e13e46f184ef1bc125764ae85bb176d25767a385b91eb1256e6fe863f1c0124de4c88a3b051a22f249ad1331fe924c614689888eef14643bb471f865e43fc38f492d83ae018c188804124150026134856715560024128490188ae124a479c9bb05122872478c9bb050e22ca476c497092623ae22b843291d3457c24b48e58326124a46ec8dd1b4a08646f048dd844a083471848db91b608941068e3c91b737bc10c8da68d0b138434248d78432) (q (ReplayFast.packedGroup 6 0x45e08b802896e33254765473f8e7e46825b3cb5905a906de0d581b702052d7642f881505be20f25acc68f0d36173a5a9d1d305692d3627f8b06969329842234a7983b229e452f811b03712d16313815490b30a1442c4b399d36374c1068e26963b374474b820d1c492c6e8f78ec4963308541108da8893336247c28d3b1f1e12646f94b17950e11aa58ac10315da2c4e0928a70962339346fd820d1da92c366828ea506fe3a8a580cafd0b9a4234570810095fb1ccc285911c95f734c4523c7691d8226561bc8eae829f053c09246af8d5e071c03e8a4680bb2d0402e43c5878a2bec44a89991682265257dc3dd078e226c5a089a0878b266c4d5889d078a2d044d14af987ca459a385c2ff02861c2a57ac503203d2b6656c8223044a333a034c06900ca06e2579c35304561c22076c5d901d92b8e20e8708815702ac0dc4ad99b923b841158c7e94f70ba453d4ad58d3614b4500833c8fab1f5462c4ad3a0ba1842568c42921392a7e27d81dc88ab115454f4a8b88aa2a2a4f1c45513c52a6e22a8a9a90ef115443b478188aa1e020e7c455039d2b1e22a921e8bd311542f44ac388aa4502560c4551f792afe22a91b89577115457145eb88aa17aa36bc4550dad047622a811c95671154828427b88aa09ea557c45520bd2ab622a9032954b11548024aa188aa4072089c45502251a8e22a86a2837311540dc4a9185b22aec5748b8a875705d433083aa91130a1c45a485995061952425c061047242fa420c4db09a6156a28fc51f0e1902763888fe701391cee01882110e751c9e00883708baf1764393445588aa175c601414b846e052a415c2b9052d0d0629283408bf3149c2ad43778bf20dda254c03722f5129627f8cda88ab129422a8bde894b11541bd8389070220ac254445588aa1292415cbaf0e662bd2254c4a907260e1c5ea44a997ce0dec5f944a5894a12a48098c0d073e2bf22f7c6250c461a6c53e85ee8e431c8453281a50b9e152c53e481d8d361a442d385a31007148432a47a9855e0672290c60b0c0a13aa0cccbc715c904d62908507246e0cf47fd87a881db043420983ee803b210440e888910c6200c09a801d106e0a1c06181d5016e2b3484d8ce701da33da09ac1bf10390076431882b1096200c00e88591082167c09a885f0d4e20740df8023002a02fc0cc92289097200c42583d51089212e0118015017e342405b881c90130cfc55348078c4e195204bc6b5232d007604b801d0786212a04bc809003a0ef4403408d87ea111a00ec803003a210441b881d10c60754444848d016e449c1348cfe803b023400e802309ca00541b988890116082c0ec81d503ae08f41568d091c26396c7438dbf18ea3ae47dc8d6b00a6025c185877382162a421afc77306bd023641b81d5105602341438f1e953f01ac55f4a9d81b200a23dbcbc70f6a390a199c22509ea00c402a80eb0f6e0cca54dc56f0a1614947f1800f00220cfc1ba83e5150e40741f540018002002c09843f1821a0fc254cc4df09ae157254bccc51ea60d447c74a259c82318c1a88e2e80df137c293852500de00a24a8ca11137e275c24d8a24929b250c4a3894d0936254254ac69b0d22194a549c42320b52a460e6900e951f123c25e81a7229d2a2e29381d50a0a192c80291410af213aa4f1c5292185005e00b89e28987005c2614a89802e44e232fc0170cbd1a1600b868481ef005c07b46c5802e1b12142c01705090ebe00b83ae91ab005c46a48df802e237a543c01716990f9600b83e482f7005c0bd41a5802e0692542c01721052a0e00b913094ff005c86b4a7d802e43423cbc0170f2d10ee00b843a94f7005c9264a79802e49aa4d8c017136129de00b8ad094eb005c5614a73802e2c5a538c017230d29b600b8b1494d7005c8b446d7802e1b5a534c0172099299e00b90ce94cb005c83847f9802e1fe2531c0171fa9298600b8fd694bf005c7e64029802e00a2275c01709d5034e7fa863d1a6e034a52ec5ed08b2101a39cc5db22f5131608585db098917762ee873894b746943654a518d2e174221ac1c108691f8e2698a5086bf11dc1af41eb807e07aa2f0c7e3210d128e25185e089e3053c278436d8b460db2039c07317d9296600b8267106e41ea52ac2ff173d10d6355843494a3136c90944af837a12ba39cc1d30e711b4e54086d2949f164c79a4a4b89022b6234fc1bd154914ae295869e948b188c8924a41a1422ff242cc83710060a2c42c4a0181a23fba4bcc4d709be156a4b8cfd108c112764208175103909c6018901482f3186c0a18301093a05e40d18b9f0e8a09c415f421b843636aa41bc8370cff42a40ea81d71736222433f42bd857a45e48c146db802e034418181570c661b6c4e5926b0142040a079c1bd01e6460a4b3c935166524c62d58f709207149c11c906091cf034408247e9a14e1fa48c748dd814a4322432c8651f023af41bc8eaa90cb3ae476383811d4921766418c870bbe32fa42bc1c1037e22e239ec1c109060f6439e485391a630c2428cd071d460e74760484f943a24c4459484d82c631da424ca01124d210e281858c907317648db8c4c905b0d3477c48298b32473240fcc8b068a324240bc34706a63c2a402c62905a91fbe36886f9030d0fa625083e88f4302dc68e477988223e223b8cc99194e0d14664476f90ea172a1f4c59907d1) (ReplayFast.packedGroup 6 0x192405e80bb233206344818b3701f603e4758808f20ee459c2e7805f0d423dc40dc82ad1302125c5018f6f167e126c58d820d16220dec71d483185e21acc4149191106120a613181ab82020bc441481ab12062e8c83b826521f6334c4ea482985e206ac91485ca83570bc435991990b12162c41485490c92171c08081b703562c045d18eb10d460dcc431ca8709260c4a414c2f10b1616248cc818d0d6620a449d81d5161220ca414c6b30b161624758893a895712ac414483d94c21122414c49312de12767d38dfb1ed206c4660418d907a20a413188631246423411b85510a96097485880b309560ab41578bbd086e10cc4c0846f092623b40c58459219a20ec908818d093a31965328c64907b20a441e8da18476040241ec83d0201364e49589190d56468a41ec5cd10c616246e6825f1b26008c414823520ee01c416c82ad055e2ef43bd883b20d620f26c9c82910c6364a6cfc4ab092e25b47bd8fab1c9a37ec76a8e7d174236526c9c25f1b9a08d483b84ab055a0abc5de898112992ef6255849712da3eac7268ed51cfa09a4837494d811210dc21988ed11d22ef2431c2ef105120f640a886320c620f20c6c4ab031a25344a541e7930a26dc0f389ce9aef12ac1e883be9a27063449f4a5d94ba10da414c82905e1116624b84590865339e1c1838b1e9e42346a245cb8d66172a57cc25f216127560ae8aac8b97339c2e5493b950620c61578650905306ac41481d509ae3ac482b810120062b1441848299052040405d81ab13aa3dc449d85c7160212ac91949d58d6620a4689810092770404491c2630b9920a65d1893b03562cdc491859b15f2240c83b80711051248e49d890320ee06ac59b8ba300e21acc2e7858915f220a625582d9242212ac41489230d56414c5c689d490632d6c4184d1384c6173a57cc54f15f2371405e917492771acc68941ab8d6620ec2cf8ff9127615bc2e88fd3035615243248aa121a635ae5d18eb1150e0dd26a6c1f320ed34de14a91829a6b1b2c59b90c69a67212c64983b080b309a402c4d31853a2992317c62f0d4534be148903703b532462d08d42965f2d8c1068b2e980b1a3c3498c04963b02b41b84b19963a2c646484a2394463a6a696ccc11bf6088c76a4b5b86222d6a68ec231044a316268bc3951da92ce63708b389a2b313c6e08c511d51288e64782231ba524ee49d8af71446239a689cce70ba134060ae8aa499470cac6514ce78b3616745fb4141978e0502637cf231ba6346471384f50db21464109920e98c7010c7cd813a989b089c1078c62974f07941018aaf807a2aba515c4d90f450f3e18583ce833306643eb4a1799ce24724eec40301dd269e1818a63005206e408f82d68f9f05ec56d47378e6e1f3c67548299412285c4ee8a2b10522712491c91d124624924d0c9c5128626fc9008912930310dc219845b092525ee5598ba6893726044bd89a713420ef424d4a91952231ba308cac30c21119684484651e620d247a8415182a231323e7c7370f9d33de1de89a0992336fc709820f1d2d2a8e0188aa290c32184648835506a23c0a648cc89069e3242672c6e719c90d167b38f49068a3e6257fcaff1be531a663483511cd933ce7238d771c65117e052845f06e1339e1708a0699cb2e8c5318bf899c70dcc3dd4cdb9972089c6fc44c38d66130c8c885cb0ca6166c2904ccf8a1a3f8a3afc60d0ebd33266628fad1bfe06c47b64cbf9b8231dc76b81b11d69297652e84329957148c31a4ca99dae0d3c7544ca795ee20ec1d8856f07c92c36586839106f2341a3fac10b0fe9326611c85cc8f1303ec3c44c9582aa06cc7f74c8b8c5a0b4a643c6cf0479320e0d985d3050531962be84ea92a3254411e4c4d87f2111a0c5c18b092530c60ae86a28c871ab4321478981f2044c52f44fd89fa14043c48e08877702941dd49518a4e2b024a6c951031a253260bcac30bd210ca0b2cc2902ca34b260ac3811efd304615082ad0249303e34d86910ca903de07b8133023930362929180981704dc0144c099dfe3c5c1a88c8e932f37741a18de68a8324344cc89410a82265a603ca830ca1248e48a8923122620a448f4c05808202941d78a61023a1122600c15d18012f3600c8bcc88cf119c3344c03a052043a528c68d14a1115622a833e980318b43514bff96a21cf6182827f1fe2019439e4bfd80ca081a5fcc2d505420b5a5fbc52116a12fce6628f5306a63eb25f8c8e500512fb61338837060a1a8c141862d0a5e081a39ecaaf040d18be253862f09d5066e0cd873c97d710746a54bb3976628fa5dfc9d7177e28da5f4cd2f1a4e0d1c617463f9f3a18fc7cc4be79a9a30a25f2ca8723892f8608e90588c63107420d8f4e8c5b18c431684ea961745945854bdf84ce20dc2d485a5050a2d425eec5770d452e3e7df8b8e97b7467415a4bd98a420ad25eac57109d52f3601081589793044c15a4bc19bba355420c8dfa977f0b7c49240dd814e03725deca5f14e202c25dcc15d03712ede7fa87ba976b18a43294bb393ba0b7c495486d8a5e21b25d7c1e5007a17ac166887709d52eae0f2803d0372298c5604ba9915e0f645014ba782b206e25cfd1550f050c7601f8501044a0d1418e4b99846a43023dcc7b90e3215925c5c2e923e52e263598b7f974a17425bccaaf04112dd61a4920896e7031c32b85091505)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1624570808f22a2469c8b09077019e07fc4318bec828301bc8ba808f16b2096416b85272182248c57081410f7609644d2414184b2217c57b406f80de1acc0a081d9011e17342e7854f1a6101be037825915ee023c0a085cd16b207841618bc72142095403681d9077e01bc12c8af702821734263810110bf04a4255c4ab1a1e42bc68444ab89563a941ce8eca89570e5c1c88eae877f02f453542c38a4a0b546498153067d078616082c317f1047e1108c7680df09640ec814103c202f405d808f14c60a8414d83bf023e29c4037908d22fe157477284ab00a2484457d822d172d12ae4c68d77245d100e64682231ba10b7616e838d07263c1208fc0bb03b202f45318303023e2d9a1dfc1410b9907860a081d904b2023c15081e1077e2d54255840320e512ae8bf82d50c5a100e2838834877f078412c917f02822b845d18ce283c30a840a08259011e037c8c8903103c2015c5aa82d51c8609945488ff50f762b944c684ab08da11ac20f840286e30dbc1b884d9003208120f0c14104b20784030915d10690786047825902820a848c8829d1746076483b8a7f03c2011426c84d104ca419c3dd414184c6050208fc1d901f603e4030811f037105060a0917515ee162c04781d90b1218b414e8a7d0a622fe20a0c08f10be05042c581d90b1218b418185c70b9217ac8ba8a7d0a4e0b520a0c141020105ae49282e1146d050642f8259174619f46e6825f2162023c8ba814108ca05ac7298a8d077d28b66608ed504623e9a42fc08f05860b042c581d90b1218b45fc4259811e0ba412c46c78d8e217a4b7c46d15262c5a12cc25904c609640478d4d020220c40ad896f03f629f48ba8fc892df35340808ded1063162c2c4884b22ea0b3c16a81d90c5909660478259017a02ec4188c9916b220ee60c8a7e9063096404791cb017a02ec5ac8a7a823f047c5334259820248a4047826504b21732278c96f145a11dc51c42599a9a212c2a5855109e2297c12c862d220613aa2f2ced51a160e2475d44d59a3220c4792449ba11a091a16ecf1d1dfa0e6478c408f811e0b7426a91cb1076126c56b85e50aa208f45ac80bd017620f48b3806d23e6299c067840114d9126e16e808f09aa08f4087883b011e126c2f2908d15ae135456283630629135656b82dd0bca20ec84680bd017602cc24d808f010e08e407d80f916b22be426a8a5f01ee20f257cc83b05ba179411c8ad7211a082c2d780df07622bdc9088e411f1e3b147b18f43070601647b98ff51ce52b5e131883b8202179456b82dd04ca48a441d8ae1176d20ee04480870aa2152c41d8af720ce02bc19f8b5914be100441e4ad785ba179406f9175036e2b5c6e682390a962c8c10585af242239047298ec51ec63fd402c8e7295af0b74043854b15ee0cfc11c85510936023c56b84d583ae20dc5ae84d495af17242e38a7d194e290e2f484488bcb17942e6471f8a1a46ca2f2caf90b160b74047815b0bca02ec11f824723e646cc52f8af714a22b5c4729211244d179616e808f048e17942c591b308120b74047823f23e62bdc23292111be631447a145e58b160b748d9808705ba023c11f849723e608242328511140625b47d38d451f1637ec38f8ed48937023c16e855502b617bc06342dd89360b7412e90b08937126c2f287e490070e0c788449b94860b74401825d09361efc2f2849b011e16bc06f8315098e389c74d8e6900b23c22576cf291e020e3c78c4a77823e06e2401c08f09361efc59c46df905215922f2c80314ee1acc5218ff909360b74846854f011e2d642e7859b0caa41e456290570dbe179468d480394861acc2e7859b16b2126c2a4808f1d62200a413c5cf0b36209a53bc2dd1486126c846808f0629290e13182dd85ba040249dc01323ed248e12b90b0904f1524359892285bb209c16e87e4842b3fd4132420f807a083c10a8b2885bb126c16e8ae10d663fe441acbb704c9209e24d8ae1104d20ce3598654904f023c16e912090372cbc01e42dd8936240c047857f0b922b840db893b103641d485d82dd157629dc580865d1326263449f83d11485206e047849b1276240c5708aed160226142bf894d1066206c41a882707a21712580ca8d16312bb62a481b70b16162453b8af71ad628c45504a8d8e6e0884586493b89362b842e4808f127642ec0b58a77974619f24a6c5490b921624491493b8936162404785490b923ac4491c65f100520c61c58f0e8ca71acc329478d8b122dca24dc9230936173236cce971d220e44681449b8f1a023c548849b0b5e037c3f28e9b1a323c8c6e986d910531c4c39882928f1b2be424d91ab1b9a023c2d787e51d3631bc094835c89371acc0478b7e86f712242468a8c831b4454532408f89360634047837b046e08ec846826304ba0ab415791991406082c8cc85af01be45f45ac8a97158a2f3c54f87130e621e3447682751076065a3c6c20b0fbe40941488393248d126e0478da106f7248c1bd8100872b1e34678437ba332063442a808f055a0abc8cc85cd15da2c0412f894d092e06ae1ca8d451f160e447a7418ba2fe4312047c08f035620c48cc818d04ba42c43df818b16b620ca0c5c8310356097485887bf011e0bc435988291ff242342a7864d2332063425c8a650542280c53b8a9703162d6c67b9024811f0bc435988291ff206ac418908d0c9a) (ReplayFast.packedGroup 6 0x1ccc15290df00c601bc02086e71f3601c4117816d012203ec5d18140845f0b642af8bbb172608bc4d689a9121e26ac4cd8fe907a22c92395c2a50e5602440b6806f0abe437c03180410dce21cc2328b33142e098418a472b854a0bc4048816d00de157c86f806300822bdc43942a5812205b403790df00c603ec02086e717460a94870872b028312ec24781408e57157c22fcec51dae3ad45c983491eb90a96048816d00de157c07d90df1566018c02086e70c8a285c5f884bf09761a4402e845f054a3a443958e96854b05b486f80630082024407d86e717e212fc347806f0abe19141788b91054a34525f8c06f0abe19142af8ec517263d72117cae5045d268616c8805134104ee09d8bdf82ba044a5eec3030236450a4f5c90b13d6249a5ebc11b005129de76c8ea9071e3b1208dc11b14ed007e00f87091b7121465ef8866877f0efc654460f844a1c2223dcae709c211ea22dc45b080d15de4b3837488d711ac42845738ae615dc556860e8ceb376c33a8cee971b303c89e48eb91d610da4b3c57317b90e161c28f5e8307060c8ef85a7140121ce2328e04845f0bc48fb416d90e60244117816d008a2e8c8d986e709a2259c8624ad79d8a3b641cb8d0a90632b5c5c688311a1d2e361cb837d1a0d2b5e6848eb907163b2a439c22f0c8120c61bf8ec0893f34ec7b983891f1508be6e6816d9746127c4d78a9302da08bc4b9849f1c0a20c42ad88731216195c30688f30566452457c449f81222b5c24f89670f7511f623e898c893f2b5c048897312d2127c8594ad7812208bc0b68a9318ca0a2612f90b2845f08bc1328289147747f43dd4289845e0a2224fc12917e108be0b68a930abe25cc094822f1c0a20c4439857f093e2b943f2835c893f2be44ba89911326262c4c1898f06021654356848d093e18643309097234520c65498b27218108be0488c99012205b4549855f12e604a47cd86e70086097c5888ad710621df428482b515ca2a644ee822f131120c60488ba3152642cc8508f711796394a01bc03f006d19464188a0282db19440b68ba3135f43142bdc2650af61eea328c16d051325cc0948bf104c905b6549816d055e0bac4b98f9b17460244144899d0cfa26bc8d5855b0ca1235e1e983bd1345194635a88d70ca2189c65349af855e0bac51d4289952605b4175857f05b225cc0388cd31c0a279c80083d115f21bd424184b30f3a1f346c98b8d17ae26bc144897c99a72a4c0b682af05d6024451dc9e1019e163442184cf20c22d4414143bf8a7e2c0451d416d81222e8c1df867d133a15fc16c8973152601c415782ad0ef6097c850816c99532c044c74ca7855a1df454c905901de262264cc25f16650efe0488a9312e604a42af84651c0a033c49c8e53077e3d72632c56b18c9322e8e8868098df125c8ac849298cb2ae45fcc7ff15292fc68aa8bb688d72fe48838d0e816305ec23580b117e12fe61c18bf895f32be44aa4c19946e33fc1c28e3897f30e2c6824147828e0a7a557c257155d2fb63148a3e97af40044938b8d13b12ef64c78bd7147510f64c5843d130d265e4cb8df2972f32a47624b679ea2365c20e8fae96bb0a3445c4a8597463e6c5428e04806f00dc01d8cd6965f1a5c2f989b095ef3e6c5d1867f150a1a6c672440b88163e924d0c98913a60b6c490455b8a062c9c2ad416d91e6279c80089a1127e05b448549a191e6279c80089a105122bda479c8f3131108be11790da963726c41dc4b1794d20a0a588c9e10b19285e50b8984961b45445394b018a7a14e44c84af9927e0a244a14af7924e255451e89ef037a04b424583e695db28f421a89ee95af46b403091ab019e0a02557c1ff09d51df6270877c953310dc219848f080d277620489dc952701bc04845cb80de00742e54a8d89ea089460d43a780620e9a00bc67f002d020611180808d5f0f7c357433386aa0cca544d1a715111a1626886849023166c4084a6d891a449a3f1c4e10fc5206e33f8a6c8ff319fc3fc420f841e206a53fc1c1200d29ae01f916c880b115c20f84d106ea008426984048cc7079455741798cc605e2468c1bd11a10266185809887d30c041f4477b8ade1dea040c0310101204635b881084df120c1374a3f983229aa51bce2d1c560dfc67d49739d52342c1c88ec486f70dec243897292d725b41bd896a934b010c15a492385c222f2338c6711ea635241c88f8e90c73d3c7aa841b1af90b7616e8aec90bf01bc00e8c6484b33d4c7a183931e9d054e4578287136d050686f8f9b02fe2aca037d19900dd023e5438aa080df023c12c806f02a645f486f917480df0504047806f05af0bac2d941418282098c16b485587323b1a425c223196520c6241848112c90b5e16b85cc8d5716b43558a3e902b0b4c60c8a6282d705ac4c642d7811e09640378141017a02ec54c8a63211a45fc12e90b116b20b5c5e38af71dca48ca0a0c14102011b1e8208cc2859f322c0ea82ce858711b4235841f092d050612c8ba305860504037808f0b9a45d443785891b9a0b5c5e38af706e611944c283bf9ca61cdc5868871044a3d42161d0b10282078612f85cc828304040a085c904b2171c0dd8af70b1616248ba8ae10a6601bc04781e1109620c416b86130c5a008c157867d03ae0b6415688551b3e10dc23786c7102907860a085c904b2171c0dd8af70b16)) (q (ReplayFast.packedGroup 6 0x102e2058f548c5f1a3c34a869b0c5d03c605b80f090fb11944fe48278ade2b6a206c40d1e99207e6288cf1073637ea236ca8708d91e8645f8485110d02ae1ea83190f41029e05380aa902f0b7c4e64197904e205c40f40d9832e0cfc00c80d90e523fba3c6c9231125189616f89d28377323c4458efe8317062c0dd806f003a1e344a3445b8c4a116a426cfef02de036419f424592320b6c4e64233958629f20c5c1bb00de00744a681bb0aaa062a0ddc84d00de06ec12282331126098c55a484d90fa06ee11e884d0316171c2e481bb15892136426823d142d0eee04f83ba9357310c20e8cc693532fac66f4957992e039468f418d80de00740c6484d9812214409f806f0db2213411e889490a3098c18a484d909a255c1c8885092af308410b8cf89123226c442889f086a22424a3c23d0315222e1a38f0890fb09140c5482d928e23fc16f8956904f3c0c4168c8890070f541e8889a84b309641c6838f1f5106e605481b8863f209c18f83991005209e7828f2907023c52370c1c7038221f20c5c18b0b99101e2198441080d0c7e78083871df5073e56380be82a7054c4c2418b8dc2062c35b806f003a209a0c5c6e11116141c037801d22fe1e942ae907314ca148c18f90031fc6073c008818a91171b8435b854722fe01bc4458527040a006449e90c491170c543f2888b142d268603d890a839f1adc0e78283035212f4247866887cb303427583e514850b864c4892105c2287a406cac31019248e491887e90e7168458646e190e601bc00e86b3104d05960c88b4702ca0394370494984ba4282439c873142e05ac037811f11260f7c4c88b4b0f3a1bec49f8983159a264a445cc9316b22b1416a852521a921ce8bf80510aba41cc28885251d36323c71382171c6e3c940288dd309f600c41218267111621cc8018d19218a0e2c0578f0e90e73c246478eff068e2612116c221045a315a428cc8d042e3892426ce911912085c71148418a0e2cf2033c067032d1fde7c78d3b073e3e2a2c3c58703bd05fe00d817e854b142c15245798af219a229dce430a750f160eb83c50a41115629284548eb7452c10d46e7a19629fa158ce9b109a35b208fca23023e288c11682b08dc30e7464b46c1996637cc7c786c11c811a761dc80d9217d089e6df8c75044e3a5a09fd049027e3a5a10dc21b129119d628390688aeb18b416a453b99260ce4564852d05a9117e44a83d91331116e313833e889b49142268cc3069e325a226c35506a23d42216c3831ef510460738894880f10cc21b843f04e905fe00c817f00d10b4631682d087bb462c3df43c58aea15e4552434382264422181c13918150ac663b82271b81086e626821a854b10a418f422fa02e350422284470a5e2f4a08fc11f18b1086e10d8c58841f0e7c662416f93620eca0b6c595137105062ef83ce8137281c29d8a0480bf05ec58e405d966219d200fc16d21be018c0488041003e1a8402e803d06061a74182805f00de0504702809b041e235c5e18b95130e0cac4be898b057211348ea8b8681370244037801f060a05040b690df1c0a018c02086a100ba0c0c05982f10c6e026c570919d235d026e01e8bb1013604cc59d850103d60c64158820d0e2a235c3de8b8723622fd20a0c16d21be018c0488041003e1a8402e830300de2db40a0820f16c6235c83c4141803e2ca40b690df00c62da40488b6d007a1a84181806f01be0bc431b814115c2203c5bd82130789050659480b31762026c0998343007e2d841588b810bb640bc62d841116ee304c5b7401f828205b4631801f15c210b40b79003054a195c117416f82da007c86f804101220504631842b076a018c570845e803f0a9400f814102da024407d90df15660104093816f00c601bc37380b3080e116c40783dd163226344c786b10fee24fa22dc16d008202440a08c630c1a01bc6078a84880f0244037855f02da437c00f806308ca26aa00fc14102da024407d90df1566318c204805f0082018c03786e71f360a9422d86371b8a1834402801f10823dbc20346c987a20f4c51a4407a0f23a446dc8e0d1d263a5c74f8a6b007e1d6c8178fed0bb21b2474c8e9508c6101a00fc64520f2007a22dc2a5028205b404890df18c61024020806300de1b9c2af8645142e007e00f8e90854b0ab40a0c45b02da024407d8141054a437c3708ab28e570f446ea46e182de05b486f806315c20244407806f21c2467402086e701662d44428805d13ce2f2c57c84831cee344a22dc0910282203c0b690df00c60a94570872b01210a960a08091101e0a921eeca8107a245544f342a5812201bc0a08873108205b486f806300be371407d8ab300821b9c7cd89ad054a26a422d89a10dc20c644c7898d07ba3d0a22dc60d08b526a62ad8314854b02440378141054a21cc420816d21be018c02f8dc501f62acc07c8f9b0c9a116c5f080ef012205b403780410dce26a4479445b886e116c21949ad854a26ae048806f02da01043738e0513530974599487382da437c031846502da01043738b9313090a960a0816d21be018c04880f900de01043738eb1054a210443985050c9a2c6c7628b390f0521ce0b690df00c63dbc68a472b8082117e37382a580de117a0a0c16d054a1cac8018141045f05b4048806f0abe1ccc0288bbb17790506048816d0e56400c269919d21c2) (ReplayFast.packedGroup 6 0x3da0bcc2df02f121961c38ce6904f2a1c4b7481f94b646fa405c1d517551b860ec8bae87c72efc6c883e324b503a607580e9185507160e286e08373209c0dc87288fff29643bdca691fe11dde5df83d91b211dce14588ac887718b421d465b9b2202dc416440d8d5a16f21fecb7904810036613800d1961005e20682ef0ab60ff42068a6b05d60bbc00e80370a162d441f58b27002e2ac45848ec51016196c0d48fef1432268c1e1889c87fb00dc285840d003a0bbc1758853002f1634593877d0d0a45bc00b4125804204941fe83748e6f0c2402a8772881b24d401b850b0e6e007c178858d164e15c43998fe3001e0a843bb833d081a3f8c007833d194a0b223bbcfe3001e4284429820516121f5c4c2833f161d1cde39b8777006d1cde39b82e9006e142c7f1800f16591cde01b87370eef37341204737846a098c12f827b0da73294339cab5115d03f647b80fc82c3058451e46459eea37d473a8f970f32362a073cc7901ce3432101c1f5040515060fa8a728a53390c3da85ec89db3f0c762448994e60822206cc771dae3ad46e08ab50361015e0ae8aba806f015c01b823b003d00de02b801f055e00da1c2c013189100de1568263081a015c5358235041614a422984ed006e01dc3228d14806f0e14340826708ca00da206c0570912022427182ad0a5215fc2328b4104c60a8420684370a82123c17b83a0881b45d420681c9076a2c5424a845707411036369840d1ca515ae0ae811c89130ab4174805714d608d429482d908ca1b3c03884e704be09fc4fc88cb103e15ac3224385a26623a201bc737006e07743878fdb070a19cc51b8777091119ce1c283790ce60e441298d28870b30641298d2b070a3cba06ac0d5077115ae48d80ff045217ec353891b010a22045b2861b02863282294c77b0a52015c4758ea10b562e646768691215615ac34b806309c61ffc5a8894d10ca1a044728a6691d71dec29480571d4216ac5cc806319aa33b42b587ff16a22534340417b82f611b2163c255058d23a647489308ef70abc02b801f0ef602240318b2709c60cf419f80d1140215bc3e782ad11d623b40ae81ab0176298491048eb839242ac6028938881b23b44fe840d10c623ac5e04407880e125a3bdc057003e0bbc3bd488b924637ca3bdc05700c61b3c66a808b00860abc559888b0ef60e82445cac9189e27f44458ec49593246c07f82290bf629347aa83911a952ace12f827a93c705744f14a6b85de007a4c0c01d08f20eba4a6c1291d4244cc03b405780ae26044a682ef00ae29ac4c04a9d990a2a6677483471dd52a1613d91f2950308dc2fc4a6b8a06155c2928ac4944718d412040ff81fe22fa13dd0a104f5260622680568677421406b80db067509ee13d8e43099e2fea210c42123b1015e4c080569393372470e821118fd26a60d484bc9303210c2ad82ef0c050e6e1cd8dc292e706b47fd420d842e083462b49358c06210a43bc15d10ed21f649a91fc88a32b64703845118bd121e64f80e51a4d0f5e5608240858f296413e420384f229ca07ecfc107b60f5c46440cd84f62f1a058cec71a7a039465a4057855e098c05880fd14d6015c06682c680af0904174805681fb097c05880fd055a09044c0827d04fe288c0d9869b139103f62438b270efa097c13180b1055a03f45e38203040a207c572801b153103f61648c4f2142390c43e80fd0d0123ae6ca8ffd1f55121e2438b2704c60ba41568209003227e440f88cb8ef61a02243c48704c625ca243c2630162097c85082ad04ce082c4658409086e123c17b87371f72121c4d448cb93fa2ad452688cb16cd03f647582f6819b072407e80cd1501015e0e481e5007a015a521c6b5180d015e02b8a4294d707246d64a238d6a0bac8168bfe935326a45118ddd1eaa39b43cc8f3a94471c2418d8deb16ae36d24d4cd550e1235f2474cff51fc90b264c282c9115d232e2dd88ca903f27e462789fc8163097c05847fd83ca00f40eb827703ea09545eb40b184c602c2369c6d307ae1ff23b1cea90e1237023a7cbdf221118d65c58bc68bdb043c80b91f28a832824501874f12950e6e3848eaa85930a34502427ba142390c3fc905504f902c613d80b1055a2c9c24b82af05de2d4416482ef05d62ac48598a2285932c242a0427b81620ab43b1849704f6125c4b5881e84f7218c4d4839b1b2a18c47d540b184f60bbc16482ad009a09ec12081e5007a138c35c82e9055e10dc219849311d223b4593877d07ea116453886350d4602c468a81f500ed0b26156827b09c60b2415789f91a290b26026824103ea0abc21b8433092623a4476845914b202c213dc27b058f2c244c2427b855e09ec1758b51144642cc535427b855a0abc2198437009a47fc27186b905e20b1c16488770bda09ec474849311da29c40588d1503fa381213dc6b9039609ec4c0c8531a2909ee4c0827a95032c9c1024a2394d642845114a6b964e080a521cb271581288e4c28fc3135b373c6df8ec9045631d24b2ca591fe1253657a8ac481ab035454e494780ca0ee2491c7091e85236e1dc80d50e51207e40f8f4e8bdb17b446d48e387a60f5444e488b87aa0f4c471474f886a27921c2c391070919ce60c839106f233f2244cf3d06fe348a121c5190485121e33984ff09ea3d6a205c40b0e9d1036243848912c9102e20584170819))) (q (q (ReplayFast.packedGroup 6 0x3e407d83430812007c0438113027a076453342d59a423b346df8ea510723b0a09ec0fb01f2044c00f80870dae18dc105856102b22b1c3c48837130204f472441b781f603e4059813314f20ad209ec4ff03ba1c543de85ff2362176477640f7803e094c2a98087011203440db80b301f604f432382d50042009c07b883d0762181458d42d584a606dc00f823b05aa297c40e91f485ab094c09e801f063e08e4306826f906e075c24b826f1d8a03a4923426f80de24a209ec253003e08ec8dd801f0476094c11c854d036e09bc20085610112021c07d82d5005213942a9831f0a6601c4607830f1682280419483b114621954352813d103e118c3d1413d889204f40d684e909ca02cc8fb88d5024e11a42378483031e1bf43b5884500de21e41ac448380de2084409882510f22e3a200c1d914be0b5660791f484df007c0688087036e03ec01080b301ee094c0448553004e09bc5a0895f076109be34d8797165d06de00f8253047606dc13782d5181e007c129826f004e2d041d884830802257a241c5530a9a280436290670ade099216ac0270c8e192c16a8a011586259c36242d5804e2072137c01f0476094c2a6855304de297c1b682d50a42007c52f8265015e303c50042d586da01bc2c6426f89ca01bc2c6922884a701bc301884315c2007c11d8315063e007c11c8089047614cc129913301a2120c93183b90d36163c03b826f10760b54052917484df01bc5df925b04de20b2241c253003e08e4899831f047614cc03883291a6601bc37a8363177e206492d425395c201bc3448603063e007c11c823b166e094c2fa869300de2f2c00f808704ca02cc07c80fb14ce2f744168bbf24b6120c33b8a4b13e5094e00f808704161a4c13280f901f63b941328a6717ba02ec129849711ca0c0c34c8a148d2709745db431f901e0c7c3fa806f0c0601bc4218264863f02ec00f806f063e297c4078688863f072434984ba84a701bc18f8b3f06c6496c1e9825311cf3d2479c83871e89094e2b2870f1fb620bc7b38e7919e62dc4129482f873220ba349c69304c603e40e4801f047601bc089811b056a239c407850515a5239e07c81c915c2007c11d823917ba01bc407848f0c061e8c929836324b60f4c91746938d2642aa3fac25d04be203c037855f0d121fd40108603039240f486247f5811229c452f80a312711e9e1c783831ebd1e5603788928047140c011856f0a4e13ac05480af0042006400885c70b92428c24485e9180217b406a8794897b123c1fa8a8f097a1a547ef41b987660ee40d981b88e0747cc4a382088ce7098c381844d0ce51c0e01b87a7046a16bc1058b970e051e9e01b82ef10ea174435b82ad055e0e8447681aa8e9b443c33e87a68e7722dc45f88ad11622c0c45046c180c64512351ce8d18da08ac6db445989fe1fd2092c2ad02490aae10588f8829b0724473412582020494846806f05de180c421825d029a1ae4155849701d23e2c7d4838f1e9d0aae09282371666423403782ef0c760ba41058409086e10cc249845907ea32ac35180770fbe1d8a0a6c12522fa444c03782ef0c06210c84684fd01660ba411b80df039204144e580c11a6a0ed48558073158a11bc34786c1089627d43a6873b029a0bf40ba81bd0555268e1c38f3a92bb161450e46098c123f8a092c2a102490f5e526888a836301bc57e80368327142c01b4125824a064c12081250c6a040413180df03620f5c65f46bd86fa3af21ebc63505de01bc03b8b41179506c631a80df07ae36fc63a8ec903623aca1ebc6350416329435e4193848218d4080826303aa45f488990d905d207241eb8105099e1364538888d18220ed40c98aa714b2268c5238b6b175a25747fe8c3293472a9c13180df134619162c28a088327107c19341258202097405d824103aa45f488990d904ce40d40fa89df2166428401485a51ee204940c984f10c8a40d4539c06f1795296e0378b1094b301bc50249df8d2e0974859492f8b6a0a4235ec06f01be28146648cf516d616d435e80551ed5248e26490111ae9245e03780368af317ac2bc86a2829b277c497814d122d0f5e88983d68e77248c1c7873b1bfd28de2688b1a8e77331439d8e50943334fc6ed4a1582360ad24a8c951048d0f2e1e58a1a89fb13f46f249b583aa01b401449a39ece32e46fc81b11f310f2e50583cb1439267e22691bf158926066d98da904d236fa4b7c399182925b65cb812908c90dde30691f6815b02b423183768d8f26d468e86c68e571cac7ae409b877e026a4b5c99b0b0a267a4a6c94d038622e2455c61b1155255e03c8c74929b0714492438d871a3aba361c1c50d851ee61c78c2c8d3f432c34f47039b823aa43dc870287f300841fc883c9247325c6ee873b1c5d23e6627876291eb45842b791ed06e512760d383e4880702c424e422d82ba2b0a113c227033708b420140938336024a477c48d07cd049624b812511c9224615780168cc7198c10447eb82ba2032381ced71c2e14643f5447792ae3aa2238cab511210dee23888ef08ee23e2074c96b12da0dea073ccc101ca3512058c0b101d2039a238c48108e223d206ec27701b908663818a148013086400448f7927a2602475c2eb17d923a633f8b16874f13fc1d346858cfe1a12465c2e9003d045e0ec811690d7075c5ea42df803a01bc43540f7804e) (ReplayFast.packedGroup 6 0x1bc00e803d0a9605742e48503011e08cc098408f8b92140c2e3806f003a00f42a5815d0aaa184485e85890e4218bc04785eb17ca02c48f581aa804700f42a5815d0b92171c281806f003a162439085e90bd62b0c0948131015218bc5f2808f016215dc0118c86826310bc19184308153172401e806f003a1c842e381290152152c098815d0bd217ac8ee910f037208f447a81e7a17a489a0dccae112063c5c6f98ec51f0a3bbc7208f4303d60a8c415413182ba171c2e4803d015206e2094c131025200f4054854b02ba17242e3806f037219f447a8c86837301bc00e8721158617ac2a581b9047a0ec41c289a501a906e6087813da2aa1c0a098c589025225142e385c902ba00f4037801d0e422b0c2f585e90152152c281862f07ca2f942bb8155034e008c367913312a104a6281803d02ba171c2e4806f003a1c8456185eb02520c8c15a412984c60e8206cc0d911b60bda054c129056e00f42a5820b02ba17242e3850300de00742c487210c5a30042f485eb15860b4c55e8a87202e0b440d391bf037208e425f910f015232ca094c2e9007902a67778f911be63e14088925e811f18bc222403d811e007c01e408f825205742c48131011e171c131813d07720ecc054845d1a2d04f634085971a2d04a609485c900de054c09e84bf035206d612f90a2827b04a4037815322aa16242e3916b15260574098808f0a06007409e8549150e124c1318312827b01bc0a99073027a2612094c08f00de06d4037808f025202443ef4129825203b20dac091158904c62e4850300de00745508abb0cbe1572047c5890a063f8c00790bd0b9201bc00e813100de2b843998ab5007a171c2e4808f097e06a41dc91dd217a123c5ad8283112a227c44c8897110a223c1de835e811f01bc5708733156a140c01e83231fc642f40078409011e11bc8ab82a5036a2d6c44a88011136227c57f8803095a3b146c48cb31a7639047c88f850f3a014c04084ff021a1bec7ff8271230a1fb20dac5890b92140c037801d0263149c839914b05d62162047c15d0a0601bc00e813116b6047c696852710da023c1bd413180de225444d889f100612047c540b18a4a019c64a83e4807b1494281855d0b92171c037801d14fa16240988bc70266062c07680b10672036454381e9157e00f2058c5030aba2834058803d83ce00f2058c64d0c46140c00e8aad0bd20f945438155141e06cc7f791eb0926102c2178a5314ae230c24080b0826714942818fe3217a003c365833f1ff606cc0da8a9b1fdd04c61828133067617a411740ed82ba2b1429285c90b8e140c037801d026215c443585e9158617ac0768133067614a43178be50e6903b65e78ac504c217b45ad8a2501da07bc1a88391185107be7a68ee9192e3d5468f811100a613fc04c91fd1e7504c65e7815d0fbe2b1429285c90b8e01bc00e85af02622d6c51280ed18d209a41ea82910e5e29f43888ac30aca325c1d38f54826309ec2e485c70a06149406685ed021e2a1411b90dd087e1b8416940ed82ba01bc00e844d0b92171c2d78bcf0fbe140c2998ac50a4a0ca47a18cb3006614042b2870f0e2a1c4c003877f0e6207bc6c48483156a0a441348e7310d617a45618f851f22293409880ec890705741308e7304d207447b991eb0ade113c27585e9158617ac7c28f91149a248a0f7ccb300a600cc03785af0dbe2ad402382611ce609a40f78095017d10b62a58246884705ec293821a841b08dc106440182ae2a121d7c0df14ce013c35f41318bb2043480487bd16fa04c42ff86a702c61fa21acc55f20e6062a045c06301150c7e075831e869b08e400f409d89ea08ac139834d01390d0e27a809d160d0c7e1a586be85ab115c289426f885a3ea2129c4fb0b0d083628385f8836f08fc00f417b8416007c548416d861a175a0acc5ab0f6a144c7f8413d84160b24899813d221e0834720413d80de1adc25f900d02a504ce899914c823b18a488d41138d6e44347e98811093a1742082c087003d03de00f8104815b2a944064027803e022412985531fc6007c11d8239063e094c07b802722ea2014299806f015a15fc0898b33023a28d408e8a7313ae26fc4928a110b32032425089ed14721bd44a981750d521c143e485bc823b29cc08e8133027a246447f85c5125504f67f58a4f02d904ce0378aed12a9047603786f5141228144fd894b090a1bfa089c0ad003e094c2a9854d00de1df443540ad863e03dc013806f04ca3fd45e58f731a760e2c7c7402784a602b407d80f90c1a1d3c12980ad0c1a03ec07c80b3003e0c7c11c80870266009c08e826f14cd009e00f80b30266094c2a980ad0c1a192c32380f70a9a0c7c043808900de044c013852112ce05ec2488bcb244d044e00f82530a9a03dc5a28553063e021c09e81d9075e044a09ec01f016604cc1298239015a183407d831f010e022411d856102b22b1c13780288227007c043808900de07640bd849309e22f2c7c540ad81ee2cdc00f82530aa6153418f8239047602b405d81b6815b29cc07d80f9003e082c8dd8343081204f40568dbf1d4a3dbc38440ad803e03e407d8a7323760d0c08980870dae0b5400f80fb01f2044c04382a70ac205644bd8ac7015a1e24272806f0b1a48ba16ac4230c4e456c53384f1186e20da09ec0f901f6007c8dd8343081218dc10582d5168a)) (q (ReplayFast.packedGroup 6 0x428412489e9024228821e5c94f144201bc1e58a1b096617144f443c78c6e248403789bb143a1ab44fe85390bba0f344e98d8318d61f740f287c32266219c505858f078e12cc20643cd819e07cc1748df110ce09f401383cc8bbb27f4490806f05c226242af807f1e46330c46582f0871335247d483891efd0dee1208635048d057e0af81630fdd05760ae837a83d305740f440ed82ba03b2056c15d015915e60ae85788baf05744a843e582ba0f9222ac15d08a905fe0ae817e878b05741e2411b82ba046a2b9c15d0ae517460ae89668b9f057460b406982ba01a22e4c15d0f01166e0ae8ac68a93057456043f582ba17aa195d14f07ea27da102c06f0d663fe4102861707aa0f0c4fd407980f22472102c6b30b9e3fe42e685490a9e2e742aa853300de007c102832b119e224a195c5cd0a6615545ce854f0a921acc7fc85cf040a166c1958fe300220124862432b8aaa007c299832b0652233c4858975130a261c03d87748657007c56285c91309081600f806f19222f1c1028ae5001e3f8c19585c9121626144c3898b00f6328a2e4cac5016a255c48e432b915e224c45088b1116a21fc195807f0ee9147e0ae82791515106624281c10fa63f4485243bf8832147a053c15d014d03d60e180f486ef004c09c83768137026c1df89848b8f117400f45bd802200842a042c780220b1a121c4f504850fce17783f28b2f0ba4873452d8f3a1bec3cd874b0a5a42921f9c15d019e09f40fa90b30b4a16a433f8b830a42296c13283f3017a299c3cb8bc8858f008416345418a822a222c3c50720e515de84580230a8d15c600f86c687d305141f4452da08a43b2217c06f0b1616243598023003a301a1c0c42f1eee0e047ca45298b3e455434e4009800e3f6c004451f882e366a279c34724b913a6283901e89b7009c08044458f6611121f3d1a307ce1f9c093874b1a6e0ad2259c95d144112b64ad8dd2839f057402481ce894f235c4e344a1943e1894490449d89f613d476f44918e2a1ef405442198432247a241c51902d9120612d8b6511fd11ee0b1846c87bb149c1ee44058f2a22721f7c61f0dfa1be43a087ab0a360afa1e7c9c513260a1c45f436790c618c420c8faa86130c2428f42a5854a354c0178c56864f101420f83270022004c23d432d9efa0e2c6a3830b9efa0e0c7a88481061616446cb430b8902475c7d7830b1f42107c870430b9bfa3df4230841506ce1764086803b039a0c2c29b83cf0e1e14443bf86bb07de013c21c832d067e3daa240cf7d070e3e9a236d1c300162a8a230c5f7088511760ae87888893008c5b94447826640e20e9c30d03a511162798750885f0e3c41743f980260fe20ebc4e903ad10b635b8ff88117011404541c5838a253206ec06501b9104601380908327162c0c9440b840e136c0ea84cf0ef60802179c9b1109907be33f87fe83af136c0f740678a4a019a0a9c1d7155d04ae1ed83c3149102d6504894b091a252c0a9806f140a1614354891d037a26dc2ca8301108e2794179866102ea0f9c3f987f10fce1f3409580b3016a1ba43a584612306280c4ce89fb09422c142ee87b087fb419412343a7890a071e3e985c507521e742bf82490df620fc132415393f2054c1d38875115e0f5c35b8a030ca20f6445789f902a60e9c43a83d70d6e280c0e38a0714121a9c259879d0df6252c4578a03038e02dc85289e487af174401185ce874f054c4fc801d0bde155417780c686f7011c0e743398d5a1aa4537425b837a06fc43f40a7814e096a197c55f212244ea189c449088e14b419e43058416007a17bc733006d0a96018803b18810a8e35b876e846708cc140c06f004619ca119c2e90046142c7f191b3001e08cc34886970d4216841fe42338a1646cc8ab873305d201bc0118233048221bc140833b0da50a06222827184be2a12119c50b2366455c399802308de0bbc17482d900de09042e8886f1446079435b8445156a329445488c9119a2c2c0e28747096107be3158be483d706cc1698bfc83d3428c140842d0411074e0e9878e83cf25543358886837313d4565832e82fb33540aac061036d04ce06780f682531adc845412586764552077cf93196a37d45798f4481db0494123401980322d2206cc15d024902c61aa8410815317643c2408fa01644bc88d403d88ca2c8c22640238b9200f4037801d0e42097c2e3815d011e12fc0d4802323ba08dc5cd8ac30bd208ec05480ed016227f415680ee81630ab460b40a9803a1ccc85e8133156a123c1dc88af11620ef439d408f8b8e17240ae803d00de00743908ac30bd2023c011823b05b2152c2aa85030a6602a406c8a871542184c0588733217a04c42378ab5117a1b0c45c40b181620ab401140b18162171c2e4815d007a01bc00e8721158617a4011823b01de305c076811391860f6452940b18b8e05742e4803d00de00743908ac3004608ec10582ad01da0f5a054c03d004608dc12f85c70b920574037801d0e422b0c2f4808f0a96140c0338639221e02a4249846d02fa0ab4887874d1d8902a62e385c902ba00f4037801d0e422b0c2f485030262079a047c03d0a9605742e485c700de0074054806f003a00f42a58a7d011e171c037801d007a152c0ae85c90a06129c3158a8702aa044c249408f8b8e01bc00e803d0a9605742e4808f015317a453e408f8b8e) (q (ReplayFast.packedGroup 6 0x22e209fc6810c3a179209ac005048104c62058b928233036411e4115834a172a089c1fd11d502063148ba680d701bc00e8a650b3e1b2c03581348017355420e8e00800b0014011800b1db23b541cc839f1d5200668468d0a8017002c00c848f0102002c00280231db212ac2168d0b07161d9c3938eba8103002c00285510046400c57d842d202500660028023213a29da005c0050aa2008c005900314ed002e00285510046082c76c8d0b1b8212ac1c5839f09ba0c8c84e8ebb1daa1c3c6b68409064e10a43bf8ecf031a3b6a002c00b046e0014011864110fa0992002c00b046e09745cd806f127a15448018019000a008c15780b501021b2c8df80e7885a101a040c5512006002c11d8ac480330ab4005c0050aaa154404084210102155425986b7004621d4811800b00321544002854b12020ad412e857d21d102062aa84b30d6e002c00c855120060014925855509661adc011800b000a15442a5806f0102125c20490030416007430384eb09ce24f42498369221e1b2c08a408189661adc811900300de007424b860709d6217c12b80b509ce08f42f68ac480331544801806f0032139c0c5400b8016008c1328555010212cc037801d0a9615440028493150e125c011868f0f76240443e90670032181c3f185f2810301bc00e854b0aa2008c005800509262a1c24b82650aaa21d410585af15c21d9c19184290022004c01582b501021a3c073814704ce044c3bb865b1a75044e2e2813f1a5d039e2cb808da3fa1902040cc31058a1722005c02304ca00142aa88750aa21adc005848f01022b843b3832315a2004c15a85c9058a15e2040c023085a20d2005c023085a09947fa909d0f750016105802302262b84846855106461d9c015909d081204642a58131000a08dc04080110b5e21940058f7b12c21bb2005c00b073e076c27d8d4b0e2a19bc3de84a503d102061508ef51b3237fc7d48d4908b23ec2002c3230b5e0ad4874856301ce002c0028d99073e337a002c165000a2f9c0b1839f1e49002e6ff839f19e100160ed873f0e2e002c3758081000a02346a440e79b2a3c846608fa91bf6039c0b184fb08d90466089909d15c21544191908d0046152c10584250c0e0abc0ab811882cb083c614411989aa04641c48865072a13ec7bc8f7b081e3612089c113055e008c462806f022608dc16c85550a660ba41568367086e0c4c0528961016a287c49088b3038601ec510816513a5044e03781130032062c2738252822701bc0ce843706ce47740898023246106762aa8347070208e4011819d04f6446431882dc833b01bc1298347127a152c1048239016a06744cf438184ba094a1a3c2530316008c03788f704dd0c4e011826e84a7008c46241e984a6132c2b1860121d23bda0c6c5d907e2113c249417f80621e4a0b2c6a719c1055e833826482a339bc73584151ac904e61c088e6811b12341294069950e11a41ff88de8033023400c80690aa2008c1328139026e080c05a91fd064611aa00cc019011b210403480230ce1006601185510472155488b80690a9600640878157011a07cc13291fd06461eea08ccc291cf632ba046c069047215540378ab51b210066037801d023202340a881571b2204e41538165031a487400c848882af323c784834706463bfa046c06f003a043c721859f023201b48f985bd060501a6037893d00de43242aa8551222e08e404f80a303d21b34034810f011a0adc0518023013e428c11c820b081242340bf820b02ad05fe0528191170a2a7c3878107054e05fc54c82971e9a0e0c7bc417fa4aa32ba0abc0b50ec502362a8802300de007405280a1004201a42aa91170a96487404684e10be20b3c8848c13034e10240ab88750719055e0878239041601bc1dd84bb221e0456562888a811b209c23940698aaa154488b823900d206a40468115014607a408cc2a72051045603790c8811b01bc49e4069808e15542a891170472152c037801d00d206b40d78115014204ec4da8029011a05fa034c04700de00740348119013e028c2cd815703d104660348a61022e00a45dc90290232152406d83128cd7003c3b342178446085c6a742c5858a0b3411e465f85da08f231cc2cd0a5e081c00d85c88c632b141b1462f80de0074532462d84ce20dc534415f847e091c030866280e701cc0af43ef80e60fba315c0730e1518960398a548c3f01cc3d6461780e61c1a0d1c0730345184e03986d08c2301cc3d7460380e61eaa2fbcaa701690e362fb8ecb071a3b722fbc5f71d4a0e4c75545f7871e21521dfc1171029034e85080d286cf218c1b383bf1b29044e08983d107aa23822eec6b11bbe3332137c5dd04dd06960118b89085e1424359806f003a193430281a4845b141411684ea881f058c086840f2385138e6018a84897b138c5938a750a0a44ec2fb84ea865712f4347832a8bff008c1f5432b8d1a0caa2fbc56d1a0117be213904e8bd71ad440345e9931a0a1c4df431d8b6a0c722eec96f13463d4a137c26f1e9d17166e88ce9072e375a18fc055063d163e1968f98824323cc4278267024114b63629046896721d41eb440d8b3e1adc1eb4089819e07cc4338b5f0d36021c04489a6879b0abc06c43cb8afe14b21e3c6a922ed04ce037802701b2157a090c3c7143e26ec09081c9207a04cc12e83f28243286c4dd894f0796) (ReplayFast.packedGroup 6 0x1c3c38880091fce38e41b08e34808f099c85f402b855a011c0158011009612aa039cc030ac1010e1fd818a805700ac28180110086012c02380730816322a039c0eb0057012c02180111a4a010c548804b0022011c36c8247128200ac10e88948057010c0238b55054e285c2d990788023010c0238101055a010c0258073002201ec19d827b05f240a2012c275035500562408121030e0582008c0470086003c008801506060ab40cb8073040e012c0158127054e0acc0c4820b004a02d411480ff056e2e1445192030bf61c543a482e28313120442982c9024205840718aa713fe0994124811f030f260c49f848b228d059e35a8bb481c7133c26c81ff05a101ee0398197055a010c153902901ba214a039c2ad00a2049c021800f002a004418182ad032e06d42408073110e22ec19888be80e7049c021800f002a004418182ad032e06841bf81b50902012c0238073143a2814493895513b201ec0ba82db0c56263c07082470aa6062461140738086068431b802b051a01cc48a82e3139e01ec1294073824e010c007801500220c0c1568197034206d4240804b008e00ac039892113fa253c03d814302ea059c31586ef01c21bec0c3407386fe06d40ce828d048a0bf42a98481047624744a5817500e6062431580e1184501ce07180e500e508ee1468637047601ec07282e70e921c540ed8cf0847714cc146863704760b9c129c7490e2a076c62c423b87c2050c0b386f30eda08ea0c4c14302ce1bbc37d81750c560304070881b0312181420b8c2e848b12048a582c9109224fc899807b02ea261c062862a833b0a3412382c91092048449f83e100f6050c257819d10d20cec55341b5890206d44f289e9115a27344f78919028601ec0b386f30eda091c4f2891900f60f8412941b5848a260a0d0c197055a003c00a80110606010c0258047024e06d412390ad0a0609942408249040e20b42508bb30916451c0d04207855a01420dac55f05921f944304197855a003c00a80430096062c20581b5054e0acc10383a5229635042618196840f40a410386291065081e0c5810f00a2285c2038aa6836b010c156840b0096062c00a858b040e103c1ac83cb03fe29f47e481b30369103e00a8589055a1122103c043055a102c025818b001e0e948a582071a8214bc0cb82b30ca5065e3f281971309102e002824687972f1c2fb43a58eb62ba21bfc853048e08f4293820886ab0bfc2f54091800a024201cca6b120d00b601c851d18a600b4675415981b60562192cb510b46169c142832486972d04539425984b248c2199c64d0abd0a8e00282a281a301bc07b80d1094d0cc6354858511dd0c7e1e58a7e84c32f1c6a183b883e312445a6415d8a0a06ba075c0230ab502c629281ae810716fc81d80f080d7140c0d7405594be03e408d405180aa323c02891b31dfe2144813405580aa3bfc0f8826301050156041806b1e4601c424d805481073c5c68c83911dfe05740358f2306fe102a035c06b1e4a014478b83971a320e3c8018efe80d73c5c0358e270a6601c402880831a3209846e982471d360ccc0668f0881073c5c059853300e23a6c0808231048e02c2035cf1706aa014c74d80eb13a2374a02acf17191e0d2c2748f0900aa01ac6e980311d36047c075831f0106130427d86d51e4a3fb419883a5081717fc787434b8696102c68c434b804640aa035cc8f00a230246308f1706963c2427484c700d6008c25c440b80a2400a203c00507f5100629381ae87f7015c85f43f18802043a1ecc62d1fe10e561858d9c87130024387432b891e0caa18ac4d909a206ba17fd1f30a3e2a120f1c3d3077a284a017c32d1f6500060e6802f03c61c3c38b86bb0dd601d4000421f843e33447048fb51dc63a0c72a803100a609a412142e1a366133c8ef42cb9006117a0f4c503048d06be2ae80050aad06860f489f081bb043c11e405780ae1adc0118005070201bc00f81a1016603740248047023e0c543c6816b07b22adc4c988fd0832242206ec5a103422b7c00280570d1e008c1c080dd062a015c2d08381000a1a3c0d08adf01ba3c5c00f806f098e455478481af0eca3c3a0d7cc8f1d3603ac002806f074a047c44b41a1800a007c011838100de2ad43c6815da056346206ec7e522a228fa02bc005003e015c011815d00ae01bc0d080db01ba47a40c541a187023fdc12e800520e601bc0288ab50f19057603790a304ca06a40d9815c80af0b2c15a80050822015c1c08505000a0d6202bc2cb004600141c085a10a0e42342c3917f0f4a157413282832266015c0d78ff5056a1fac0d0842508cd0b2e00285a105960b342e480130036452c3b3818a859b001420842cb800a104400283810b4201bc00e917f05960a0c0c581b30a0e15d2165c00507021684839858705960b34618829b161a0b8417cc25d07f50b8614d8505000a0e0413d844b054e277452e82e100a1068e0ba81a30ea60be217ec2ff05fa27321c0c38100462e721c0c5a1025d0da64888585121d0d6e66e8d7b073a363a1a3c77d09790c8e1638960859f43a416743138c261c7216ec12d08fe1772129c53304770c641ad422d909637ca107c6470ba208b201cc039006600fc60f41fd88ca373465241e9902e24620d2cf851f2210546c4419d978a26320c6d1db13850596888861682af00142e641478bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c3c581970ba6008c0538264832f007c3eb88cf032e26420dcc6650cce14b20dac4fb189506c6291806a8357308c3dc8722834b06fc0d0c0b700bd067649f848d1325065e21e890a8263082c098418998ce08c41128c5c830f1f94178805083071a3c31c417f800a14a2095c3d50255015602a801e81c7137c071403f807e05fa0b6c4d303ad05460d28498811f439c047414f8426090a0a4c96d0899050610b8ff282371a341eb410d933625ac44a894106720dac4bb40a38c0a182c40d40899a022afc618862323ed01ee27f84fb1f39017e2c283c680b7007c00182d9004e056c02f805b0176117202fc2d9004e056c07d808701f2046c533405b8176097402d801f00060b64013815b008208fc02c84e300be07ec53182d301121a6c347807a81130b645ed407ba4c6009c03d8ec5007a02d203dd0ab0695017e00f800305b20164013823f09c6498c02d8041010e01bc06f820b0412133c2888fe304c613e40ee87130e221cc47f3805f00f618dc0448545033902260a0818880f7078c1b1405f84163b142c780b503060d1202dc01f00060b64013815b01f6016404487b504ba0b6411f81f7056a0fcc8ce803d06c5016602080a511ee009c07c808701f601540ad823f08ba0974271805912623fc202cc05909b213844058a3700bd016601483730f9e2d040a7852a8007007c0208059014a23dc01380f9010e03ec028823512c2015402d82ad0005016e05281b10ad6299c26f84e509ae0dd48f08fe308c62ee486e838d08ca02d202ac0fb03b20152001c05911ee007c02882350362009c105825d00063b1424e805b00f6358c7318e571cba00ec583838f07461c3c08681971cb101ee24e80410146386c6ac8e0b1c2a00ec58383a30e1e38443bf838f00f647c470740a3893a14646b68b0701461c3c7448e8f02da0e3c77b919d1d09028e28c80a5039a2c1c387877f01463b4c18685df0e1a158c1ba844f09921024209906d1d5d028e583870f0efe00ec28c81cd0746159c1c780a31d4e0c3457840a380820c8475a8ecf081201ea02dc49d039a3b7c7308e191d1a3b446b791a10ace177c38783090efe3adc03d840920da3ab2001c059014a23dc00f8051046a258412e806f016a028c00183d31c420684733400380b223dc00f80a500a208d44b080b501460f4c0d8802700de037c10581cd00e205440c384f506920684725830d0222177c001826b1aba00ec583870f020e0a5c14c824b049a074c386814900b614543a282be80070a44396872f000e1c440ef8b07000635820d0c2691381061e0528961030d065e3bf807a830f02d41e981871b3a357c27d826919b1061e01d81db0e261cc414882691c9d054602c88f7014609740138e7f00b223dc00f80a500a208d44b080b507a6037c1058d6709ea20a4583410d881241b4157815081470974739805911ee009c00f80a500a208d40d8896104ba028c05a80df0416073403881871f0e39145f78f991b1a2bbc186810d0bbe13ec2b3803b160e07b438787130576001c3bf83090e1a1cc41278f650a360a4417a807b0b6e0d5c30f4187803e082c27a81dd00b223dc00f8051036208d438781871b1e00246ad41878e261cc427a805911ee007c0528051046a258405a81b101be082c0c38b711f120a4429c81f1055e3e720c3c7130e62060e2da8292814735cc7788e1f1de6399401d83890eb101ee8de84c90872113c51591de80b3139c00f8041010e01ec0c18ad500b20c8480184d7030d016602c80270356245c0ce407b804e016400f807b0146067412f8197034206ae43d8f02834308d459980b4832f0164013801f00f6028c0ce857f1d3a3b240cb8ebe833b163c0c4c30b1f060de47ac40a3a4c6009c03787330b1e2f2c85586911dae02d41858867046a3caa03dd263004e01bc03d873303c6163a03dc02708c90166299805900f6028c2324141869e0d24796837d1e6d028e00f84e70146280482b808701f22b540c180fb008202ec533856b1079028e00f84e70a66016403d808701f6028c11a80f90ff62e5c53580768147021c1ae823f0306390c50087b50db6485a03dc4e700b2007c051814100f606240cb83791d21065e03782f71329062600f80590146050403d806f04160de40c4823505ee38cc28c81b88313098c929407b9d8a01ec0284141814601bc0a08f0d05ee3dda0a0c0a301f6007c04380f900de01640a081d5046a3a5477d85bb0c1e24cc4b18a67025a2f7c6bc4141803e021c07c806f0a66082c11f814105ee3b020a0c5bb016a0bdc13387fb1e7e38fc2228f60814703e402c801f0afe028c0a0925300f61da20a0c0871e1a3ce47628235063a02d43fd87a6814715fc07d801f010e03e402c837d1d8a16d4929838305be299c11a856b17be046c7168f411af63b9c28c803b028101ee05a825d0cf5016602091e7031201ec00f80a301be082c028823506fa3b147b18e410b6a016487e40a3a006135c2678041064214cc1708b2301464284500832500ee0df476241898a66007c020818905c21ccc1909003099e135c59180a301164284500832500ee3b620c4c07b09ce498c3998f6d0e662dd47c7407b80f61ccc7bf407b80f6022c80184d700820c84170806315aa061e1fc8a668147018c02080a3125a02fc56a83f880f7097400f80511ce2082c11a8ebb0e86) (ReplayFast.packedGroup 6 0xe04049805d03c102be4578a03129627943738a088127252c48e89e5115e281450481c3034101c6070818501dd0176002805d002e173202ec0b5000a04a400280b521161a941238071129622bc0498a028067121406d402983b208f2012c025001200a41118c4e805326ac64b40258012002c5b38225189d002e16681d88013002c6ee4001801201c40808df300120a6405d80bd001201c406f90d304ba00040128f430a0213cc0148033023226d48f9810f079a231a019c00900e200040128f4301be14042798f62805309ec85990a11ece48543d340019d8a0974004807121a601bc06f8029211a3d0c28084f3000227ac169827b1ecd0006014806f0abe3b148468f4300660c64090880f0dea00244bc819d131e0974059800105b2058c0eb8af913ce25c40c7400180de00a42af8ec5211a3d0c0198319101e00242808307033a263c12e80b300ba279c57c8add02d205cc0b8800080bb0024038805b84f62b12019c029211a3d0c2b287170ec2140403789790abe263c004807122fa3b14059890d128200cc13080b505ba40d44cc402980de263c00480711d8a434c5dd4025a33a4234076400980123d0c0128cb31b9a41b4014841f0fed00a67a191b30a1a41b414e84311be63d0c6e691b309a2143414e8d891f0a3e443208461089e0dbc4ce8492804b00246598f432006135c082805b1be5002618b8cb3004a010407d801f01f2041405d805d0012075411a80290ad60162004c305004a098c762801f004e037c12e823f05b2000c6fb8da9130236cc6fc8009125d0176131801f004e017450c8285047d0176131810503aa016c50c4025862e009400b8670804b3b140138317004a119402e8217106901760138465003e3b1405a900b032e0702012c027036e007c0128027036e043c21c8e43133a0c1400f887102b60c5c02e8265118a02bc28982d514be113c084924f0aca1c3c3bf831707da057c7c440259c8626740879175062e049401242d7802e0cba169c06f06d10b461b38120806700cc18d41d783ae42ca0c4c18922e10b261968fac853b3d0c116829d1fc20ab47c8904f081210ac2138f8b1f0a176416482d10e663e3c2fe87d10e323e447c784f703ba37ca168cf911f0a176469d84a91be50b2631b82c88597149c1fd85588593309415fc507080106be28381ae8577091c4c8429d845a0a747a142b99d8a173412085b5131d0a767f08111055a0a6e32b8c25047e2642088c5330a0e0ab415982a7211a2b84720805119663e447778df31fba0ae42c08111243a3e12127c24f01610a661118ec4852f2adc42441eb8c8e181428f81eb07b108b6762822d1e8637cc7628ae1044a3e32113cec50446082c4d68227119e310415787bf19760adc1608537098a3202148ccdb1e39045e0158116801300243964289912626844c2428585b2000a140c027010e056c02d4275a2263c9c2eb4261a0f20ebc14d82d682330464157823c84a7391c1c58e38849f13a4335845b106509360358023164d092e00b81b683830d8c02840db8382036a122c9b30ee627ba121cec5156e021211dc1d9055e08ce28290ac845f0abc028422b800a0abc0c5805707b9087649f8287110d03de07b917d22262c4a0d1c0ff091a079a0c9c5f90435010e037893d0085053e31487be81df05d40d1904502c9036e18f843480d3005c13240378cf21a0c2e14017806e005c0348dcd050101a606d8017006e001452882e9048201a435b81290cc5036e01b8193002e003c7f1828080d3005c01b8005048201bc0c9801d043a03bc31a8e43021e0cd42bb8fcb01b61ed440d8729050201a44b990bc81df00dc10e8017000a01bc2d7820b029e1ccc23c844d01dd087601b8233002d03be32880ef081244246ca8fa71ed20d0c6fd40ef81de0e6c9088217a2aa02d20a7c017006e08cc00281fd0ca2100a029c053029d00de01b8afd1121005e1578016842735441158d6e802f085c1098016842f033401182130666005a109c01f21a50806165806f0e5504be58f86a28163141c05840cd90de04bc06380cd025e17340fe81e1942e0142066c5cd025e007c066818b0e662e4c5c4857f00de0784885847083c314ec0c3412f8b9a1624037801d03c204bc2ce8bf705e107862b881e1003e32944c241e18b9a01bc00e80cd03c229f414e875d0fae43520f0c0cd172617340f0827b14a201bc4f186b705963b1405a8149003e15fc3998470825f04bc17840cd8b9a162c5e38d41019a043c3db825502a618f41ff822e80cb0804032826082733f0c09c40dd87620372103c005068d07fe1458a13145e0f0c1af41d983b2009c27341ed84c607b20ecc1ed03b107c689990c483db07b40f8855323a22b841d041f1926a07620f6c55b03b32b8433841d78b4a303c2d4828483a7188c2f9416f89a213842b7816e838b1d0c2d891a11afd016e07c80fb14ce15ac02d419780de0a244f08bf882bf3d041ce8d38824b1a3c34a869b0c660a240af40a7814e16841c08315024a48448b58023245e42343204125814e0e040028125226642848aa87b50046131c11782d504b1029e150806f000a0abc053819702ff00145e3817e832f007c5ad82cb130a224c4d08cb2814f01bc0e59211032e0c540538ee5211a098c9174197885e0812053c00500de3b140a380b5038a0bc418a86ab096a)) (q (ReplayFast.packedGroup 6 0x37a144c00105110876000821c848b000412242438002090a14bc001052d068e00083b682df00040d1401d803a05ba179c00117a106e600e81b885e30004276401580020052107c01d041d051e000814685cf00745ec42e3800212020e7c001039d0b8600083ce85bf000420242dd80022b3a12dc00104b5079e00081e682c300040b042db800245120bec00102f9022e000808a85ab000436042d3800222aa166c00107c50a66000838481ff000407f42938002196a06ac01d01a90a4600088e2850b00745214281803a0c0a13ac01d07c909ae00088dc84c300043d04259803a0bca125c0010f1908be0008b5c845700044444229803a1482113c00110ad088e0008936842f000446941fd800223c20f5c0011091078600e86c483af00043b241d5803a2a0a0e5c0010bc1072600088528387000444041c1800208a20dec0011b2106d6000893c834f00044de4085800202120cdc0011209065e0008cd4831f000448d4173803a26c20b8c0010d9d05a60008478817f000405f415f8002072a0adc0011125055e00088ac82ab0074275414f800222820a6c001112d04e600088d8826700044584125800222ba088c0011181042600088b2820b000445d410380022332080c001114903f6000888281f7000445340f78002221a068c00111f502ee000887e815f000445c4093800222f2037c001117d019600088b680ab000409c40278002079c0d180ff120a036c122401d803a000605d8027079a009c00086c700aa01bc2af40558002015405d802705d6019484680931a822d6a049c027158a0342032c0bb00020bac0578b931a8201940494001815e080400040d98bf62342068c06f01a102be05783b481a3034450240af804e040407d80af01a2072405d8027089a475c02490030b22438406c84d7083e0a8407b40af80de00040138a05077a02ba07dc0bb055e203c09940d181a2000401383c1029a27ea068cbe3000102ee000812500aa034407d81d50392009c855868f21b202ec53d827481a303ec0e48027088e108c0e480d1000103ee07d805101fa01bc4c7880f00020f4c50b40fd804e08f207dc027043503e659a89c08197009c27340978762025a063c0870a4e07aa046c0891409021e0a783dc81031acc01180c7208e4204040405981fa3b1202ac101004f009c02a8dcd04ca0004046806f106204247fa4055811a0004013806f09561a042b7888d127211d2013c01f0176015402c8027010e056c2e382b4810f023416c80031b810166000808d010e467402c82d9002e000c0884059810e007c8ce810501f203ec000808d004e0a040ad8dbb14ce15ac02c83791b79021e000815514e642ac347880f03920abc38f808d004e007c0818b9721b2021c065822f147e0d8a0aac99d0002049603784748223371c1c78dba8027008c00940bda42200d601a8023017a0c5c12c40bd8046055c1168035033a3e2a01ac035024a02f401a8d89062e008c03788dd245d02f605e80350222049614e8d88817b00d40118d53053a0c5c09280bd147604a60118264824b00d46a9829d00de237418b8023143100d604880231f1e049c01180351d8a408c5ac8df3024a0abc094822d044e088c18b84a311da495a094c10d024e01bc49e8125055e008c0948f43149a1c24562899f0a4a0cf42168c6e8253423408641259d8a008c0ab819b0249046620f91ce806b37cc65984fb1a760e74116803503be1c4c39885af1d8a03941494111821a04640118d3b022204a40aa839d15c6363a0aac119012202f41134129862e02440118d3b073a2a5a08cc119021a04460888f908233022408682ad062e024405e80231a76062c0bf8119073a32b446283710522115c3bc8708823302f418b809103162f1c0118d3b073a30e2048c06f0122043205ec10d017a029c02b40bd804602f2088c11905523b14157819b000a015c0118b5904560f740888125956e242a08cc02304ca0abc02b8ae11475043601185cc819b18bc1eb408982ae008e00b806f003a1624224858b0046046404480cd021a48442cf83b903660074028843b0eed04360118119019a005c037801d0b1211242c586b7221612fc02881a7003a10ec08641198046046404481fc82371dc47ab83530a69046602e8ec4821b0d8c10c83c91b21022601180cd00460434044810e812f043c11f4089812e405c044410d802e008c11f40978882008c29880170b1602242c482ce8113005c138823e80971a5c08d40138a16458c2c6856d08a6012c022801301fa0fac00b8097049a1ad40444097848e2a4425388e30f6a025c08640df82aa2f42067c46500b902d627f81b480cb4554032408d811a000405a80cf127201bc364805c816b02344a480de811b000405a810109b601bc02e808d049637342328e430213267423a408d816a023413240ed80220efa05ac06f0002037c05a814d08e902d606f806f016a000402e83d3131e02cc07d892712aa27040de830113de28f40ba848d214a1be43a590ed04d6184c0a1814513b21b6c51340df80de00040f1805c816b01bc02e820b003e00041e883bd07a6279c057c14d1425017602e80af1295017602e80b52166428434890ab012502be02e80b5019e01bc124825d127228144f28a090b72280a049d21100010176057805d012602d400b80bd8d6e151a02ec093016a) (q (ReplayFast.packedGroup 6 0x326c720401b800e007c00886c700a6058431b898f003e005c67a8b6b0b0a3db419b8fac8023350402984e900a62e4c4c78007002e2eea003c03f0022001c302860b05521ea42b080e302a62902003c02d00221814305860d000e00fc2fa80531a82017c5c987f90d4a1ad4124801a80bf2e9432c873d04ae075201fc007003e00bc3af8010805b001c8234015802a04b449f401b82c2260c23e8fcf127d004632b8007800e0974003801f211a09ec02c400780a6006c0b08011052a07ac01f852713fe09944b48249030600b402f89ef12aa4624079800680bf014c14680f702ae16e48c48006805b0b8c016403f85c6007c0298161043600b649f815b00a6260c0d0898e80370aa4008c05300220ad4282864b0c0a031c306862d11d21fe43428561015a06cc06b824904ba097c17e801f05c607ac32e8275007e2f9c4c1801512fe056c038893e80230acc00d825d02d20044607896480370044029805f04ca00b4124825504ae0acc570850703aa2e34187881500362a2429385ef03a6055200dc127003604dc1d2801480bf00440938503157217e4544801f04fe086c09b8249002900b602981d9056609941248011024e014c016821b002a04dc6078a88805b0acc13282550022044c6a0914b005a18dc5a7840900ba2e1454e81bb03221ce4110815b17d20e74243405581760a1c489405380460812023c03503b1010602081ab072e3272020c1ab07221c8a01fc20b055e086c132851f059500ee09583c10221009e02e8000800f08bc51a4005994a0172001c25d055a011c00180cb000e068c04a82a1211a09046b6820b000a0ba454240078006032c3ef8003008e0abc15682aa800b370463b803b1d161cdc75a4003800a01540018041000e011c12e81b501660ba4029801705de0ba4151805f007d001602a80030082001c023825d036a01dc002802700bf42841a0805880ab000c0208007008e0ab412e81b501660abc17782e900aa014c00b82a305c614cc11b809d2142021407f818f0386017c02e86a70f96041204ec2e3013a02140b781e701fe063c0e1824500be1a9c90387f303820cac07c81ff0209027613e827f03661a6c365844a80ab005c03b8005046e009c850832318de015203bc2e900a7090402e8a85154d00be553805c800702fc0038047036a02cc00b82ef00060ba45e6859b02be0a8c01f82c7046a08dc017403f85fa0b8c0d3805f02de079c07f8245010a05144e081050cc2030c077402f83ee202402e4003817e014c15782d90006001c156803f039a011c105801709fa077c38787111fce005c00384fd008e0bbc05280a1013e09740da80b305b20a8417482e305fa00bc03b846f013a079c07f8245010a070c0c7805f0d4e19843f990a507560af40a1858307de176c42d870c813b16f404e869b0d2e17cc0b683f70929017e0f380ff00be091204ec017058e206c11b850e80ef029400b826e805f082c2d790a3000a40c4151813506f64334104849309e21444017811b0a85014e05f80a5002e001c5a18dfe800f42340d1809503ae011c10582ad04ba005c0298267058e08d403b82c9002e02746ff84f5160e1c3c00380bd03a23dfa05ec0171d01027604e8db1017a09446da40bd8b6a1c94397828e813b16d401d8a8c80ef075c00b839500ee13bc6aa8d670ace30f41284077988e355c6c38d69187e09ca029c04705de014c0f38047016601dc23780ff05d2091404282e303860bf402f8175028605944e080c3020901de029818f008e097405980ff02de1a9c0f382e9048a0b8c0e182fd00be4294330861b0e0218444e0826d1cf9014e0d1809f008e097400b90a3000a045403b82a3055e068c05081d7002e011c00290310586124c02482ad036a014c8708609086211040af81ce80a7068c1dd80bc808f014c8468047013a007c02ccac500b9011e02982af013a011c156801704ba06d484686cb237e09ec07381c880a703a400f8ca504ba0ab400f809d04f62f1c02c8c431aaa359c6ae8d97006209a4029405981d2097413d8bc7002e02742b88059008e007c0a481d7009206541648119043e3a046ff8e5117423dfa08cc017057103a602e809d81d20274156812f0232007c692412f802e370404e849d01d2011c156825d00920654097813121c2107c6b68b070e1e3b6c70b8ed91cbe3b5c2418ece826309ec5e3412f813a007c58780e913090276846809c82330abc47c40e99b82011c00f82ad04ba05a40da82af013a068c09780e9186a050408c8212825f11444e48119823204ba074c09f0a6e1c3c08380e902322d6c097c507009242fc0a5914b15be21cc0f7869703a619d2074cb9302620adc160812e813b005c53b4047803e0ab412e81b5013a03a40a681d71b820abc00b8177042206240238d7083133b141c986bc82ef31cc63e40479dc6398c0c48ec11c36011c3cc414d802e0e32074c19d1daa027600f82ad04ba005c07482af029a075c0d1809f044a42340178177131e428c7bd8e7d198236546fd8fab174202747268bc71ed108968468a2c829b0abc074801f055a34b421b8367131103a6157819d003e097400b82ad01d2075c8468189065a0e1c118822518a903a60ce8025086e048407481fd21461adc4d4405984020a441de83d5085a0532000c00100b10bd60008ba88027000400940df8002) (ReplayFast.packedGroup 6 0xf6c09240cd8086031c058807d003e03340038c76819b010c00f80c7016201f4064c04b010a330a063c09b1326056c4c181a5127d03166658185185d02fe31b853f017d02a678e8fb11f1218fc05440bd889e02f2061c0130fbd02fe580809a817b144c069401180222552059c011046502c60088a04815b004416b40a7802208ea052c011048902860088242813f00440b7409d8022287204dc011131d025600890ac8037004400d40918022079a047c01102c10226008820c810f004431d40858022026a040c01101fd01fe00885f880f7004425b402d802200b203bc011038501c6008808480d700440cd40658022063a02bc011225d012e008855e809300444e040438022041201ac01101a100a600889268033004451e401380323b640098ec4803300641cb8ec4803300a400c8d0b23ae009200ccec5072e0062014cec507263b52012c00301be195c3108a91057500060088000803b004400e892a804724fc0088955051a03da008c10d006a00940218089004600a402580a71062128c0084035804a010c0448023021a015c0088830804b01ac032804900ae05fc0358065009202442cf8089031600d401283b90352443410d8200804b14940588025049d01ae0328049221602440448a91040200d2032c0650219019e033807d0511019e0ad807f01750196024840d014d017e17a805987a20f54057404980b2010e044801f0006010c3598b7f00860124846818a80931acc04485770102153c3df80870c5219542f380cc80870224024804302190126044804900be00442d08adf017d017e8468a91211a01240448991199e188202ccff50251015666f84cd1b31014e57080de807f14e4356803f0f921f8489f86f0807f1b9437b80f5033e43da01ec0071a4900ee176811c805f08bc4c6402d800e088a014c02316b1009e01191d0804b192c107402183e6197a00ec585124d006e0f1803b140900560338ac4801f008c00b8193152100160028017005e006c11e8025003600540028021005e153400b85030046210c8e8877d232a003c00e836d0f6a09640368a850c4e03b4121400f8042140c002802f002e081c01191d1002a009400d8e4300b21ccc7f190bd1a76127c20f800d01ca003c0284025804611d200dc01b004300140118025002e091c00b800501be0b7432b8509004611d48e88e52800b005c0108027000a134c284850303d208fc030829905b647da002c017004e00a411f81e5002a0084011857f00a22efc166925b037a1ac41fe85c100c206340fb827100ba455401e82f3000900a637a806b0a4e14cc0108023002e15fc028800f177e0b3492d85171b0206342c991330431009e0c38021849a008c00b80210a12142c0bd847500020a6c02e8149184a07cc0c74021849a00840138029003e3292014c017004e0084126823f03f211941798ca4804f00841268023002e009c11f900b03f617b408790dd087e0b3c35c8876804f008c00b801f089a0c5c009829d052e3b12010c023004d003e2818533015e008c00b857f005a003c07e810301a2157c0d88feb037a16540478100801f008c0128021007e00a400b854d0a06008c00d823d0412003c0008fe300b100a601191f3005100fe55980170042140c011915505e21df40f68059217a0ddc7f14021802e00bc1038021181e0472010c6290a06008c00b854d157a0084039833f19260d3401f811708ea090a010c017040e303c3148abd0046008402982f1179602140238ab680a7005c6078503004647441d940218046005c01582db077e008406a82f117960a7418b8058807f390c2f6836d21d100be0118024805b008c31b89348053005c0144025800e000200dc02303b100560118000802300544ba801b004a00441704025802a24fa00dc015130500460ba8661003606fc003801513221a9c145898f0046030c485869f028e10b44c385990c4a25f400886f91599004600389910d4e1d2c00891830c320a540cc898a803700540e582de802b085c01180150036250c17089b30dce051c21689b9018a00940df805d016e2b3403e868a804b0f2402e401b829e0056003828705c208740ab80930d4e19840ba801504561864008879b0036089c0a382610961006e1438217004610b4099825b07d2015200ac21d050e055c0ba82e10cc2001c04986a7042e008c12d8055002a07f400d8147085a0cac0998065019205e407d85e30542066200dc15704c2036a00ac6a701b1004633083010e96180c13690ec800f014c0e48007055e014c0b0801500a6004400d803f08de00b4003801705d629ac132850f05c600bc12b82851a8244cc5c9893f13061e0c0e3898c802b00b400d8011000e005c029805f0812099401281eb0492005202fc0530022006c01f81210866001c327802d0036004400b80530f7615cc22b805f0b5627542e7866880bf005c10a403f886e0b42016c003000d006e15680068023001c175831700a600448aa802d00362f2c116401b805a014c00d800700222e7c00b908d130609940b0893f04920ea44c6402d8036141c016862d00a61a5c0038ae10c920abc00b8b2b03d64234150826512d217cc124841f02420c4400a402d80a6001c00d85071502014c003801b0022455457082af0c9e0c5c00b8267050606a425f805d17962bfc116829d054a01ec0ef870f1ec6)))) (q (q (ReplayFast.packedGroup 6 0x4c00d8246805b003c087902900360bfc059402980520e3c6c440299afa0066009801b001a091a009c013002e000c3384013855a004c00b802f0026006400d800d19850066001820b153e1c3c083801300360ba416c800f055e009c2da82e30022006417e80430062310c014841f10ba32f40168cc7190a1d5c3ed818101c2050c1894029813a04b40144031803600c4062866f016e30aa018cc1d073e3112013c01b18ed004e001800d002e004c7d6802709ea005c0098ed9001e00cc018803901ca02ec77a8f7f0216026403a805c80630abc105803103b61c3c3bf800d0036005c193803901ca33247d88fa306f602f42214039802e3522013c2af002e004c105803103b61c5c375800f006600e477a8fb11f52042c0134039802e004c6a44033802e3664009c013006600346a380e500de16140214013855e082c01881db0e1e041c00b800f0072004c2da806900220064124804301ca29b468880b91642015201cc4fb041600c403491fd04ce004c2da8c1a8067003476b402f80363312016c01b1851009e20d91c6801f00dc007800d003619b200fc01b0159003e15382a9001e000c0078027003e017461d8c50803f098c12e85b10e2a1ef42808037063205a401680bb07aa006c11e8247003e0282016c01b152e0e3c55b402780363aa4013891d001e097402d8070804f1f0464b402380ba02c43228ed8803f006c0f9827b23ee228c2ea8569010d003e150800e802b02fc016400f8036007c002800f006e005412380ad0bd6277406e8ac50e11003e00d800e802b007c002801b006e091c0568c0f148a07842f58ea90ade005402e401f8036009c08f84fd0956017418c8051003e0d4401140278036325c3e084770175003e1058a910a06003a011cd3b06b6039423d401f80360104391401b8036002c16d8061055a06da00dc023008a007c1828037046a005c005817105e6333c8d9804f016a13440ee870f1fb6032c13281f1218a3fd400d82670b1e34ec55582528047007c01b800b02e2008c001801715ad008e11a801700ba11940318197106a15ec0f8401f80a6007c171800b02fa06dc0118171006e009423280271c86025c8f98a8502b2097c1959121094220b405581bc804f402c23280970f522e5c0408091014a019404f86a707ce15fc4d7402580ba02c40688ec480470a640118869006e025c0be860b019e2b5c013868080470ad454a86b502ce172200fc00b005e01148d98ccf09a60ad40118169003e00946f8829e80470c14017804500be0014005800104ca008c01c823f0532080a017c3050016071438a87bd00be3d0c00284f9006e05c4000817d00ba15ec3dd88c51a7611948628ce315ce0d6c890839d075a37c405480a305250096019802480471bd404d8201005e008c4c183a7011d00ce0358081012200cc052403b8dea01ac0408091038e029201cc06b24a2024405283a7010100d60a78049138a250c0d289b2801b00345708035055e00f40594035801a47a45708317006a00e401d908d1f7200fc0af805f045a2adc033805700a1019e570803b23d20ad401f805f156e001484691d302a1015e31b82b7100a324c17281ad08aa1d241b28afe807f00d401d8c0f061e47a415a86b50ece0fd455f893a807700d417780d4807300d400691e915c200e417780368073086c01c823d121900e602e82b0806b141c570809505b2141c02b81af009614cc846806905d2092401d803f006a30346418065010202940488071007201da01ac2d9006a14cc033806f00860b4c321815722a603da01ac00d0a0e015c03289db22660a0c0608a2900ce00d438d813880cf2b8455a403f95c2030a01dd08d00d2092402582e905b214cc01d403d847a035201dca07123a28244f2894b139e00e687682fb0071003601d806d021e0afc044852723d22b8401f8c0f0bd6019c411901712be0fc4244825d00be000469d800d156e00f2033c03f23d2022415a81230be247dc28391e9011200fc15a82bf0076043c14a85eb00fe07cc000808100e201ac04880f3014900fe01d810f1c86141c03f82bf01120bfc03990170bce10940b986150372340201ec0e5017500ee283807f0076081c15f80890a4e2b841e2849b04c900ee04482bf181e47a415a8ae10a0e01fc01e803b058a02848c4805e807b022415f8c0f0a4e00f409e801a807b2b848f480891d8a2adc05d908d155100e630d8d830c861a9c00c4037806e001e003803c806f00dc02f801f010a012c0638039008600fc0584039803e0214025803900ba019c65b4039803e021402580c70072024c503803f80fa32da01cc037007202bc0b58a03007e249201cc0370b5a1bd404284b50eaa1e7c34387d90c86285c01c824a807b00dc00040398096031c357832907be01f45a5879f0ed6410c18b8464806f00dc063806700f2049201bc0c7019a00dc29e8a09024a252c0d289e4806f03340648007006e049450480d7129500de06680d10192034c003831901b200e406b808301e228841cc83830dba1b8c00f87910f8e00dc3e28a33091e330201cc0c901a60c6418b810901b600e401e40db80de03342c280c9000e03ac76c40d98192034c06680d9001603ac18b89590b0a2a5a06cc01f0192001c63d40c9803e032206bc0d10b0a020a069c0d301ab001c00940d3803e001c63840d187a6) (ReplayFast.packedGroup 4 0x5f401a80050ce100d612380df10d2025c024401f856a01140048921007a10cc00f91d2802721f43dd4011802600742da8043016e0042010c2670075003e01080348013003c004405584ce027a029c00f0959013e3fe80348093003c4cb4045801e1f52020cdf1006900fe8998034807b099c038403984ce019201bc00f179d00ce0078aea806307d401a402f84ee00d2016c257006900a612a8034804f003c6e04023801e377200fc1f3006900760078dfc8037003c6f94019801e37fa009ccf1001f00dc00c82630026006c123800d00320074007826b24ad003e009801b048e003411e8527003a003c15a815d0c96191c11485d124ad0066009800f003600bc006801904be08f4271802900ba009c00ec01d0046098c00f4023803a003c009825f0036008a00fc01d000a003c009802f040e140c15a800d003e46240ea856f0052017409f402980362b1200ec01d0026003c00d801904ba008e271823c80330064338401d8032007400d81910045007600e86450119007600c8013001e006c00e825d047a138c562401d803a0064009801b048e08f40158265147607cc13c827704ae15045ef815f005201441498a4503c100a669d83511a3d0076009800f00360ad411e801d0032008c00d8bf3005a064200ec029002600740b18050805f)) (q (ReplayFast.packedGroup 3 0x2c002c0050482009c02e8ca5048e0ba4542825d000a009c123801700220062002c005004e017438f801b003a0d3c0114005804e0174002808b00650016013805d08ca018c0028017046a065c0098264800b0024013800100a2014c01c804116a610cc2504001800e00941778005001a00040108035047a003c562835501b90086006815f004208f40078029150a2b12014c23d006209740178029005a00ac140813a805b00b411e854d001a013402782e6804308e401f9211008d0006002800d0002002c11e80210f0e2b12010c00b001a008406e8ac480431ea42f5400180b2000402a8020806b002c002c24701be) (q (ReplayFast.packedGroup 2 0x329406f8464800f0014003800d004e012402e400780060ab411f4005800a009c036805d00060ab416d8247001a00da002c003055a0b5411e4003800a000405380070006002a003c0070011002e0028001000e002c15780b2801700040028007015a09940068009046e004a004c005001a08f400f8026800f) (ReplayFast.packedGroup 1 0xa0004001804b003900160018027002a0172001c007000a000c013805d00160ab4004400b8002003403d8ac48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31512 : (runProg 6 (evenMask 217) (s31512,get4 s31512 0) p31512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z964,(R (R (R Z5712 u32 32) u96 96) u100 100),Z964,Z964⟩,⟨Z2125,(R (R Z6675 u44 44) u108 108),Z2125,Z2125⟩,⟨(R Z2990 u26 26),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z162,(R (R Z4741 u76 76) u100 100),Z162,Z162⟩,⟨(R Z1179 u88 88),Z5832,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2362 38),(R Z6811 u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3236 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4916 u76 76) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6094,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6929,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7648,Z3456,Z3456⟩⟩,⟨⟨Z676,Z5243,Z676,Z676⟩,⟨(R u38 Z1929 38),(R Z6398 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2756 38),(R (R Z7140 u44 44) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3699,(R (R Z7811 u44 44) u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4150 u78 78) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,(R (R (R Z5737 u32 32) u96 96) u126 126),Z981,Z981⟩,⟨Z2168,Z6719,Z2168,Z2168⟩,⟨(R u63 Z3037 63),(R (R Z7327 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4802 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5867 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6848,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7522 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6158,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z6997,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R (R Z7678 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z737 15),Z5288,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1950 38),Z6482,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z2841 127),(R (R Z7174 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R (R Z7834 u44 44) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4470 u32 32) u93 93) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5761 u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2230,(R Z6741 u104 104),Z2230,Z2230⟩,⟨(R Z3094 u44 44),(R (R (R Z7378 u44 44) u104 104) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z300,(R Z4860 u100 100),Z300,Z300⟩,⟨Z1369,Z5978,Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R Z7544 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5063 u78 78) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1817,(R Z6219 u82 82),Z1817,Z1817⟩,⟨Z2669,(R Z7020 u104 104),Z2669,Z2669⟩,⟨Z3575,(R Z7748 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5461 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2033 38),Z6570,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2883,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z2883,Z2883⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4548 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),(R Z5779 u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2338,Z6767,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z7408 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z356,Z4885,Z356,Z356⟩,⟨Z1414,Z6030,Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z6899,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7565 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z577,(R (R Z5153 u78 78) u100 100),Z577,Z577⟩,⟨(R u38 Z1874 38),(R Z6350 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2699 u100 100),Z7066,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3639,Z7774,Z3639,Z3639⟩⟩,⟨⟨(R Z888 u26 26),(R Z5612 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2049,Z6615,Z2049,Z2049⟩,⟨(R u113 Z2940 113),(R Z7254 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4018,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R (R (R Z5716 u32 32) u96 96) u100 100) u126 126),Z969,Z969⟩,⟨Z2136,(R (R Z6682 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3005,(R Z7292 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z179,(R (R Z4758 u78 78) u100 100),Z179,Z179⟩,⟨Z1189,Z5843,Z1189,Z1189⟩,⟨(R u38 Z2366 38),Z6819,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3242 63),(R Z7495 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z406,(R (R Z4925 u76 76) u93 93),Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6114 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R (R Z7655 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z693,(R (R Z5261 u32 32) u96 96),Z693,Z693⟩,⟨(R u38 Z1933 38),(R (R Z6430 u44 44) u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u86 Z2783 86),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3716,(R Z7821 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4209 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R (R Z5741 u32 32) u96 96),Z985,Z985⟩,⟨Z2179,(R (R Z6726 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u127 Z3051 127),Z7340,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4828 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5883,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z460,(R (R (R Z5010 u32 32) u76 76) u96 96),Z460,Z460⟩,⟨Z1765,(R (R Z6178 u82 82) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z7001,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7683,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z744 79),Z5300,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2002,Z6538,Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R (R Z7181 u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,(R (R Z7844 u44 44) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5765 u100 100),Z1023,Z1023⟩,⟨(R Z2238 u108 108),Z6747,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,(R Z7382 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z320 15),(R Z4864 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,Z5994,Z1376,Z1376⟩,⟨(R u49 Z2515 49),Z6878,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R (R Z7549 u88 88) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R (R Z5127 u32 32) u78 78) u93 93) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1824,Z6255,Z1824,Z1824⟩,⟨Z2678,(R (R Z7029 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3585,(R Z7752 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z793 79),Z5486,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2037,(R (R Z6583 u44 44) u108 108),Z2037,Z2037⟩,⟨Z2896,(R (R Z7214 u82 82) u88 88),Z2896,Z2896⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4574 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z5783 u100 100),Z1130,Z1130⟩,⟨Z2344,(R (R Z6788 u44 44) u108 108),Z2344,Z2344⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R Z7429 u44 44) u108 108),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z369,Z4891,Z369,Z369⟩,⟨(R u90 Z1422 90),Z6050,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2538 113),(R Z6905 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z7592 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z588 u44 44),(R Z5169 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1911,(R Z6366 u88 88),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z7080,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3652,(R (R Z7787 u44 44) u108 108),Z3652,Z3652⟩⟩,⟨⟨Z936,(R (R (R Z5656 u32 32) u93 93) u96 96),Z936,Z936⟩,⟨Z2086,(R Z6630 u104 104),Z2086,Z2086⟩,⟨(R u113 Z2952 113),(R (R Z7265 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4034,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R (R Z5728 u32 32) u96 96),Z973,Z973⟩,⟨Z2144,(R (R Z6687 u44 44) u108 108),Z2144,Z2144⟩,⟨(R Z3012 u126 126),(R Z7311 u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4772 u93 93),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),Z5854,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2397 u78 78) u126 126),Z6826,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u127 Z3250 127),(R Z7502 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4936 u76 76) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6134,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R (R Z6966 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5266 u32 32) u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1937 38),Z6454,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2808 63),(R Z7157 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3733,(R (R (R Z7826 u44 44) u104 104) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4214 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R (R Z5745 u32 32) u96 96),Z989,Z989⟩,⟨(R Z2185 u108 108),(R Z6731 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3062 127),Z7359,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,(R (R Z4851 u32 32) u96 96),Z244,Z244⟩,⟨(R u90 Z1330 90),Z5943,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2477 u44 44),(R Z6863 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7530 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5016 u76 76) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1788,(R Z6194 u82 82),Z1788,Z1788⟩,⟨(R u113 Z2636 113),(R Z7009 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R (R Z7736 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z749 79),Z5436,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2022,(R (R Z6550 u44 44) u108 108),Z2022,Z2022⟩,⟨Z2860,(R Z7194 u82 82),Z2860,Z2860⟩,⟨Z3774,(R (R Z7848 u44 44) u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4532 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R Z5769 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2300,(R Z6752 u82 82),Z2300,Z2300⟩,⟨(R Z3118 u108 108),(R (R Z7390 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4876,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R (R Z6009 u44 44) u108 108),Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z6883,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3345,(R Z7554 u88 88),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5142 u32 32) u78 78) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1831,Z6310,Z1831,Z1831⟩,⟨Z2686,(R (R Z7039 u82 82) u88 88),Z2686,Z2686⟩,⟨Z3594,(R (R Z7760 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5600 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2041 38),Z6598,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7231 u82 82) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3849⟩⟩,⟨⟨⟨Z141,(R Z4646 u126 126),Z141,Z141⟩,⟨Z1136,Z5817,Z1136,Z1136⟩,⟨(R u38 Z2350 38),(R Z6796 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3198,(R (R Z7463 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z376,Z4895,Z376,Z376⟩,⟨(R (R Z1445 u76 76) u96 96),Z6070,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2543 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z7615 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z619 15),(R Z5188 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1919 u102 102),(R Z6379 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),(R Z7093 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,Z7791,Z3680,Z3680⟩⟩,⟨⟨Z941,(R (R (R Z5661 u32 32) u93 93) u96 96),Z941,Z941⟩,⟨Z2108,(R Z6642 u104 104),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z7270 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4090 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z977,(R (R Z5732 u32 32) u96 96),Z977,Z977⟩,⟨Z2154,Z6706,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z7317 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4779,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),(R Z5862 u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2401,Z6844,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z7506 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4991 u32 32) u76 76) u93 93) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u38 Z1723 38),Z6147,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2598 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7669 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),(R Z5273 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1941 38),(R (R Z6474 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2826 63),(R (R Z7165 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R Z7830 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4328 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R (R (R Z5749 u32 32) u96 96) u126 126),Z1006,Z1006⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,⟨Z3073,(R Z7370 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4855 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1343,Z5958,Z1343,Z1343⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6867 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R (R Z3316 u96 96) u126 126),(R (R Z7539 u88 88) u104 104),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z5050 u76 76) u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1812 u100 100),(R Z6211 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2664,(R Z7016 u104 104),Z2664,Z2664⟩,⟨Z3559,(R Z7741 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5456 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2028 u104 104),Z6559,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2875,(R (R Z7203 u82 82) u88 88),Z2875,Z2875⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4542 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1059 86),(R Z5774 u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2327,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2327,Z2327⟩,⟨(R Z3122 u108 108),(R Z7402 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z6892,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5147 u32 32) u78 78) u96 96) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1843 u44 44),(R (R Z6330 u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2695,(R Z7054 u88 88),Z2695,Z2695⟩,⟨Z3620,Z7766,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5605 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2045 38),Z6607,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2920 49),(R Z7249 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3860⟩⟩,⟨⟨⟨Z158,Z4710,Z158,Z158⟩,⟨Z1168,Z5826,Z1168,Z1168⟩,⟨(R u38 Z2357 38),(R Z6802 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3232 63),(R Z7472 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z380,(R Z4900 u126 126),Z380,Z380⟩,⟨(R Z1471 u30 30),(R (R Z6082 u44 44) u108 108),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),Z6920,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7643,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),Z5215,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1925 38),(R Z6387 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2744 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R (R Z7803 u44 44) u108 108),Z3686,Z3686⟩⟩,⟨⟨Z951,(R Z5700 u93 93),Z951,Z951⟩,⟨Z2113,(R (R Z6655 u44 44) u108 108),Z2113,Z2113⟩,⟨Z2968,(R (R Z7276 u82 82) u104 104),Z2968,Z2968⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4006 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z965,(R (R (R Z5713 u32 32) u96 96) u100 100),Z965,Z965⟩,⟨Z2133,(R (R Z6676 u44 44) u108 108),Z2133,Z2133⟩,⟨Z2994,(R Z7288 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z164,(R Z4749 u76 76),Z164,Z164⟩,⟨(R Z1180 u88 88),Z5835,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2363 38),Z6812,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3238 63),Z7488,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4917 u76 76) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6098,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6947 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z7649,Z3458,Z3458⟩⟩,⟨⟨Z682,(R (R (R Z5247 u32 32) u93 93) u96 96),Z682,Z682⟩,⟨(R u38 Z1930 38),Z6410,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2761 38),Z7143,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3703,Z7815,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4158 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R (R Z5738 u32 32) u96 96),Z982,Z982⟩,⟨Z2169,Z6721,Z2169,Z2169⟩,⟨(R u127 Z3045 127),Z7333,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4803 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1317 90),(R Z5868 u126 126),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6849 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7523 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6162,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6998,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z7679 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z741 15),Z5289,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,Z6486,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z7176 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,(R (R Z7835 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4472 u32 32) u93 93) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1020 u82 82),(R Z5762 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2235,(R (R Z6743 u44 44) u108 108),Z2235,Z2235⟩,⟨(R Z3096 u44 44),(R Z7379 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4861 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,Z5982,Z1370,Z1370⟩,⟨(R u49 Z2510 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R (R Z7546 u88 88) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5091 u32 32) u78 78) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1819,(R Z6222 u82 82),Z1819,Z1819⟩,⟨Z2670,(R Z7021 u104 104),Z2670,Z2670⟩,⟨Z3577,(R (R (R Z7749 u44 44) u104 104) u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5462 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2034 38),(R Z6574 u104 104),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2884,(R (R Z7211 u82 82) u88 88),Z2884,Z2884⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4550 u32 32) u96 96) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5780 u100 100),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2339,(R (R Z6774 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R Z7409 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z359,Z4886,Z359,Z359⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z6034 u82 82),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u113 Z2535 113),Z6900,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z7566 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z579,(R (R Z5154 u78 78) u100 100),Z579,Z579⟩,⟨(R u38 Z1875 38),(R Z6354 u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2700,(R Z7068 u88 88),Z2700,Z2700⟩,⟨Z3641,(R (R (R Z7777 u44 44) u104 104) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5643,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2050,Z6622,Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R Z7255 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4022,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z5725 u32 32) u96 96),Z970,Z970⟩,⟨Z2141,(R (R Z6683 u44 44) u108 108),Z2141,Z2141⟩,⟨(R u90 Z3006 90),(R Z7307 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4760 u78 78),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1192,Z5844,Z1192,Z1192⟩,⟨Z2367,Z6820,Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6118,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,Z7657,Z3465,Z3465⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5262 u32 32) u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1934 38),Z6434,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2792 86),(R Z7154 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3719,(R (R (R Z7823 u44 44) u104 104) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4210 u32 32) u96 96),Z35,Z35⟩,⟨Z986,(R (R (R Z5742 u32 32) u96 96) u126 126),Z986,Z986⟩,⟨Z2180,Z6727,Z2180,Z2180⟩,⟨(R u127 Z3056 127),Z7354,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1324 90),(R Z5899 u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2454,Z6854,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z7527 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z470,(R (R (R (R Z5011 u32 32) u76 76) u96 96) u126 126),Z470,Z470⟩,⟨Z1770,(R (R Z6179 u82 82) u88 88),Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R Z7002 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7685,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),Z5307,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2015,Z6539,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3767,(R (R Z7845 u44 44) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4522 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R Z5766 u100 100),Z1037,Z1037⟩,⟨(R Z2240 u108 108),(R Z6748 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,(R (R Z7383 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z328 79),(R Z4865 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,Z5998,Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z6880,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R (R Z7550 u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R (R Z5138 u32 32) u78 78) u96 96) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1825,(R (R Z6274 u44 44) u108 108),Z1825,Z1825⟩,⟨Z2680,(R (R Z7030 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3589,(R Z7753 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z5493 u126 126),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2038,Z6590,Z2038,Z2038⟩,⟨(R Z2907 u88 88),(R (R Z7220 u82 82) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4578 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1132,(R Z5784 u100 100),Z1132,Z1132⟩,⟨Z2345,Z6791,Z2345,Z2345⟩,⟨Z3182,Z7447,Z3182,Z3182⟩⟩,⟨⟨Z372,Z4892,Z372,Z372⟩,⟨(R u90 Z1424 90),Z6054,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2540 113),(R Z6907 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R (R Z7600 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R Z590 u44 44),(R Z5174 u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1912,(R Z6370 u88 88),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3654,(R (R Z7788 u44 44) u108 108),Z3654,Z3654⟩⟩,⟨⟨Z938,(R (R (R Z5658 u32 32) u93 93) u96 96),Z938,Z938⟩,⟨Z2104,(R (R (R Z6634 u44 44) u104 104) u108 108),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4050 u76 76) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R (R Z5729 u32 32) u96 96),Z974,Z974⟩,⟨Z2145,Z6694,Z2145,Z2145⟩,⟨Z3018,(R (R Z7313 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4773 u32 32) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5857,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6839,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3252 127),(R Z7503 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6139,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6972,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3491,Z7664,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5267 u32 32) u96 96) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1938 38),Z6458,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2814 63),(R (R Z7158 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R Z7827 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4238,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R (R Z5746 u32 32) u96 96) u126 126),Z990,Z990⟩,⟨(R Z2186 u108 108),Z6733,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3063 127),Z7360,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R (R Z4852 u32 32) u96 96),Z247,Z247⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5947,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2478,(R (R (R Z6864 u44 44) u104 104) u108 108),Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5018 u76 76) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1789,(R Z6198 u82 82),Z1789,Z1789⟩,⟨Z2647,(R (R Z7011 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3550,Z7737,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5443 u32 32) u93 93) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R (R Z6551 u44 44) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R (R Z7195 u82 82) u104 104),Z2871,Z2871⟩,⟨Z3793,Z7849,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4536 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),(R Z5770 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2317,(R Z6754 u82 82),Z2317,Z2317⟩,⟨Z3119,Z7395,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z340 79),Z4877,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R (R Z6010 u44 44) u108 108),Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R Z6884 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3347,(R Z7555 u88 88),Z3347,Z3347⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5144 u32 32) u78 78) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1834,Z6311,Z1834,Z1834⟩,⟨Z2688,(R (R Z7046 u82 82) u104 104),Z2688,Z2688⟩,⟨Z3595,(R (R Z7761 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5601 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2042 38),(R Z6602 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3854⟩⟩,⟨⟨⟨Z146,Z4658,Z146,Z146⟩,⟨Z1154,Z5820,Z1154,Z1154⟩,⟨Z2351,(R Z6798 u88 88),Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R (R (R Z7469 u44 44) u104 104) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z377,Z4896,Z377,Z377⟩,⟨Z1464,Z6071,Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R Z6914 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,(R Z7616 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5189 u78 78) u126 126),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z6382 u44 44) u88 88) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R Z7100 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3682,Z3682⟩⟩,⟨⟨Z948,(R (R (R (R Z5662 u32 32) u93 93) u96 96) u126 126),Z948,Z948⟩,⟨Z2109,(R Z6648 u104 104),Z2109,Z2109⟩,⟨Z2961,(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),Z2961,Z2961⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,(R (R Z5734 u32 32) u96 96),Z978,Z978⟩,⟨Z2155,Z6710,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z7318 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4780,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1264 90),Z5863,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6845,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4999 u76 76) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1736,(R (R Z6150 u44 44) u108 108),Z1736,Z1736⟩,⟨(R u49 Z2607 49),Z6993,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3498,(R Z7670 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R Z5274 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1942 38),(R (R Z6475 u44 44) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),(R (R Z7166 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7831 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4354,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,(R (R Z5750 u32 32) u96 96),Z1016,Z1016⟩,⟨(R Z2212 u44 44),Z6738,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3075,(R (R Z7372 u44 44) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4856 u32 32) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1356,Z5959,Z1356,Z1356⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6868 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3317,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5053 u76 76) u126 126),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1813 u100 100),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R (R (R Z7017 u44 44) u104 104) u108 108),Z2665,Z2665⟩,⟨Z3560,(R (R Z7743 u44 44) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z758,(R (R Z5457 u32 32) u96 96),Z758,Z758⟩,⟨Z2029,Z6562,Z2029,Z2029⟩,⟨Z2878,(R (R Z7205 u82 82) u88 88),Z2878,Z2878⟩,Z3813⟩⟩,⟨⟨⟨Z113,(R (R Z4543 u32 32) u96 96),Z113,Z113⟩,⟨(R Z1075 u93 93),(R Z5775 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2328,(R Z6761 u82 82),Z2328,Z2328⟩,⟨(R Z3123 u108 108),(R (R Z7404 u88 88) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4882 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1402,Z6019,Z1402,Z1402⟩,⟨(R u113 Z2531 113),Z6893,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z567,(R (R Z5149 u78 78) u100 100),Z567,Z567⟩,⟨(R Z1844 u44 44),Z6334,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2696 u100 100),(R Z7061 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3632,Z7767,Z3632,Z3632⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5606 u32 32) u96 96),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z2046 38),(R (R Z6610 u44 44) u108 108),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2921 49),(R (R Z7250 u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩⟩,⟨⟨⟨Z159,(R Z4718 u126 126),Z159,Z159⟩,⟨Z1174,(R Z5827 u126 126),Z1174,Z1174⟩,⟨Z2358,(R Z6803 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z7473 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z390,Z4901,Z390,Z390⟩,⟨Z1553,(R (R Z6083 u44 44) u108 108),Z1553,Z1553⟩,⟨(R u49 Z2548 49),Z6922,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7644,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),Z5218,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1926 38),(R Z6390 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2745 113),(R Z7130 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3690,(R (R Z7808 u44 44) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z952,(R (R (R Z5709 u32 32) u96 96) u100 100),Z952,Z952⟩,⟨Z2115,Z6662,Z2115,Z2115⟩,⟨Z2977,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2977,Z2977⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4008 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R (R (R Z5714 u32 32) u96 96) u100 100),Z966,Z966⟩,⟨Z2134,(R (R Z6678 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u90 Z2995 90),(R Z7290 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z165,(R Z4751 u78 78),Z165,Z165⟩,⟨Z1181,(R Z5836 u126 126),Z1181,Z1181⟩,⟨Z2364,(R (R Z6813 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R Z7491 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4918 u76 76) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6949 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,Z7650,Z3460,Z3460⟩⟩,⟨⟨Z689,(R (R (R Z5258 u32 32) u96 96) u100 100),Z689,Z689⟩,⟨(R u38 Z1931 38),Z6414,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),(R (R Z7147 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3704,(R (R (R Z7818 u44 44) u104 104) u108 108),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4174 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z983,(R (R Z5739 u32 32) u96 96),Z983,Z983⟩,⟨Z2170,Z6723,Z2170,Z2170⟩,⟨(R u127 Z3049 127),(R Z7336 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1318 90),(R Z5871 u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6851 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R (R Z7524 u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z455,(R (R (R Z5008 u32 32) u76 76) u96 96),Z455,Z455⟩,⟨(R Z1762 u100 100),Z6166,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2623 113),Z6999,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,(R (R Z7680 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z742 79),(R Z5297 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1978,Z6534,Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R Z7178 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R (R Z7836 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R Z5763 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2236 u108 108),Z6744,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3097 u44 44),(R Z7380 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4862 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,Z5990,Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z519 15),(R Z5095 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1821,(R Z6226 u82 82),Z1821,Z1821⟩,⟨Z2671,(R (R Z7027 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3578,(R Z7750 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5463 u32 32) u96 96) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2035,Z6578,Z2035,Z2035⟩,⟨Z2885,(R (R Z7212 u82 82) u88 88),Z2885,Z2885⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4552 u32 32) u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5781 u100 100),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2342,Z6776,Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z7416 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z365,Z4889,Z365,Z365⟩,⟨(R Z1418 u26 26),Z6042,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2536 113),(R Z6901 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R (R Z7573 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z586,(R (R (R Z5156 u78 78) u100 100) u126 126),Z586,Z586⟩,⟨(R u38 Z1879 38),(R Z6362 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2706 49),Z7072,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R Z7779 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z917,(R (R (R (R Z5653 u32 32) u93 93) u96 96) u100 100),Z917,Z917⟩,⟨Z2055,Z6623,Z2055,Z2055⟩,⟨(R u113 Z2946 113),(R Z7256 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4024,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5726 u32 32) u96 96),Z971,Z971⟩,⟨Z2142,(R (R Z6684 u44 44) u108 108),Z2142,Z2142⟩,⟨(R u90 Z3007 90),(R Z7308 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4762 u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1201,(R Z5849 u126 126),Z1201,Z1201⟩,⟨(R u38 Z2368 38),(R Z6822 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),(R Z7498 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4927 u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6122,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6955 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R Z7660 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5264 u32 32) u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1935 38),Z6438,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7155 u104 104),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3721,(R (R (R Z7824 u44 44) u104 104) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4211 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,(R (R Z5743 u32 32) u96 96),Z987,Z987⟩,⟨Z2182,Z6729,Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R Z7355 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4838 u32 32) u93 93) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5915,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2475 u44 44),(R Z6856 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7528 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z472,(R (R Z5013 u76 76) u100 100),Z472,Z472⟩,⟨Z1785,(R Z6182 u82 82),Z1785,Z1785⟩,⟨(R u113 Z2634 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3545,Z7733,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z747 79),Z5310,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,(R Z6542 u104 104),Z2016,Z2016⟩,⟨Z2855,(R Z7185 u82 82),Z2855,Z2855⟩,⟨Z3771,(R (R Z7846 u44 44) u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4524 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1038,(R (R Z5767 u100 100) u126 126),Z1038,Z1038⟩,⟨Z2241,(R Z6749 u82 82),Z2241,Z2241⟩,⟨Z3112,(R (R Z7388 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z331 79),(R Z4866 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R Z6001 u104 104),Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6881,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3331,(R (R Z7551 u88 88) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5140 u32 32) u78 78) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1828,Z6279,Z1828,Z1828⟩,⟨Z2682,Z7032,Z2682,Z2682⟩,⟨Z3591,(R (R Z7754 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5587 u32 32) u93 93) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2039,Z6591,Z2039,Z2039⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4622,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,(R (R Z5785 u100 100) u126 126),Z1133,Z1133⟩,⟨Z2347,(R Z6793 u88 88),Z2347,Z2347⟩,⟨Z3188,(R (R Z7448 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z374,(R Z4893 u126 126),Z374,Z374⟩,⟨Z1429,Z6062,Z1429,Z1429⟩,⟨Z2541,(R Z6909 u82 82),Z2541,Z2541⟩,⟨Z3432,(R Z7612 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5177 u78 78) u126 126),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1913,(R (R Z6374 u88 88) u104 104),Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3656,(R (R Z7789 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z939,(R (R (R Z5659 u32 32) u93 93) u96 96),Z939,Z939⟩,⟨Z2105,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z7268 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,(R (R Z5730 u32 32) u96 96),Z975,Z975⟩,⟨Z2146,Z6695,Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R Z7314 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z194,(R Z4774 u100 100),Z194,Z194⟩,⟨Z1235,Z5860,Z1235,Z1235⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6841 u104 104),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3253 127),(R Z7504 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6142 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6974,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,Z7665,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z5269 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1939 38),(R Z6466 u104 104),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2815 63),(R (R Z7163 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,(R Z7828 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4250 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z5747 u32 32) u96 96),Z1004,Z1004⟩,⟨Z2187,(R Z6734 u88 88),Z2187,Z2187⟩,⟨Z3068,Z7362,Z3068,Z3068⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4853 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5954,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2479 u44 44),(R Z6865 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z5030 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1808,(R Z6202 u82 82),Z1808,Z1808⟩,⟨Z2652,Z7012,Z2652,Z2652⟩,⟨Z3553,Z7738,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z752 79),(R Z5447 u93 93),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2025 u104 104),Z6555,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2872,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2872,Z2872⟩,⟨Z3794,Z7852,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4538 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),(R Z5771 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2319,(R Z6756 u82 82),Z2319,Z2319⟩,⟨(R Z3120 u108 108),Z7397,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4878,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R (R Z6011 u44 44) u108 108),Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z6888,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5145 u32 32) u78 78) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1837,Z6314,Z1837,Z1837⟩,⟨Z2691,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2691,Z2691⟩,⟨Z3596,(R (R Z7762 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5602 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2043 38),(R Z6604 u104 104),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2912,(R Z7235 u82 82),Z2912,Z2912⟩,Z3858⟩⟩,⟨⟨⟨Z150,Z4694,Z150,Z150⟩,⟨Z1155,Z5824,Z1155,Z1155⟩,⟨Z2352,(R (R Z6799 u88 88) u104 104),Z2352,Z2352⟩,⟨(R Z3201 u30 30),(R Z7470 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z378,(R Z4897 u126 126),Z378,Z378⟩,⟨Z1465,(R Z6076 u104 104),Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R Z6915 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R (R Z7625 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5211 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3683,(R Z7799 u104 104),Z3683,Z3683⟩⟩,⟨⟨Z949,(R (R Z5664 u93 93) u100 100),Z949,Z949⟩,⟨Z2110,(R Z6650 u104 104),Z2110,Z2110⟩,⟨Z2965,(R (R Z7274 u82 82) u104 104),Z2965,Z2965⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4146 u32 32) u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,(R (R Z5735 u32 32) u96 96),Z979,Z979⟩,⟨Z2156,Z6713,Z2156,Z2156⟩,⟨(R u63 Z3035 63),(R Z7319 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4781,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1265 90),Z5864,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6846,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7509 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1758,(R (R Z6151 u44 44) u108 108),Z1758,Z1758⟩,⟨(R u49 Z2609 49),(R Z6994 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,(R Z7671 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R Z5275 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1943 38),(R (R Z6476 u44 44) u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),Z7170,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,(R Z7832 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4426 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5751 u32 32) u96 96) u126 126),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),Z6739,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3084,Z7374,Z3084,Z3084⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4857 u32 32) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1364,(R Z5962 u82 82),Z1364,Z1364⟩,⟨(R Z2503 u108 108),(R (R Z6869 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,(R Z7542 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z512,(R (R Z5055 u76 76) u126 126),Z512,Z512⟩,⟨(R Z1814 u100 100),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2666,(R Z7018 u104 104),Z2666,Z2666⟩,⟨Z3572,Z7745,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5458 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2031 38),Z6563,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2880,(R (R Z7207 u82 82) u88 88),Z2880,Z2880⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4544 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5776 u100 100),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2329,(R Z6762 u82 82),Z2329,Z2329⟩,⟨Z3124,(R Z7405 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z349,Z4883,Z349,Z349⟩,⟨Z1403,Z6022,Z1403,Z1403⟩,⟨(R u113 Z2532 113),(R Z6894 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z7562 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z568,(R (R Z5150 u78 78) u100 100),Z568,Z568⟩,⟨Z1871,Z6335,Z1871,Z1871⟩,⟨(R Z2697 u100 100),(R (R Z7063 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3633,Z7768,Z3633,Z3633⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5607 u32 32) u96 96) u126 126),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2047,(R (R Z6611 u44 44) u108 108),Z2047,Z2047⟩,⟨(R u49 Z2927 49),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3862⟩⟩,⟨⟨⟨Z160,(R (R Z4733 u76 76) u78 78),Z160,Z160⟩,⟨(R Z1176 u88 88),Z5828,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2359 38),(R Z6804 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3234 63),(R (R Z7479 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4904 u76 76) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6084 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6924,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R Z7645 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5236 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1927 38),(R Z6394 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2750,(R (R Z7132 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3691,(R (R Z7809 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z960,(R (R (R Z5710 u32 32) u96 96) u100 100),Z960,Z960⟩,⟨Z2116,Z6666,Z2116,Z2116⟩,⟨Z2986,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2986,Z2986⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4010 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R (R (R Z5715 u32 32) u96 96) u100 100),Z967,Z967⟩,⟨Z2135,(R (R Z6679 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u90 Z3001 90),(R Z7291 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z173,(R (R (R Z4757 u32 32) u78 78) u96 96),Z173,Z173⟩,⟨Z1188,Z5840,Z1188,Z1188⟩,⟨(R u38 Z2365 38),Z6817,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3241 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4920 u76 76) u78 78) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6110,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6951 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R Z7653 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5260 u32 32) u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z1932 38),(R Z6422 u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2775 u22 22),Z7150,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3706,(R Z7820 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4206 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R (R Z5740 u32 32) u96 96),Z984,Z984⟩,⟨Z2171,(R Z6724 u104 104),Z2171,Z2171⟩,⟨(R u127 Z3050 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4827 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5879,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6852,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7525 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,(R (R (R Z5009 u32 32) u76 76) u96 96),Z459,Z459⟩,⟨(R Z1763 u102 102),(R Z6174 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2624 113),Z7000,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z7681 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z743 79),Z5299,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2001,Z6535,Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R Z7180 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3764,(R (R Z7843 u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5764 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2237 u108 108),Z6746,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R Z7381 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z317 15),(R Z4863 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1375,Z5991,Z1375,Z1375⟩,⟨(R u49 Z2514 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7548 u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5116 u32 32) u78 78) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1822,(R Z6230 u82 82),Z1822,Z1822⟩,⟨Z2673,(R (R Z7028 u44 44) u108 108),Z2673,Z2673⟩,⟨Z3579,(R Z7751 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z767 15),Z5484,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2036,(R (R Z6582 u44 44) u108 108),Z2036,Z2036⟩,⟨Z2886,(R (R Z7213 u82 82) u88 88),Z2886,Z2886⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4570 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5782 u100 100) u126 126),Z1129,Z1129⟩,⟨Z2343,Z6777,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z366,Z4890,Z366,Z366⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6046 u88 88),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u113 Z2537 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R Z7590 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z587 u44 44),(R Z5166 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u38 Z1880 38),(R Z6363 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2707 49),(R (R Z7077 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7780 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z922,(R (R (R Z5655 u32 32) u93 93) u96 96),Z922,Z922⟩,⟨Z2083,Z6624,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R (R Z5727 u32 32) u96 96),Z972,Z972⟩,⟨Z2143,(R (R Z6686 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u90 Z3011 90),(R Z7310 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4769,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5853,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2375,(R (R Z6824 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3249 127),(R Z7499 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4934 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6130,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),(R Z6957 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3488,(R (R Z7662 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z5265 u32 32) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1936 38),Z6442,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2806,(R Z7156 u104 104),Z2806,Z2806⟩,⟨Z3722,(R (R (R Z7825 u44 44) u104 104) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4212 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R (R Z5744 u32 32) u96 96),Z988,Z988⟩,⟨(R Z2183 u108 108),Z6730,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5935 u44 44) u108 108),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R Z2476 u44 44),(R (R Z6858 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7529 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z5015 u76 76) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1786,(R Z6186 u82 82),Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z7008,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,(R Z7734 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5432 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2019,(R Z6544 u104 104),Z2019,Z2019⟩,⟨Z2859,(R Z7186 u82 82),Z2859,Z2859⟩,⟨Z3773,(R (R Z7847 u44 44) u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4528 u32 32) u96 96),Z88,Z88⟩,⟨(R Z1045 u22 22),(R Z5768 u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2295,(R (R Z6750 u82 82) u88 88),Z2295,Z2295⟩,⟨Z3115,(R (R Z7389 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4867 u100 100) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,Z6006,Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z6882,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3341,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5141 u32 32) u78 78) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1830,(R Z6294 u88 88),Z1830,Z1830⟩,⟨Z2684,(R Z7037 u82 82),Z2684,Z2684⟩,⟨Z3593,(R (R Z7759 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2040,Z6594,Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7229 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3848⟩⟩,⟨⟨⟨Z139,Z4626,Z139,Z139⟩,⟨Z1135,(R (R Z5788 u100 100) u126 126),Z1135,Z1135⟩,⟨Z2348,(R Z6794 u88 88),Z2348,Z2348⟩,⟨Z3194,Z7452,Z3194,Z3194⟩⟩,⟨⟨Z375,Z4894,Z375,Z375⟩,⟨(R u90 Z1435 90),Z6066,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2542 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R (R (R Z7613 u44 44) u104 104) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z618,(R (R Z5186 u78 78) u126 126),Z618,Z618⟩,⟨(R Z1918 u102 102),(R Z6378 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R Z7092 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3675,(R (R Z7790 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z940,(R (R (R Z5660 u32 32) u93 93) u96 96),Z940,Z940⟩,⟨Z2107,(R Z6641 u104 104),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z7269 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R (R (R Z5731 u32 32) u96 96) u126 126),Z976,Z976⟩,⟨Z2153,Z6703,Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4776,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),(R Z5861 u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z6843 u44 44) u108 108),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3254 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4981 u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z6975 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R (R (R Z7668 u44 44) u104 104) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R Z5270 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1940 38),(R (R Z6473 u44 44) u108 108),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2824 63),(R (R Z7164 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3741,(R Z7829 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4326 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z5748 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z2188 u108 108),Z6735,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3071,(R (R Z7365 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4854 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1341,Z5957,Z1341,Z1341⟩,⟨Z2496,(R Z6866 u104 104),Z2496,Z2496⟩,⟨(R u127 Z3298 127),(R Z7536 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z5047 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1809,(R Z6210 u82 82),Z1809,Z1809⟩,⟨Z2656,Z7014,Z2656,Z2656⟩,⟨Z3555,Z7739,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),Z6558,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2874,(R (R Z7202 u82 82) u88 88),Z2874,Z2874⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4540 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1053 86),(R (R Z5773 u100 100) u126 126),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2326,(R (R Z6757 u82 82) u104 104),Z2326,Z2326⟩,⟨(R Z3121 u108 108),(R Z7398 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4879,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,Z6014,Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z6891,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5146 u32 32) u78 78) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1840 u44 44),Z6318,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2694 u100 100),(R Z7051 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3613,Z7763,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5604 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2044 38),Z6606,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2917 49),(R Z7236 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3859⟩⟩,⟨⟨⟨Z154,Z4696,Z154,Z154⟩,⟨Z1167,Z5825,Z1167,Z1167⟩,⟨(R u38 Z2356 38),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3203 u30 30),(R Z7471 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z379,Z4898,Z379,Z379⟩,⟨(R Z1470 u30 30),Z6078,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),(R Z6918 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R (R Z7626 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z622 15),(R Z5212 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,(R Z6386 u88 88),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z7111 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R Z7801 u104 104),Z3684,Z3684⟩⟩,⟨⟨Z950,(R (R Z5669 u93 93) u100 100),Z950,Z950⟩,⟨Z2112,(R (R Z6654 u44 44) u108 108),Z2112,Z2112⟩,⟨Z2966,(R (R Z7275 u82 82) u104 104),Z2966,Z2966⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4148 u32 32) u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5736 u32 32) u96 96),Z980,Z980⟩,⟨Z2167,(R Z6714 u82 82),Z2167,Z2167⟩,⟨(R u63 Z3036 63),(R Z7325 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4783 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1287 u93 93),Z5866,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6847,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7511 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6154,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,(R (R Z7673 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5276 u100 100) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1944 38),Z6478,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2840 127),Z7172,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,(R (R Z7833 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4428 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5752 u32 32) u96 96) u126 126),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2229,Z6740,Z2229,Z2229⟩,⟨Z3086,Z7375,Z3086,Z3086⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z4858 u32 32) u96 96) u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1366,Z5970,Z1366,Z1366⟩,⟨(R (R Z2505 u104 104) u108 108),Z6873,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3320,(R Z7543 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5062 u32 32) u78 78) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1815 u100 100),(R Z6218 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2667,(R Z7019 u104 104),Z2667,Z2667⟩,⟨Z3574,Z7746,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5460 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2032 38),Z6566,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2882,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2882,Z2882⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4546 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5778 u100 100) u126 126),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2330,(R Z6763 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4884,Z353,Z353⟩,⟨Z1404,Z6026,Z1404,Z1404⟩,⟨(R u113 Z2533 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z7564 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z573,(R (R Z5151 u78 78) u100 100),Z573,Z573⟩,⟨(R u38 Z1873 38),Z6342,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2698 u100 100),Z7065,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3637,(R Z7769 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R Z887 u22 22),(R Z5611 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2048,(R (R Z6612 u44 44) u108 108),Z2048,Z2048⟩,⟨(R u49 Z2932 49),(R Z7253 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨Z161,(R (R (R Z4740 u32 32) u76 76) u96 96),Z161,Z161⟩,⟨(R Z1177 u88 88),Z5829,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,(R Z6805 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R (R Z7480 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R (R Z4910 u32 32) u76 76) u78 78) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6090,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6925 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R (R Z7647 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z5241,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u38 Z1928 38),(R Z6395 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2753,Z7134,Z2753,Z2753⟩,⟨Z3697,(R (R Z7810 u44 44) u108 108),Z3697,Z3697⟩⟩,⟨⟨Z961,(R (R (R Z5711 u32 32) u96 96) u100 100),Z961,Z961⟩,⟨Z2121,(R (R Z6674 u44 44) u108 108),Z2121,Z2121⟩,⟨(R Z2989 u26 26),(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31512 ok31512)
