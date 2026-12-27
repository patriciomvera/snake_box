import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 765702101975515172) (lf 57349)) (node (lf 303139) (lf 100061195714584) (lf 1098987168514834502) (lf 303139)) (node (lf 5839118407) (lf 972854491702034444) (lf 5839118407) (lf 5839118407)) (node (lf 139104396091627) (lf 1098999268176199772) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2751602697) (lf 3375485) (lf 6936741474914936373286) (lf 2751602697)) (node (lf 90068884532267569981440010) (lf 783718699776720936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131405532717255) (lf 1004423674189283364) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 8707628889501600137224) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662170764) (lf 963877534318641198) (lf 103358120001584) (lf 87970662170764)) (node (lf 62126769446929) (lf 8855301946572114755638) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 122610311200816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 7305649320498383061004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 85771570872336) (lf 945863679390810168) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 138552827412566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 1062926485121794060) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3277139) (lf 1098968476816900132) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 13825064984) (lf 1099008059235991656) (lf 88859811120685952419553314)) (node (lf 7047159879) (lf 860285395295158292) (lf 7047159879) (lf 7047159879)) (node (lf 16175194319) (lf 7231754255613330292744) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 878297594512916496) (lf 846770192460939306) (lf 10403029131)) (node (lf 4093992973) (lf 105564391079976) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020456222141603906) (lf 1004421475300212774) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 972852292208754696) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 103361072824368) (lf 14161240211)) (node (lf 12685041813) (lf 9298023806540972556346) (lf 12685041813) (lf 12685041813)) (node (lf 16644776150) (lf 105015977410616) (lf 16644776150) (lf 16644776150)) (node (lf 9445872513899808129212) (lf 7969759128750899150860) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 819734302656217104) (lf 990910671452045368) (lf 121506840682645)) (node (lf 8389107771) (lf 738665112055087112) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 972888583004946506) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 882786895388868628) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 846766896878944292) (lf 4630814725)) (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 12175256455500754599946) (lf 1004421474092253204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225898279995991998988336) (lf 7748299118475156291592) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731940485) (lf 102265520603160) (lf 93465468141610) (lf 9731940485)) (node (lf 1433647) (lf 7084369475098456277038) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 105014769614890) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284696) (lf 9002893888271801679880) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3691192343) (lf 1135020368882270286) (lf 111057654333488) (lf 3691192343)) (node (lf 31339772796967) (lf 12885590080) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 882808887433527356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 846753699786588172) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 981863889644453904) (lf 8707755018878469062716) (lf 221199)) (node (lf 1135012671898730652) (lf 972852292678778888) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449927719) (lf 129757338239056) (lf 7449927719) (lf 7449927719)) (node (lf 3375405) (lf 846758099175309332) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 945846087204864036) (lf 4765048839)) (node (lf 57727112224777) (lf 9298023790048298139676) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906463885) (lf 1004406082002976804) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 8707601867903835865096) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 1080953531236483100) (lf 8707755008982864412714) (lf 13892968591)) (node (lf 3288719377) (lf 117659421818926) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 12818251824) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 8707836055084459556872) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 16644595832) (lf 1062970465587003440) (lf 1269787)) (node (lf 31339772715033) (lf 119860592590926) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 122608700489796) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 7305793435686459179020) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 1116978477548142616) (lf 891820483728162884) (lf 1564823)) (node (lf 106115624304800) (lf 105012756086796) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449960523) (lf 990910671653404760) (lf 7449960523) (lf 7449960523)) (node (lf 3211577) (lf 8707836061681529323540) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 9002776810074652622884) (lf 155659)) (node (lf 1351843) (lf 1116992771199516696) (lf 9002983994349209714758) (lf 1351843)) (node (lf 1035945575865442498) (lf 105012756545548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177957) (lf 129757338239080) (lf 16175177957) (lf 16175177957))) (node (node (lf 92918464454789) (lf 3539325) (lf 91266444820518) (lf 92918464454789)) (node (lf 837765199679471754) (lf 9297942731852075089960) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999912930287337614) (lf 1062939679261450276) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549861) (lf 891787497708060680) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 1080971124630487086) (lf 5369167920) (lf 1543675923)) (node (lf 11289920815357025861650) (lf 12214501430) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 48934106603545) (lf 129757338239024) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719085) (lf 738667311682322444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 6715371526736136437776) (lf 1062957271447273528) (lf 51129237020685)) (node (lf 138001260109995) (lf 136355548954736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 972854492306014220) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3424599) (lf 846766893926121508) (lf 1597587)) (node (lf 96218610196615) (lf 14630469656) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094341) (lf 882810540257738772) (lf 7047094341) (lf 7047094341)) (node (lf 16040911055) (lf 7748263089678137262088) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 927848735286345744) (lf 945849385739485226) (lf 13624270987)) (node (lf 3288637453) (lf 113260972589096) (lf 3288637453) (lf 3288637453)) (node (lf 133605361377491) (lf 1098983323579875366) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393785) (lf 7231970428395444469768) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 12886237248) (lf 107757508788272) (lf 46731190542357)) (node (lf 16443138197) (lf 12482936890) (lf 16443138197) (lf 16443138197)) (node (lf 67626206978123) (lf 12818448440) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 801717702841729036) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 7084387473004291375120) (lf 1098999263142838328) (lf 121508719730837)) (node (lf 68723839311901) (lf 882810539452432392) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 1004423676739420234) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 990873288056373268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 882795692287361060) (lf 13221568645)) (node (lf 57727112241189) (lf 7084369465202851627036) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537163) (lf 122605479460884) (lf 14698537163) (lf 14698537163)) (node (lf 16175186156) (lf 6125057697579801018376) (lf 16175186156) (lf 16175186156))) (node (node (lf 1171471) (lf 117660831105048) (lf 846770193803214890) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 7084387489496965791790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 972870984376451114) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477912) (lf 891787499989942280) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429642899) (lf 131954482479188) (lf 6979977264) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 117660629778496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 945860937725395004) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 972854491232010252) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 117657408552976) (lf 990895278289190972) (lf 778255)) (node (lf 516151) (lf 1004423672310235144) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1004421478253002834) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 7748515297854340235284) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 1062939679261327396) (lf 13355786375)) (node (lf 57728185999369) (lf 1080949679992766492) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611341) (lf 891817740586237988) (lf 15906611341) (lf 15906611341)) (node (lf 16309182643) (lf 747672311913824264) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398541) (lf 837761900606865448) (lf 1062942977796210730) (lf 44533509398541)) (node (lf 35737416622097) (lf 9150666020136072118318) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441748167) (lf 107764957872176) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 666609713886167052) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 756683904919994384) (lf 1099008059235991600) (lf 3959644171)) (node (lf 66524816023593) (lf 9150666037728258162766) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 1004421477313478724) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 8117450174931155845132) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 11274616856) (lf 972885277557784644) (lf 8191210140627507527822)) (node (lf 565315) (lf 846753702135431180) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 122610042863704) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 747687701318516772) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 882795691481890852) (lf 1138821)) (node (lf 1351717) (lf 1116994970222805016) (lf 1062968266563715152) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1062926485121916940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 1099008059235991647) (lf 1957999) (lf 1957999))) (node (node (lf 92368171745412) (lf 3441023) (lf 1062940778772758566) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 8855256902879259574312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 860280998456541222) (lf 7583965263) (lf 7583965263)) (node (lf 7986667575) (lf 972852292208689160) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 12215148598) (lf 129749620293680) (lf 5570453523)) (node (lf 12550824083) (lf 119858981978166) (lf 12550824083) (lf 12550824083)) (node (lf 8120901717) (lf 882810542271004722) (lf 8120901717) (lf 8120901717)) (node (lf 141304224522429) (lf 6936723446222775697420) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736280084) (lf 9150341744470226436112) (lf 108858631045176) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 122609103093823) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 108864469794886) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 1062926485121990668) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 90166933258276) (lf 1409359877)) (node (lf 100617059360903) (lf 1117024657037197336) (lf 100617059360903) (lf 100617059360903)) (node (lf 7046995977) (lf 1004411578487455764) (lf 7046995977) (lf 7046995977)) (node (lf 1974385) (lf 9002641686692668473352) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 1062942977795948586) (lf 7453250302387237781643)) (node (lf 7315267597) (lf 117659019165736) (lf 7315267597) (lf 7315267597)) (node (lf 1089990970954113218) (lf 105014769418282) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305946681) (lf 846751503716155400) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981046450943836164) (lf 1135012670153392192) (lf 107759119401008) (lf 10182981046450943836164)) (node (lf 16443023509) (lf 131953878499386) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825607806998102042) (lf 120959097602104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007711) (lf 891789696731316236) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 8855301925681393827856) (lf 882808886426894396) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 1004411577682149384) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676901) (lf 115461539381328) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 846758097833099284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 882795693897973796) (lf 11074183301)) (node (lf 31338833174537) (lf 7084387479601361141788) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698504331) (lf 765702102982148132) (lf 14698504331) (lf 14698504331)) (node (lf 1990771) (lf 6936714436824497684488) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 136352529055768) (lf 7305793452179133595690) (lf 9731956875)) (node (lf 131403384971407) (lf 8855301942174068244526) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 1004423674591936554) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615707) (lf 8117477194329896861704) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 14362632278) (lf 990907372917112880) (lf 963870385950048390)) (node (lf 855784546461073558) (lf 138551351017536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1567303803656110108) (lf 105015977771068) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1958079) (lf 1098955282677432332) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 131951059927056) (lf 945859282820808764) (lf 1319055)) (node (lf 1564855) (lf 1062954524547579912) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 115461539561554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 9002893894868871446548) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 972867686445547556) (lf 13355901063)) (node (lf 92919873962120) (lf 131951865233436) (lf 92919873962120) (lf 92919873962120)) (node (lf 129757137682572) (lf 105014366961700) (lf 129757137682572) (lf 129757137682572)) (node (lf 112434676557187077582389332) (lf 6936741458422261956616) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072140) (lf 963862690173468712) (lf 1062942977796407338) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 102266795671606) (lf 3288670225) (lf 3288670225)) (node (lf 119311441649815) (lf 111063492804656) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329235005) (lf 7969660049559096819724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 9663873040) (lf 882808885621522488) (lf 12550643867)) (node (lf 11511308769138242404392) (lf 1117012562409111636) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942183) (lf 107759119622212) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 7969885229540465754124) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 819750793317302296) (lf 972885278631592004) (lf 2214797329)) (node (lf 1614019) (lf 891789698409218060) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1098997069152944216) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 7969741127546529169444) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 972867685371478052) (lf 1138823)) (node (lf 15369281669) (lf 12885426200) (lf 990910672257384536) (lf 15369281669)) (node (lf 4765294601) (lf 860278798225293332) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 6272523563778688778248) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 107212047581200) (lf 972868785957175334) (lf 5033271307)) (node (lf 7315267627) (lf 102265856147496) (lf 7315267627) (lf 7315267627)) (node (lf 1513271052884099088) (lf 860290894061338662) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 1098953083654111240) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 864793393975787578) (lf 103359462211632) (lf 14161191059)) (node (lf 133603213631667) (lf 9150666024534118629430) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644776150) (lf 990896933328093234) (lf 16644776150) (lf 16644776150)) (node (lf 139104127525053) (lf 6936741460621285212172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230805) (lf 8855220860888101011472) (lf 6979977272) (lf 121506572230805)) (node (lf 4362575931) (lf 860264503768612872) (lf 4362575931) (lf 4362575931)) (node (lf 7315726437) (lf 1062958370959122502) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 8707601874500905631764) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3277149) (lf 7453331372673524531236) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 8855193845887406506012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047159817) (lf 945837291984273428) (lf 7047159817) (lf 7047159817)) (node (lf 62129722499121) (lf 7231790284410349322248) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321394720907) (lf 89620666875928) (lf 882798990016839722) (lf 86321394720907)) (node (lf 7315365901) (lf 136350717116456) (lf 7315365901) (lf 7315365901)) (node (lf 51133264076883) (lf 882798991828877354) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 7748515291257270468616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85771907383428) (lf 981897981551394894) (lf 972886377069330480) (lf 85771907383428)) (node (lf 134152365310100) (lf 927847081992372288) (lf 134152365310100) (lf 134152365310100)) (node (lf 120410684874907) (lf 129755190755384) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 76972793659404) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 113259361976336) (lf 8707746011679214305340) (lf 270363)) (node (lf 12953559197) (lf 105012487913480) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820014244) (lf 122610311200848) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260711) (lf 990873288056438804) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 7969885242734605287460) (lf 2617319431)) (node (lf 26940786647049) (lf 864776895999770652) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906463941) (lf 860285396368900132) (lf 15906463941) (lf 15906463941)) (node (lf 8255332435) (lf 738665111048454152) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 8707746001783609655338) (lf 11745222795)) (node (lf 1071961176664227982) (lf 11677630510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 1062972119015325738) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599019) (lf 1062924286098538504) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 14631329882) (lf 118754235842608) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 963883575726997582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 891820491177246788) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 7748479264659274694668) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 9298239956233342550032) (lf 9002983988851651575868) (lf 1269903)) (node (lf 96716463925156082222497824) (lf 666609717040283660) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121032745) (lf 1062972121699680338) (lf 8121032745) (lf 8121032745)) (node (lf 3326259) (lf 1062930883168305172) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 1062939679261524004) (lf 13745036271621)) (node (lf 11342741640) (lf 9298239962830412316700) (lf 11342741640) (lf 11342741640)) (node (lf 44535523139655) (lf 972867685841567780) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781798484) (lf 765686708812726280) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88520417976457) (lf 1134999476013858856) (lf 97861903990832) (lf 88520417976457)) (node (lf 7583703057) (lf 7600923349557583544374) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571270) (lf 115461539381296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 738667307924226060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 6198808649475800924176) (lf 103361072824376) (lf 12550627467)) (node (lf 33539064487979) (lf 1117024657037197396) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1098986074036666436) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 945832893065330700) (lf 3293443) (lf 3293443))) (node (node (lf 12953329821) (lf 1116988373152940056) (lf 7969903275824812474438) (lf 12953329821)) (node (lf 1613893) (lf 122604942393356) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 122610311299164) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 765702100364902436) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 7969759141945038684196) (lf 155653)) (node (lf 319523) (lf 981884780365135896) (lf 7969939304621831503942) (lf 319523)) (node (lf 47834057990151) (lf 1004421473555382284) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175177963) (lf 1099000919389798492) (lf 16175177963) (lf 16175177963))) (node (node (lf 2751668233) (lf 3391869) (lf 91263223595046) (lf 2751668233)) (node (lf 102816082649227) (lf 95668786282536) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813078204559) (lf 105014367158308) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 74770549178376) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170760) (lf 981891932828155950) (lf 107756703383600) (lf 87970662170760)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 12818645040) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 738667310071709708) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944730714125) (lf 8855139796094808195088) (lf 972885277557686328) (lf 15944730714125)) (node (lf 103916399648939) (lf 131956025983066) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 108864469598278) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1098955282677628940) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335435) (lf 3293523) (lf 7231925407792333471780) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 688152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973270537) (lf 105013293023252) (lf 5973270537) (lf 5973270537)) (node (lf 16175194287) (lf 7305541231908302716936) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 882798990016774186) (lf 11476770955)) (node (lf 7315365931) (lf 8855301938875533361192) (lf 7315365931) (lf 7315365931)) (node (lf 102158438002440724053245970) (lf 1004423674323501094) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 990866690986672136) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 1135009371618508858) (lf 1062952873400696880) (lf 14161436819)) (node (lf 16443220147) (lf 8043708259921224646714) (lf 16443220147) (lf 16443220147)) (node (lf 2031833) (lf 103360468844600) (lf 2031833) (lf 2031833)) (node (lf 9335178535360133824700) (lf 765688909446594572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914654638221) (lf 100065222246416) (lf 118754235842616) (lf 103914654638221)) (node (lf 68723570860061) (lf 1004393985495842824) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 972888576562495562) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 81369229557780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 8707709969688055742500) (lf 9463472261)) (node (lf 26940786663461) (lf 8855220867485170778140) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328513094792527882) (lf 1004423673115541524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111225898279995991730552880) (lf 8117233999950018412552) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537279629) (lf 107215269134360) (lf 1062942977796014122) (lf 10537279629)) (node (lf 26941189349415) (lf 819750795330633774) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045651) (lf 945860936517435434) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477940) (lf 891787498379329544) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5838675991) (lf 117660831105108) (lf 115454224498736) (lf 5838675991)) (node (lf 65424767508519) (lf 1080969471202066496) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 1004410481660166204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 882782497342423052) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 9664364560) (lf 8707773033276978577468) (lf 778267)) (node (lf 1564735) (lf 1004421473286946824) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 134155384815696) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 7969840197942238478356) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 972867685371740196) (lf 9597689991)) (node (lf 31339370061833) (lf 927827290783072284) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906611397) (lf 882810541331480612) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 747672308155727880) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 1134996726765027356) (lf 9002902914162754109482) (lf 1187857)) (node (lf 7583703087) (lf 131953073193006) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587207) (lf 105015977410608) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 1062924286098735112) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 16912769148) (lf 1098999263142838320) (lf 3959660571)) (node (lf 66524279136297) (lf 131955220676686) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 945863680263340100) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 882782498147827724) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 819747494782369816) (lf 7969885260326791331908) (lf 1826967)) (node (lf 140750441922748) (lf 860285394758287372) (lf 140750441922748) (lf 140750441922748)) (node (lf 8255266891) (lf 1004423677678944344) (lf 8255266891) (lf 8255266891)) (node (lf 3277113) (lf 9002983966861419020308) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 801730896981262372) (lf 286739)) (node (lf 1368227) (lf 1135007169977434136) (lf 1062958370959196230) (lf 1368227)) (node (lf 963883583311200390) (lf 76972794044428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980517101) (lf 134148204068959) (lf 16980517101) (lf 16980517101))) (node (node (lf 756683911430455428) (lf 3359103) (lf 91264834273318) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 7084369471799921393704) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998050958) (lf 1062972118612672548) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 909801896485978120) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1812111379) (lf 1135014320159031342) (lf 118753161838640) (lf 1812111379)) (node (lf 12550856883) (lf 1080963973643927606) (lf 12550856883) (lf 12550856883)) (node (lf 8120901719) (lf 134153237332016) (lf 8120901719) (lf 8120901719)) (node (lf 141304224719069) (lf 8707601870102859120652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 7084306408210998558736) (lf 1098986069003108408) (lf 51131384569877)) (node (lf 138001260044443) (lf 138554572243056) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 1004421477447696454) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 8707836057283482812428) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 882795691481956388) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 16107044888) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436383241) (lf 882786897200971796) (lf 5436383241) (lf 5436383241)) (node (lf 16040911023) (lf 8117197971152999383048) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 107212048072720) (lf 972870983906361386) (lf 11476885643)) (node (lf 7315267621) (lf 8855364989270316662824) (lf 7315267621) (lf 7315267621)) (node (lf 120410953375891) (lf 105014769352746) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621122617) (lf 7305757404690416893960) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10182728842672787832836) (lf 13087801408) (lf 945863679390810160) (lf 10182728842672787832836)) (node (lf 12684927125) (lf 1135009369000935482) (lf 12684927125) (lf 12684927125)) (node (lf 67626072694859) (lf 115461539381304) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 76969572433932) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 102264245534736) (lf 129749620686904) (lf 121508719730829)) (node (lf 8389107741) (lf 882780300131205128) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 111063493050442) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 81370840170516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 7748515306650433257508) (lf 10000375941)) (node (lf 31339370061863) (lf 819740899725983772) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772278987) (lf 1099000914557960212) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541484) (lf 6272631650169745866760) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 1335320) (lf 7969840210036866383914) (lf 3154255887)) (node (lf 91277957943850287122137102) (lf 102266258800686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 1004421475568648234) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200461528) (lf 8707754990291166740488) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12282159239) (lf 136347495596067) (lf 129749620490288) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 119859653066816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1004418178241675324) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 990868890009927692) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 8855401004873196158992) (lf 103361072988220) (lf 86441664369572614215221262)) (node (lf 516143) (lf 105012488110088) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 990907379560972370) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 7969876226739257507860) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 1098968476817162276) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 1134992876326518812) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129757137682628) (lf 891802892548751396) (lf 129757137682628) (lf 129757137682628)) (node (lf 9224480056519836713138) (lf 8707610875103090622472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 864783498371137576) (lf 972870984980430890) (lf 44533509398537)) (node (lf 62126769446959) (lf 9298239972726016966702) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415315) (lf 107758515421232) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926889558125) (lf 666609714423037964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 783705503086870544) (lf 972875381952938034) (lf 6107389979)) (node (lf 66524816023577) (lf 14362001492) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 990899676537126980) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 882782499758440460) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830105) (lf 1080956277062172696) (lf 107759119499332) (lf 2214830105)) (node (lf 581699) (lf 882810539720867852) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1062968272133914712) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 747687701855387684) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 891802890870849572) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1135009369000722456) (lf 1098997064119550032) (lf 10773348921001831055364)) (node (lf 5436399685) (lf 1098983321835044876) (lf 5436399685) (lf 5436399685)) (node (lf 7584211051) (lf 1099008066416705644) (lf 7584211051) (lf 7584211051))) (node (node (lf 92368641532038) (lf 3473791) (lf 846767996390572070) (lf 92368641532038)) (node (lf 3288686629) (lf 9150404808059149271080) (lf 3288686629) (lf 3288686629)) (node (lf 5436465169) (lf 105014500917286) (lf 5436465169) (lf 5436465169)) (node (lf 16712130803) (lf 990866690986606600) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 13087719478) (lf 134148203675696) (lf 10134659219)) (node (lf 16308986035) (lf 131953610063926) (lf 16308986035) (lf 16308986035)) (node (lf 5973385241) (lf 882803389875388466) (lf 5973385241) (lf 5973385241)) (node (lf 139104664527069) (lf 8707610877302113878028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280076) (lf 9297915697060171284496) (lf 1062958370958917688) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 118760074371160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1597603) (lf 108858631249990) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 1098955282677825548) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 1062939679261130788) (lf 2483101701)) (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159889) (lf 1004413777510744084) (lf 7047159889) (lf 7047159889)) (node (lf 62129722695761) (lf 6051198663690790535176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 1098971775351783466) (lf 1155085)) (node (lf 4093943821) (lf 119858042454056) (lf 4093943821) (lf 4093943821)) (node (lf 981902380672499858) (lf 860290894329774122) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 8707709954294892953608) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981046451145187332) (lf 1135014321366990912) (lf 1062957271447273520) (lf 10182981046451145187332)) (node (lf 103366039732372) (lf 136351925076026) (lf 103366039732372) (lf 103366039732372)) (node (lf 121510733439179) (lf 12818645048) (lf 121510733439179) (lf 121510733439179)) (node (lf 974943) (lf 76971183046668) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 9150449830861283524624) (lf 7748515319844572790844) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 909832137216704520) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 122609640030288) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 882786895388934164) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 8707745998485074772004) (lf 13221666949)) (node (lf 57728185999399) (lf 102265050841116) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 1004396186398179364) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986913395) (lf 7231862342004387381256) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956871) (lf 138549404860440) (lf 882798990822244394) (lf 9731956871)) (node (lf 855780147877691534) (lf 9150449847353957941294) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 105014769811498) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615675) (lf 972852292208951304) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 14362894422) (lf 115455700910128) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 9150666030031676768320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492372788973043740) (lf 103361073111100) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445859000902036996286) (lf 7231970430594467725324) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 136349106503696) (lf 9002956967253887303740) (lf 1564833)) (node (lf 1564847) (lf 1062924286098661384) (lf 1564847) (lf 1564847)) (node (lf 7047274537) (lf 115455701016658) (lf 7047274537) (lf 7047274537)) (node (lf 3227955) (lf 972858889278717972) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 8707836070477622345764) (lf 13356032135)) (node (lf 11342758052) (lf 136349911810076) (lf 11342758052) (lf 11342758052)) (node (lf 1062970471896088716) (lf 945860936114782244) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13724936103172250681444) (lf 7231889363602151653384) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907429036952849072136) (lf 981877088682983464) (lf 1098971775352242218) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 8855274924974350483510) (lf 7583703081) (lf 7583703081)) (node (lf 135804116164807) (lf 5369225264) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 666609717644263436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1080943082922508304) (lf 891816085010481208) (lf 14698127515)) (node (lf 11511308765289750265880) (lf 16107044948) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 942187) (lf 122608700686404) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 891789699013197836) (lf 3219847) (lf 3219847))) (node (node (lf 4362346521) (lf 864786790262095896) (lf 8707836088069808390212) (lf 4362346521)) (node (lf 1630403) (lf 909832137485139980) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 1099000919121363032) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 747687705076613156) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 990882084149395492) (lf 1204359)) (node (lf 1026913085091496068) (lf 1080969471201902616) (lf 1062968266563846232) (lf 1026913085091496068)) (node (lf 5973352519) (lf 860280997248581652) (lf 5973352519) (lf 5973352519)) (node (lf 7449731119) (lf 630578717843881992) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033287691) (lf 734172510832263184) (lf 1062940778773151782) (lf 5033287691)) (node (lf 4093992997) (lf 9297996775047603634216) (lf 4093992997) (lf 4093992997)) (node (lf 1728595) (lf 882810541465698342) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 846751500763332616) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 878307492936286266) (lf 945859281344233520) (lf 12013723795)) (node (lf 133603213598867) (lf 105565599039546) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777878) (lf 1004423675128807474) (lf 1777878) (lf 1777878)) (node (lf 9445872513900345131228) (lf 7231889365801174908940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186381) (lf 9150368766067990708240) (lf 129749620490296) (lf 103914386186381)) (node (lf 35738222026781) (lf 630578720997998600) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1062972120894373958) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 765693303735009300) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3293533) (lf 846766895268331556) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1004418175557320724) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 7305577260705321746440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940491) (lf 92369915805720) (lf 891806189405798442) (lf 9731940491)) (node (lf 11068532865974057386020) (lf 138549740404776) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 48933972369477) (lf 1004410480452206634) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445145505848) (lf 7969876220142187741192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 13825761358) (lf 108858631045168) (lf 1237015)) (node (lf 1098981675118133396) (lf 113262583201856) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956933029675210) (lf 129749620613176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 1062926485121531916) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 8855364976076177129488) (lf 9002893916859104002108) (lf 270351)) (node (lf 16980123837) (lf 122604673957896) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 12818645072) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 1062930883168108564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 891802893152731172) (lf 4764803079)) (node (lf 57727649128485) (lf 105563585773596) (lf 57727649128485) (lf 57727649128485)) (node (lf 13624713357) (lf 105014366765092) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 7748371176069194350600) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 878307490923020316) (lf 9002893906963499352106) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1080959575597416494) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 1098983323848310826) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 8117513223126915891208) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054144109948558278664) (lf 16107462768) (lf 1062968266563715120) (lf 84628054144109948558278664)) (node (lf 35737953558569) (lf 13825114190) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 891820484734795844) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 7969840193544191967244) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 819740897712504856) (lf 1062952873401057340) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 860277698176778252) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820840) (lf 1098993770618060882) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359031) (lf 7969939277134040809492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677795333) (lf 3539321) (lf 1098968476817358884) (lf 1677795333)) (node (lf 1400875) (lf 6715398561528040243240) (lf 1400875) (lf 1400875)) (node (lf 61028331806795) (lf 1004421475165995044) (lf 61028331806795) (lf 61028331806795)) (node (lf 13724936103172250566740) (lf 7748398197666958622728) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 720655664502898824) (lf 878301994572759086) (lf 972875381952888880) (lf 720655664502898824)) (node (lf 35737416572945) (lf 864791189650931766) (lf 35737416572945) (lf 35737416572945)) (node (lf 8191327264458147414166) (lf 118760074313776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 738667308461096972) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 6420169578360718196752) (lf 1062952873400696888) (lf 14698111115)) (node (lf 32439015923739) (lf 119861129461846) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 1098986069003329604) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 972854491232206860) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 837769590141796376) (lf 945864778902536262) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 945860934504169484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 1062970471157170268) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 6936741473815424745508) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 765702103586127908) (lf 286725)) (node (lf 352291) (lf 12214255640) (lf 8117540278809540624454) (lf 352291)) (node (lf 127008023109831) (lf 990896930777956364) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 129755190755432) (lf 16980484331) (lf 16980484331))) (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 91264834207782) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 8855220874082240544808) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 90166933577764) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980582645) (lf 846751500763267080) (lf 16980582645) (lf 16980582645))) (node (node (lf 87970662154376) (lf 11678277678) (lf 108856349229104) (lf 87970662154376)) (node (lf 11289668611578869858322) (lf 9298023804341949300790) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973401685) (lf 129755190755376) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180253) (lf 7969732107153134878732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 9297861653864642740240) (lf 990899676335603768) (lf 18143888187405)) (node (lf 103916399583387) (lf 136354072559706) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 122608834707526) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 945832894541742092) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3342675) (lf 801730898994544676) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 136347495596056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047012361) (lf 860290892853379092) (lf 7047012361) (lf 7047012361)) (node (lf 16040943823) (lf 7453115184498247565320) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 891806189405732906) (lf 13624254603)) (node (lf 7315218445) (lf 9150449844055423057960) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020455122562727954) (lf 105014501376038) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 74773770469384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 981890282822516800) (lf 1098981670956531760) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 113262180548666) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 107764957872184) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 8707628891700623392780) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 8855256889685120040976) (lf 1062968266563715128) (lf 103914386137229)) (node (lf 4362575901) (lf 860280996443275272) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 1004421477716131914) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 945837291111579668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 9002857874867945439268) (lf 10000343173)) (node (lf 31338833174565) (lf 9297942725255005323292) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519691862294538) (lf 105013293416468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541484) (lf 8707529810309797806088) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537246853) (lf 13086916632) (lf 7231970447087142141994) (lf 10537246853)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 1004418177033715754) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284696) (lf 7969885227341442498568) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838921751) (lf 1335380) (lf 118753162035248) (lf 5838921751)) (node (lf 30239992635415) (lf 1116998268757901376) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1004413780195098684) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 891789696731381772) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 1080943082922999824) (lf 945859281344397372) (lf 188431)) (node (lf 532543) (lf 990866690986729480) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 972892981051457618) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 846758100785922068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 990882084149657636) (lf 10134560903)) (node (lf 57728186064937) (lf 113260167282716) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832672909) (lf 882795693293994020) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 747672308692598792) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175837705) (lf 783718705078321192) (lf 972870983906623530) (lf 26939175837705)) (node (lf 35737416622121) (lf 136351119769646) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426781003847) (lf 103360468844592) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 6051198665889813790732) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 16913031292) (lf 129749620686896) (lf 6107144219)) (node (lf 66524279136281) (lf 136353267253326) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 7748515293456293724172) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 864783491727163416) (lf 891820485338775620) (lf 1564815)) (node (lf 1153027620231151776) (lf 105012756152332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 118760074444888) (lf 7181262891) (lf 7181262891)) (node (lf 3309881) (lf 9003001981259928535060) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 90163711967268) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 864793387331960856) (lf 972888577166475338) (lf 1400995)) (node (lf 1035941177349128326) (lf 122604942589964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484325) (lf 134155384815720) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174032212100) (lf 3383707) (lf 972868784883171366) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 7600878305864728363048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998018190) (lf 1098983323445657636) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 74772159791112) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 927848737836482614) (lf 120952453529648) (lf 3422724115)) (node (lf 12282388627) (lf 1116992771199762486) (lf 12282388627) (lf 12282388627)) (node (lf 5973401625) (lf 134148203995184) (lf 5973401625) (lf 5973401625)) (node (lf 141304224653533) (lf 9002749775282748817420) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 92368640737296) (lf 108857020432440) (lf 51131384569869)) (node (lf 7010609527555859234970) (lf 138555109113976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 990900776048754758) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9002983962463372509196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3539287) (lf 90165322645540) (lf 1089541)) (node (lf 100616656707719) (lf 16643981336) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159877) (lf 1004410478975811604) (lf 7047159877) (lf 7047159877)) (node (lf 16040714415) (lf 630578721601978376) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 981874338628845584) (lf 990885382684278826) (lf 13624369291)) (node (lf 4094042125) (lf 11274977320) (lf 4094042125) (lf 4094042125)) (node (lf 133605092909203) (lf 122606955397162) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 846751502105542664) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981046451145187346) (lf 1080969474624847936) (lf 972885277557686320) (lf 10182981046451145187346)) (node (lf 16443220133) (lf 117660227125306) (lf 16443220133) (lf 16443220133)) (node (lf 104576584825608357357961242) (lf 118760074313784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 846753699786522636) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 864770298930003984) (lf 1099008059235991608) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 891817738707189768) (lf 12953559227) (lf 12953559227)) (node (lf 16443613413) (lf 111057654505546) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 1062930883168043028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 7969876235535350530084) (lf 11074117765)) (node (lf 26940786663433) (lf 100066027552796) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197963) (lf 860278799299035172) (lf 13893197963) (lf 13893197963)) (node (lf 17181843694) (lf 738665108900970504) (lf 17181843694) (lf 17181843694))) (node (node (lf 5301739535) (lf 1597464) (lf 846770195413827626) (lf 5301739535)) (node (lf 96218744414351) (lf 864786791604420654) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 990896932791222314) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 909801896888844296) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 136352529055828) (lf 134148203872304) (lf 14429642887)) (node (lf 93696104730988573316399126) (lf 131954281152576) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 972882535489667132) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 76972793724940) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 119856431841296) (lf 1062952873400860732) (lf 1319067)) (node (lf 1581247) (lf 74773770788872) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 990907373118521426) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 8117450179329202356244) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 945846088681275428) (lf 13355835527)) (node (lf 89464347826477860678565896) (lf 117658213859356) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120959836651660) (lf 909832139095752740) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007157) (lf 765686706665242632) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 878307491728326696) (lf 8707836073776157229098) (lf 82208726765350394861289480)) (node (lf 62125695688721) (lf 7084387493895012302902) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748119) (lf 122608700391472) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 6936642381429482881036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 819734300642705424) (lf 972875381953134642) (lf 10537361555)) (node (lf 66524279021593) (lf 1117010363385823316) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 1004423676336767044) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 8707745985290935238668) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 1116985074618007576) (lf 7969939303522319876164) (lf 2214830097)) (node (lf 614467) (lf 882782499154460684) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 1062968266563772504) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 6936723459416915230756) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 90165322580004) (lf 1335429)) (node (lf 11342749829) (lf 927847081589604376) (lf 972892975212986450) (lf 11342749829)) (node (lf 5973270597) (lf 860277698713649172) (lf 5973270597) (lf 5973270597)) (node (lf 7584211047) (lf 5460866824533992112136) (lf 7584211047) (lf 7584211047))) (node (node (lf 92368641532036) (lf 3506559) (lf 8707709970787567370278) (lf 92368641532036)) (node (lf 4094042155) (lf 9297978760649094119464) (lf 4094042155) (lf 4094042155)) (node (lf 62127843434513) (lf 860285396503117862) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 74773770403848) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1080971125167358006) (lf 882808885621522480) (lf 10403094675)) (node (lf 16308920467) (lf 136351656640566) (lf 16308920467) (lf 16308920467)) (node (lf 66526426865689) (lf 972882534818578482) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104664527037) (lf 765688905688498188) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 7084333429808762830864) (lf 972888576092618808) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 120959097626716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 122608834904134) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 9003074034455920082956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 7231970443788607258660) (lf 4630585349)) (node (lf 127005338427527) (lf 7084306414808068325404) (lf 127005338427527) (lf 127005338427527)) (node (lf 5973352457) (lf 105013293219860) (lf 5973352457) (lf 5973352457)) (node (lf 62129722695729) (lf 6272559592575707807752) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946296333) (lf 1134996725959720976) (lf 6936777505910978658346) (lf 1946296333)) (node (lf 7315365925) (lf 8855419032465845207080) (lf 7315365925) (lf 7315365925)) (node (lf 1089988771729391762) (lf 1004406082405629994) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 7305793433487435923464) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537312403) (lf 113262784577614) (lf 1098986069003108400) (lf 10537312403)) (node (lf 134153036513444) (lf 138550948364346) (lf 134153036513444) (lf 134153036513444)) (node (lf 138003542139091) (lf 6980100152) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 972854491231944716) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 9298023783451228373008) (lf 7969876248729490063420) (lf 8117414155484147122316)) (node (lf 16980091067) (lf 909801897895477256) (lf 16980091067) (lf 16980091067)) (node (lf 16443547813) (lf 118753631862864) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 945837291111645204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 9002893903664964468772) (lf 13221798021)) (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 105014366699556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 7305649318299359805448) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 756694358065217564) (lf 7969876238833885413418) (lf 11745239183)) (node (lf 1071961176664260774) (lf 9298023799943902789678) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 93465468461098) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255135803) (lf 990866690986868744) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 1117010368419266646) (lf 1098993765584617520) (lf 48929945329673)) (node (lf 1107989974220161174) (lf 9298239982621621616704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 1062954528037240892) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 7305757406889440149516) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 138548129792016) (lf 972880880585080892) (lf 1826977)) (node (lf 1581121) (lf 1098953083654496264) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 122609640210514) (lf 8121098345) (lf 8121098345)) (node (lf 3277107) (lf 990873288056635412) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3449251) (lf 990882084955062308) (lf 1122313)) (node (lf 92919873962120) (lf 138548935098396) (lf 92919873962120) (lf 92919873962120)) (node (lf 129757137633420) (lf 945846088077295652) (lf 129757137633420) (lf 129757137633420)) (node (lf 13724936103172250681428) (lf 7305676339897124077576) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82209907429036952849055752) (lf 11275624488) (lf 97860293378096) (lf 82209907429036952849055752)) (node (lf 4362477585) (lf 9150422830154240180278) (lf 4362477585) (lf 4362477585)) (node (lf 118211661586583) (lf 12818448432) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 8707529812508821061644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1116971880478343184) (lf 103359462211640) (lf 12550627475)) (node (lf 11511308769138242289688) (lf 16643981396) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 106994141370981130044981282) (lf 1062957277017636932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 8707754992490189996044) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 11677319192) (lf 9002983993249698086980) (lf 4362346513)) (node (lf 1663171) (lf 909804096918732812) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 120959097700444) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 8707610890496253411364) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 90166933192740) (lf 1335431)) (node (lf 1368103) (lf 1116998268757737496) (lf 1098997064119681112) (lf 1368103)) (node (lf 7047094343) (lf 1004396185324437524) (lf 7047094343) (lf 7047094343)) (node (lf 16175194347) (lf 630578718380752904) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 756694357259911184) (lf 801734195516145706) (lf 5033517067)) (node (lf 2885984269) (lf 7600923341861002149928) (lf 2885984269) (lf 2885984269)) (node (lf 50033618231379) (lf 882796792805621798) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 882780298319167496) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 12483584058) (lf 972880879511109680) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 8855301948771138011194) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644776150) (lf 97863514972210) (lf 16644776150) (lf 16644776150)) (node (lf 9445872513900345131196) (lf 7305676342096147333132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 9297942718657935556624) (lf 972892974139195448) (lf 88521223348365)) (node (lf 68723839311931) (lf 666607518017028104) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 122609103142986) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 81367618945044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7969840206738331500580) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 9297915703657241051164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829979639883) (lf 972882532805312532) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991999184976) (lf 7453151213295266594824) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537246859) (lf 107213658325016) (lf 93463857528874) (lf 10537246859)) (node (lf 11068532865974057385996) (lf 9150666016837537234984) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 64327403610195) (lf 891817740988891178) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 882780300735184904) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1677910035) (lf 13826023502) (lf 1062958370958917680) (lf 1677910035)) (node (lf 134153036398740) (lf 8855365002464456196160) (lf 134153036398740) (lf 134153036398740)) (node (lf 8191345281055680184474) (lf 134155384815672) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 1098955282677366796) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 9150512881256066826256) (lf 891816085681651772) (lf 778273)) (node (lf 139101174472861) (lf 945830694914506760) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 14966128720) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 1098959680723943444) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764852231) (lf 3441009) (lf 8707755005684329529380) (lf 4764852231)) (node (lf 31338833158153) (lf 8855301932278463594524) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611403) (lf 860290893927120932) (lf 15906611403) (lf 15906611403)) (node (lf 16577896691) (lf 8117306057544056471560) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 10940022812) (lf 891806190077001770) (lf 11745222791)) (node (lf 3288719401) (lf 1116988373153251374) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045589) (lf 1099000916034355242) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980598971) (lf 9002956938666584981512) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 16107724912) (lf 1098997064119550000) (lf 84628054252200188107210772)) (node (lf 35737953558553) (lf 1117005965339295822) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 1004411581708681284) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 846753702739410956) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 864776894657298456) (lf 1098981670956892220) (lf 1826971)) (node (lf 96718788228421268288176160) (lf 860278797688422412) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 1099000918718709842) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 8117513229723985657876) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 9003074047650059616292) (lf 22541666230281)) (node (lf 3959808043) (lf 7084333443002902364200) (lf 3959808043) (lf 3959808043)) (node (lf 61028197556295) (lf 990896932388569124) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 8117333079141820743688) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 927848737299611694) (lf 97863514603568) (lf 720655664502898824)) (node (lf 62126769446953) (lf 8043645207327418089526) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571222) (lf 122610042732592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 6936714439023520940044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 7084252365015470014480) (lf 891820483057057848) (lf 14698373275)) (node (lf 67623924949035) (lf 131955757547606) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 1099000917779185732) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 990868890010124300) (lf 3326211) (lf 3326211))) (node (node (lf 105563922071696) (lf 864791188308672536) (lf 972886377069412422) (lf 105563922071696)) (node (lf 15369543813) (lf 945832893937762316) (lf 15369543813) (lf 15369543813)) (node (lf 8389533805) (lf 1062970465587028060) (lf 8389533805) (lf 8389533805)) (node (lf 3547567) (lf 7231889378995314442276) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 8707628904894762926116) (lf 155655)) (node (lf 417827) (lf 1080963973643681816) (lf 972886378143219782) (lf 417827)) (node (lf 118211393151111) (lf 990868890211549196) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091621) (lf 129749620686943) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92918464454791) (lf 3441021) (lf 972868784883105830) (lf 92918464454791)) (node (lf 129205167022219) (lf 9150368779262130241576) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998051014) (lf 1062954526426628132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114405) (lf 882780298319101960) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 13087653934) (lf 111055640920112) (lf 1204243)) (node (lf 11289920813158002606098) (lf 113261912113206) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426882133) (lf 129749620613168) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067180221) (lf 8117306059743079727116) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 6420223621556246741008) (lf 107759119401016) (lf 33537050976269)) (node (lf 138001394393259) (lf 138553095848026) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 8117540246923703418892) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3359063) (lf 801730900605157412) (lf 1335443)) (node (lf 100617059377319) (lf 14362001432) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973352517) (lf 846758100181942292) (lf 5973352517) (lf 5973352517)) (node (lf 16040943791) (lf 630578719991365640) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 93463857463338) (lf 11476787339)) (node (lf 4094042149) (lf 9298023796645367906344) (lf 4094042149) (lf 4094042149)) (node (lf 102158438020456222074355730) (lf 1062954526560845862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 1062924286098341896) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 981891934036115520) (lf 891820483057057840) (lf 1220629)) (node (lf 16443138213) (lf 981886979388637242) (lf 16443138213) (lf 16443138213)) (node (lf 51133398278219) (lf 107758515421240) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 9002776796880513089548) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 9150404794865009737744) (lf 1098997064119550008) (lf 121506572181645)) (node (lf 8389140541) (lf 105012487651336) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 990902975072010314) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 972858889278455828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 22542605918217) (lf 6863008536317934354460) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 81370840555540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541484) (lf 9002677715489687502856) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 702640716170477700) (lf 117658683621400) (lf 7305757423382114566186) (lf 702640716170477700)) (node (lf 91277957943850287122169894) (lf 9150404811357684154414) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158341) (lf 972882534281707562) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905708437720) (lf 8117459179931387346952) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282159251) (lf 1597524) (lf 120952453726256) (lf 12282159251)) (node (lf 65424633258023) (lf 1135012667535818816) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 122608163618876) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 76971183112204) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 1116971880478834704) (lf 972880879511273532) (lf 778263)) (node (lf 516155) (lf 990866691188293640) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 972892974609006674) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 9002857866071852417044) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 90166933454884) (lf 11208302727)) (node (lf 57727649128457) (lf 10469670940) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906414733) (lf 1004410480049553444) (lf 15906414733) (lf 15906414733)) (node (lf 16846315731) (lf 6936723444023752441864) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 819747502097350696) (lf 93465468338218) (lf 44531361882121)) (node (lf 26941189333009) (lf 138550143057966) (lf 26941189333009) (lf 26941189333009)) (node (lf 103367511432038939215052822) (lf 122608163455024) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 6272559594774731063308) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644179) (lf 1135043456478969976) (lf 134148204068912) (lf 3959644179)) (node (lf 35737953443865) (lf 138552290541646) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 972885278027612228) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 7969876222341210996748) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826959) (lf 92364614205464) (lf 8707755023276515573828) (lf 1826959)) (node (lf 140750441922720) (lf 860290892316508172) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040960235) (lf 118754235899992) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 1062930883168501780) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 846766893926055972) (lf 1106053)) (node (lf 1466531) (lf 12482723864) (lf 118754235842640) (lf 1466531)) (node (lf 1035945575395639430) (lf 1062954524816015372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399416036) (lf 1099008064269221996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 756683911430455428) (lf 3408255) (lf 91266444886054) (lf 756683911430455428)) (node (lf 1053944578863022218) (lf 100066832859176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 1098968476817285156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 945830694041813000) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 107214598209590) (lf 6979780656) (lf 5570207763)) (node (lf 16308953267) (lf 117659958689846) (lf 16308953267) (lf 16308953267)) (node (lf 66526426882073) (lf 105015306289202) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653501) (lf 747674507178983436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 8855193839290336739344) (lf 972886377069330488) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 107764958093380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 1004423676470984774) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 990868890815528972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3359067) (lf 972867685371543588) (lf 872488965)) (node (lf 127005875314855) (lf 16912449560) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973254153) (lf 891794096455729172) (lf 5973254153) (lf 5973254153)) (node (lf 8855513644349823500462) (lf 8707493781512778776584) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 10939924496) (lf 93465468076074) (lf 13624500363)) (node (lf 7315365937) (lf 1116985074618368040) (lf 7315365937) (lf 7315365937)) (node (lf 133605361344659) (lf 860285396771553322) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 7969840191345168711688) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981044251920580612) (lf 1116999922857476160) (lf 990899676335603760) (lf 10182981044251920580612)) (node (lf 16443220117) (lf 119859250413626) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357895706) (lf 122610042732600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 882782497342357516) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 105562780467216) (lf 7305793462074738245692) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 891787499385962504) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 122609103339594) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 1098959680723877908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3260777) (lf 8117450188125295378468) (lf 13221601413)) (node (lf 57727649128487) (lf 9150404801462079504412) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772377291) (lf 860280998322323492) (lf 15772377291) (lf 15772377291)) (node (lf 17181843692) (lf 738665109437841416) (lf 17181843692) (lf 17181843692))) (node (node (lf 5301985295) (lf 131954482479128) (lf 8707709972986590625834) (lf 5301985295)) (node (lf 131403384971431) (lf 105564793733166) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 990885382885965866) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615723) (lf 7748542312855034740744) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429905047) (lf 981902379597906006) (lf 972892974139195440) (lf 14429905047)) (node (lf 135801968418983) (lf 136352327729216) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287716436) (lf 990895278490615868) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1958111) (lf 1062926485121597452) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 8855419019271705673744) (lf 1098981670956695612) (lf 1319063)) (node (lf 1564859) (lf 122604674154504) (lf 1564859) (lf 1564859)) (node (lf 1108016365720617126) (lf 1004423677276291154) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162419) (lf 8707745989688981749780) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 8707809048879858073636) (lf 11208417415)) (node (lf 92919941079177) (lf 119857237147676) (lf 92919941079177) (lf 92919941079177)) (node (lf 129755929673868) (lf 909817291058266148) (lf 129755929673868) (lf 129755929673868)) (node (lf 68727597867093) (lf 6567806576947399835656) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429028706310520840) (lf 927848736896958504) (lf 9002983978956046925866) (lf 82209907429028706310520840)) (node (lf 4362477609) (lf 837769591886659638) (lf 4362477609) (lf 4362477609)) (node (lf 135804250415303) (lf 108864469516336) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 666609716033650700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 864770297587499024) (lf 1062947375842918450) (lf 10537361547)) (node (lf 11511056563710617518104) (lf 14630469716) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 942181) (lf 107764958167108) (lf 942181) (lf 942181)) (node (lf 1157563659344281792) (lf 9002893890470824935436) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 4362346525) (lf 1134999473395925016) (lf 9002956971651933814852) (lf 4362346525)) (node (lf 680003) (lf 891817738975625228) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1062972122102333528) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 747687703466000420) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 945846087204601892) (lf 1597573)) (node (lf 15369314469) (lf 981890277923356696) (lf 9002984000946279481426) (lf 15369314469)) (node (lf 7047012421) (lf 738671709124853780) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 6051162634893771505672) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 92369916026920) (lf 972868784883367974) (lf 1138699)) (node (lf 3288686605) (lf 7084387486198430908456) (lf 3288686605) (lf 3288686605)) (node (lf 7583965201) (lf 105014500982822) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 1062924286098276360) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1135007172595253302) (lf 891816085010481200) (lf 12013707411)) (node (lf 102816619585683) (lf 138550679928886) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901657) (lf 972875382422962226) (lf 8120901657) (lf 8120901657)) (node (lf 139104664395965) (lf 765688906225369100) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186389) (lf 95667175669776) (lf 118753162035256) (lf 103914386186389)) (node (lf 1548349) (lf 12818645087) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1062958376529264710) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 738671705970737172) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 7305757420083579682852) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 92369446043676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094281) (lf 122605479264276) (lf 7047094281) (lf 7047094281)) (node (lf 70926084186193) (lf 666607514862911496) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 846770192461004842) (lf 9887580933094851559428)) (node (lf 7315169293) (lf 131952670539816) (lf 7315169293) (lf 7315169293)) (node (lf 1089990970752647314) (lf 882810541734133802) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943288) (lf 882780299124572168) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312389) (lf 963883583041880142) (lf 108857020432432) (lf 10537312389)) (node (lf 134153036513428) (lf 9298239979323086733370) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439131) (lf 14966128696) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 990868890009862156) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 927820693713305616) (lf 882808888037507132) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 1004413776705437704) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369543845) (lf 122610042732624) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 972858889278521364) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3260781) (lf 891802891542118436) (lf 1105927)) (node (lf 31339370061861) (lf 9150422815860589019164) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832722117) (lf 122606552743972) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 7453223270889304653832) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 882798992432857130) (lf 13892722831)) (node (lf 1071961176664260750) (lf 113261375242286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 1062954526829281322) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599027) (lf 74773770665992) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846101) (lf 14631067738) (lf 990910671452045360) (lf 48932092846101)) (node (lf 1107989974220062870) (lf 9298276011418640646208) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 1098983325056270396) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 846753701128798220) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 9150666003643397701648) (lf 8707836083671761879100) (lf 1269911)) (node (lf 35738222010417) (lf 860268902083624972) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584161833) (lf 1062964968028889170) (lf 7584161833) (lf 7584161833)) (node (lf 3309875) (lf 81370840432660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 8707854084876131860516) (lf 13745036271623)) (node (lf 11342758024) (lf 9150666010240467468316) (lf 11342758024) (lf 11342758024)) (node (lf 1695823) (lf 972882533879054372) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316500) (lf 7453250292487068925960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79724190736521) (lf 1116999921246863400) (lf 882803388063301680) (lf 79724190736521)) (node (lf 7583834161) (lf 9297996782744185028662) (lf 7583834161) (lf 7583834161)) (node (lf 135804116066455) (lf 6375997488) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 6272631652368769122316) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 1134986279256260624) (lf 972880879511109688) (lf 14698111123)) (node (lf 1531963) (lf 16912449620) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 9002902897670079692812) (lf 3285391) (lf 3285391))) (node (node (lf 10805813393) (lf 1080959575597105176) (lf 1062957271447568452) (lf 10805813393)) (node (lf 1728707) (lf 76972189941772) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 120953259155548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 765702099828031524) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 1062939679261065252) (lf 1597575)) (node (lf 56628540137479) (lf 1135012667535654936) (lf 9003074076237361938520) (lf 56628540137479)) (node (lf 5436399625) (lf 105013292957716) (lf 5436399625) (lf 5436399625)) (node (lf 16175194343) (lf 6936606350433440595976) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 878294295977984016) (lf 93462246850602) (lf 9597722763)) (node (lf 7315218469) (lf 864783493069537320) (lf 7315218469) (lf 7315218469)) (node (lf 50033618214931) (lf 105014501179430) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 74772159856648) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 13087752250) (lf 990895278289027120) (lf 12013756563)) (node (lf 12685041829) (lf 9150449853951027707962) (lf 12685041829) (lf 12685041829)) (node (lf 16644776150) (lf 1098983324385181746) (lf 16644776150) (lf 16644776150)) (node (lf 9445872513900345000124) (lf 765688907835981836) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638229) (lf 7084369458605781860368) (lf 1098993765584617528) (lf 103914654638229)) (node (lf 4094124061) (lf 1004384089891045384) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 945866978798223434) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 846758097833033748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8117414159328276348964) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7084333436405832597532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519692063694914) (lf 972858889748545556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991999184944) (lf 666607517010395144) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86321394720901) (lf 107214061027352) (lf 972870983906426922) (lf 86321394720901)) (node (lf 11068532865974057336844) (lf 9298239969427482083368) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 48933972369429) (lf 909832139498405930) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956283609) (lf 8707745983091911983112) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1677910023) (lf 1080977173353726030) (lf 972888576092618800) (lf 1677910023)) (node (lf 1499191) (lf 9150512907644345892928) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 882810542942093372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 7231925394598193938444) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 963849490866536464) (lf 891816087292264508) (lf 221207)) (node (lf 16980091037) (lf 1004418174752014344) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 129755190755408) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 7231970434992514236436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 8707773020082839044132) (lf 4764917767)) (node (lf 57728185999397) (lf 9150449837458353291292) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832722061) (lf 846766896274964516) (lf 14832722061) (lf 14832722061)) (node (lf 16846332147) (lf 738665112659066888) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 13087506460) (lf 891806191687614506) (lf 13892706439)) (node (lf 4362477615) (lf 1135002771931168814) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 105015306240048) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 972852293282758664) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 16644333688) (lf 120953259130928) (lf 84628054252200188107210760)) (node (lf 66524816023607) (lf 117661569302606) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 8707709956493916209164) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237135) (lf 10469212184) (lf 9003074060844199149628) (lf 1237135)) (node (lf 96718788228421268019740704) (lf 860280996711710732) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 990910678095855704) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 9002956945263654748180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677860873) (lf 3219847) (lf 765703199339659302) (lf 1677860873)) (node (lf 32438747488267) (lf 7600842277067709333544) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644900102929465358) (lf 990882084351082532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 765686710423339016) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724123619464) (lf 107214061338670) (lf 1062947375842476080) (lf 79724123619464)) (node (lf 62125695639569) (lf 105565330604086) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061472918) (lf 120959097602096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 7231862344203410636812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 702640712344371216) (lf 107757508788280) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 136353804124246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 76972793921548) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 927841584031383576) (lf 108858631127110) (lf 1335331)) (node (lf 125357547602052) (lf 972882532268441612) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314408036) (lf 1062972122370768988) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 7305676355290286866468) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p31457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc41547dd90ea1f72976c80510d14bae0fc83e4a54f1e3c43451ef8b961b0a300c6010c0e16528f6c0730b9a10428e9c0dd01b200aa7edcfa9223e061c79b4f5985e20bcc4d84a8b951612f426b84d31f912a2e54584cb098e3f2a545cfdb09be47b225ac3f7096927f61e980d524bd1e863fe87a093cb0bd417b898e91db1b741c743ff80920ffa283c5150a0e289a461c61f0c3a1652439c87510e50d8e1b188c313ca0d7c4f148c386d60d94545436386da0d8c1b489fc917b230c45e836b11d9230e1b683691185297e2db92a6897f3f448fa84bf23dd282639c87410e3512d633484b493db28244f64a57a5b2297c1cc8a56943b3f1c8e984c92375284689a8faf0992455225ac123096924be50e8399142123de47b892f06ce2342776cf591dda13247a952e987ea17d42ca52e78b0a007c11e4391879e0e42504ca0906ce0d745494a09954a0d8458149ed941227b41ad8a1ca44f489c24e8b7ea5cb046425b52e3a5b64b7a970c5690a394b7e033823ca5bb159c2b484b0a5b7172c2e38752860f081c18352d9873e0e9458f52d7855e0ae477c52d587ee046425a52d38dba0e42968c3f709691dfe41e877ea59f011404852cd86ae052c04852c983ee0edc2ad92c887270f3c1c952cb879e1b741c952c982e206ca963c5f5015e0a3a16cc3d305b14b161e681f907c14b0696092c31e320a647af52c3a44a0a5479252c19e2a3cb41518f3aa46b0ab491a52bf85aa4af631586270b294aee95d91f1084a478a95dc4310832481a95cd2b902b2055477552b99e92054c77852b784120d5411f52b5a56a3a0c0738f2aa56b03a40758e1ca5673e74741815522154ac63a087370d914abe3ac86f8a55b00ec955c5a307f5201641e88048f1f20f43c74ea187d206249398ea12553201c3c8c7ef0f214a9e02a821aa497173492542358e8e1d0c11a82da85db18641e582ed01960b22952c0d502010ef61de92a38ece0f92950c75b07b54a7e0fd83e4a53b195c26b810d025e0c1c082878a8f9f1b643b18752820b21f43e740ff820a074407f529b81ae03f21a4c3c906914a5e1f9806d01c21042946c04d0435422e946825d048e422a3e3c88d0f8d1e76442879ca51b39647f7825120591b6636c86d70b294a260fd928781aa040a10dc209043508ee105823aa497082c92543e7879a1dac1f35285879a0f9a245c56b01c2122a941c1fb02054a060258113005540be2b383cf0dce1d4a0dbc0d503f603ea0dac1b5039a06da750c4df021a04c23bdc59f04251dde311864a8d97468c942902f0d9616bc94446cb8eee1dec75046c78d961ce4363527b8bfe15cc33c5277904e22343c9477b8862460a3bbc7770ef646928cec71907811dee2d7927a8eef1ddc81785b724f51dde93b9287234e4a342bf857d250a40bc3bd9183009200ac8ce92810eed467632a8657233a048c8b54777a50a40bc94b8fb7007a4a1c8d382010b2e084c3d7877710ce1dec8c185af234a4a0c37684dd0cf14a66071808ca52f4a14817928d0ef6460c2d791a50afe15f4024802b1a5a34bc15b8f49056a4a5c8bb5283a342119415b8f488ef74a14817804107d2080494391a70b2e4a0c0228fb70ef649ca941d285205e0104100928d250e469c2cb857f0afa00ac94c877b900a1dec3d89282a5330fa493983fb1f6e131c08c919ca50b16dc9425297a51e069408980f7018d4a560638195033a07a2949c41723054a460328063001e4a3c1c281e890ab21b442a528f834603e4063528d80d2463c20e9196a5171bbc33c5289a34a0aac88552878b664a168c18429232d4a0e9408212a4f749ec8c1528184b6442a93fc77710ce19e293ec6a3029e0d5293dd19724f310a48d15277853e0adc85f80a31e9149d600c8011011949ce2d3803f09be0fea938c4cb021e04c2937c6a3029e13f2936c13124d71ebc3c6c8590f1949a60a1868d02be1aec933c799107e21e2932c6210c95498e0e881cf05b21d241ab52618bda1654012828ea4bf188c16c525787920504347834b0d761f6c446886e8c9f193c15582a91c5d193e70b82b11cc1025605180c68127025400780928c93192439d864e9f633ec41968fbc800b001400192568227045408981e8a4bb16bc83c525b8f9e21f4432448b8c5a122a92cc3d305ad1c962b5862d091d1c8e39187370e49495e32b8306909b15ac245480990fa20223dfc87d0f7d20863bb88208ee71dcc42647d58eee1f5292ac80d10da207a3dbc7b710fe1f42929c80910fa214a169c3d305a520463bd88108f6b21f43da525187e20ffa3c2c8610f0902fe0fb80bf035d493e0a4814d005549360a5814700550f961e683e4a49701cc11e52498ace11242455247875e07e41f243dd878a0f72922c087011200aa921c0b501d9490691f8f15056e42c291fc2ab05520a4c792523d9df2407c1528ff6a47741cc80c82b11e0948e683e902105623c3291bc2b705563cf291ac2b1052e433a919c63b0c7246aa918c1d103b206ca917c417086210b4762522d8416160c18c823ea4571cfc39b8171072145be8b786390c6644828b7d1230c76476a87ed0fd21fe18ec8b750fd8c7218cc87e522980d601bc0f45227970a141c5bd402fa44e48a401780331dc948a69138e3300723852913c031006e00f470b522585720abc1518f14a4470a8c15782b51fed) (ReplayFast.packedGroup 6 0x4e7e1149330a73b09ec3c4539ba3a60b629ccc3f707ea14f29cbc0e105b14e0e13e82ed27060e029cac48b258e1e229c9c45102f615029c7c449271d4e463ac81ed0bfa02d4947538f8e6e1cec9c6c541271707644265389a50a1ce439d9376a70f1e840c953858f3e1fb29c1c7e90f914e060258094a6ff1e8437c537d8096031a9bdc1650a594de60ec8540a6eb089c16a82d30e924dd29bbc22705b24dd60ef8356a6e71734039840e8f1303843c451d9808a4a540154fc3a3b23f0c26f91b4a6e30764081536f8f2e1fd41ef536d8bea21329b5c5c9081d4c4e36d9312a6d30a3414485f526494d9e963846aa6cb0f740c9879f0ff14d8e8a582b520294d863b6929e827f05b40b79244827b04fc09e83070faa1dd29a0c16326814d7e0b6816f00554d760ba81e8a6830e8c9a0535b8282057a951c1fb254503ce42d86408103175c04080f2a6b305c496553578e721d04390535584fa42829a9c69b0ea54d460fc876d07c94d3e3b987aca69b1cec16c534b80d202329a4c1630736064a9a3c3a90eb60f729a2c74307254d0e0b193418da60e0299fc5ed05154cf62d99250a6770aa478f53378eb64cda99cc76d0c994cde1ee86fb10ce1fca99ac27d07014cce0b99312a64f1d84993533185a60b64313828ea59b0f6c966815ea65f49341ab532d8dce150a348c4010d220514273447f8c2e11fa97ecf031e3e0a4c79942e985d2032c078c3dd25fa03c2994c6e126514cae0698102a65305d418d8394a64f4c0c3ce8640a64b05f42a047a18f422222991c16b0daa0e02990c06704754c7e1468394a63b1844325531ba5fa0f7298cc14302bd1e563ca815aa62f05cc2a0531583b203f2297c6d10a5d4c4e2248540a623030c0fb92fea61f1134058530d81ae4c2e0618100a6131124983c17d0dce1502982c12903214c0e0f793018ec20f7297fc0d702014bf63c387f8a5e7035492c42bf87ba0afc3e287f6a5c7182c93252d781aa4b0a23fc0cd08fd218e39383dc8f3b1fec43147958f3a1e52966c7990ff14b0e31192588f1318b492c40f381e61e2432152bf90364bca955c6d10a594a8606181aea53b07e4942529580c601940f4529183962122947c0f10c821e263c48862a4d3188424652638032022a930c4c71f41495e70d8e97054a39b2921c095018e036416952278c460b52845c04b25293d6600c929085af082c16b4ea187a24b324f6c507244d23de1e992be917b082c9714895840e4a72449c50f24d112fe54584be91230ab4961488f80ea422a446c36524ad22161069260910707b4921487f85de3d6243ec8bd11ed21d615a92d690db0d8c4f64861878a4a8241fc3e9255520f601f8ea09067074c931477b84021dea3fec043251d0c16103830487bf0f141ef42c987960b22140c2050501111e1f6844686970f241a5422584060892110c2030441088e101822285970f2c165444387da110a1a6c3c906990b1e1e582c6842708041094309840e0c221edc3c507b50f661e283d887f70fa41fd44a387de128a250c3ef0941129e1f784a68a5f1584297447f8aca11fa3fdc7fd0ff51e263fe8788839720fc0e5479f907e1e7a40ac83f10291fbe41f88328f0f20fc3c34799907e1e62006c7ef00191ece3f787b28fb31fbc3ec4779907a1de241dc83d1075206641e88188f0320f43c04823907a208a42fc86110bd1f2e43087ca8f8b21843e2482990ea20a2433c88511051fa644287e88f8722143e14845911a21123bec88d0ef920be446882e904f223441347e7911a1f9a3edc88d0fb5216642c88669073216441c47e390b21f8a41bc86d106d2036436880c902f21fc40b47e190fe1f82420c87d10811dc643e8770903721f440d473591261cd2445c88f0e69212644a8734908f224439a484591161cd22bac8450ae9210e4218574908321042ba47a9909215d23d3c8470ae9072e3d481ca8f471e9c0e5477d8f46072a006c77d00191de63bc800c8eeb1dd400647718ee200321bfc3c706fd0e061e383808a631584298452d8ac214b2273c56309cd11061f68440888b0fb4222443f87da10fa252c3ef094923b61e788ec87ff0fc41ff52df84164b7a974c20d25d14b4e1e792d2a593030c96452e587ee4b9297dc1fb254908d606e8234a4e70fa4939525f87a6497a92ec5b724b90b561e982d485b70f4c16d448f8ad6123a144c20d05110a36106828c85170834145453b8ace14ea22ac3f508a912262b58488890f15ac243448d8ad612321a9c3d106a50d5e1e8835686b30f441ac44b187ee12c21cac3cf07290e3e1e7838e871b0f3c1c6423d841608f211cc20b047108fe105823e851f083414744b387ee12ca11bc20b046d103e1f9840e8a0315a428044ff8ad213fa27ec56909f90d461e8835086ab0f441aa5247879e491a18ec20f06390a46106829088230fcc208440d87e61032204c3f30811102e1f9840a896f0fdc25b44f98ad213e227dc56909f50f8e1e683e287c30f341f052f98c4249222a1c5670a8514fe2b3853e8a7b159c29e45418ace15028f6c3f323d94b9e2d8928ca5bb0fdc96e52c7841a4b1a2c9c59325cd0ef60fc83bca4df15a4937527d87a249f297bc6230c994bd6081806b04754bce43286768f2f21d43cb52f184fa3fda16bc237047a171c16b52ef81aa022a3d2c7a503951ef643a87bc9057)) (q (ReplayFast.packedGroup 6 0x32ac233829d17c1519e002946505520a4ca338bdf08ce335aa35c66125a151a6a199469000a50cc20c842b1b0551a65d684131771519e1499465196d3566086810f18b232446394ba9a8663564a318425175151961e783d107a6508e14594230511518e1379418a8c306a409c545f996e0a6c69f545d879e0f4408b831ca8b7050c9f59267a4ce0572a2cc1a70271515e26484df09b631cc6468c7d0cc251562d687130d15514e42c8676a8a314cc258534fa69e176aa27c63519d151360518290a8971d1c1e7875107a20f4ca2585810bee08fc00c8288a8970f3c1e982ab053e0a2c655528f85f24a3aa24c3cf07a6511e2fa80af052120ae4158848a88b00cc3bd54438bca110a4e4c50f139151062b280cf039525b64b6835f12dd50fe41187b0a87311e431d89baa8670f441e9942f8b9a01cc11f54238b02006411f4ca989d23296034840e993f1c6464dc1ab0781326640283fa992f06ac1e783cd192b1c5c1e04c4d8f5e21643394bdd87a20f4c1e68ac106ca27ca002c005189a2f740028c4d286e50d4a114c93835a11940d84c91879e0f4460cc1230cd20c725eecc910526324a58fcb0506ca287a497cb5306ca2c02002cbdd286e324464b83cf0e7e0f443a683cd194a001460c8331064a0cac65486c3192a3264357837915ea2c7c1ae892e800b325c64f8005065a50e464c4005993e329464b873f0e9a32a4361859b0d5e326c10b8bdd009a325c1e9942f19260f5c64c831f192a195ca19867710ca04140028ca786ba0b7c4fc4c9b99522f74a1b8c91192e297c9738c9b194e00fc26f9433192a0c7c1518c98993f32945ee94371922325c3a8873f0e9a0f34649829519320cb464f864d19521b0c31d86af16a550de1e783d328552f7664b83cf0e7e1d341e983cd17ba50dc1968ca9287e329436186af163e2b4c13e8c91286a329c1588c92a87f32945ee94370656306401b832d19520c7c64a8c970b3650cc26f8c9b287b0154a1dc5b724a150de5ee9437193150e61eb8c92a86f0ae41508ca7192250d61e783d3267d50ce32b810d28660c1c3eb81050f1e2194097836b0ced50ce1af835d286304bc9538676a85f137c9288c9aa85b014c99e542b81460a22a14c03d025e49ac10952d589d24b52a13c65b0222128aa12c8590f5d508e65382b717b950860299250a83f16cc1ff541d8cae19daa0dc66125c950661e883d300ce08daa0bc7db0fe103c63b081f5060203c2a09c583081a504aa0ac20d04160b52a09c4ad0a0150463b48646a81f0c54092940d8cc20ce2a05c1d1109950260eb8542a80f030c0fb81b2a80b05f4373853ea8070344069802aa803058c369837ea7e307ec1f353d785b24cc439d9246a6870eac13e93428b2707ec06a859327ad4fbe89d841922614f8e12e901ca7b74f6c132825720f14f6e80f825f22c91fae3f593db2062096488753db84ce098480647eb9d063a9412d8e4e8b2707ec06a92fb01461fac167820d0b2608c494283e10e720eb4147858b01822e36926802b061a0d523f5c2d90e760f941d693308b271fac97d80a3041a03540fd8b8d07ca1cdc39d82d90b264a24021806725be00ac2c0828f02ea4a061888390971b1fac97d80a301aa0eb4998828f0b024f6a3f5c7eb25112cce051820d250129362a5854916ed1fae0fd92850e6e035439d82d925f60f841d683cd0e7a028c1479395271217b410e83b9072e1db43b5875501664f74599827b27de4f8c3698a4d02c64d0c3f587ed0fce1e5c3cf8881171a1bec0c985fd03d628aa526ca4d13be29c453283650bfa12448cd53e3971628bc9f18b16a7df2cc45078af127c7145c9f84b8d80ea15142a58b8d14522c440f583650282145c0af4b8da58e0224043820d27de15041fb812101564912599c27b16662e245c68a730da64d0c2fe87e711024f8a1a5c36502821a3c1a553ffa7fe0adc158901ca7ff3ce41558f08a7fb4ff479582ab1df54ff615b82b120194fee7a782a920654fe683c916505523e42910d3f923561ac491053f98d5a1acc8d653f78a1e14545b553f58a16289a9f9c50d0a2e2dfa9f8c5d511194fbe963820d0a8602ac0bb828f0b1600aa591c6d30da22c8a91dd23b27de0adc1558f34a7df456c1548f8aa527468c949918ea7db053c28053eb8d1a1ae2090c121023a07a29f4c049012141de1589076a7cf011409c53e58022006404853e38df615345ba53e183f64f7e3b69284a7bb0eec95153dba5be4a229ecc1fb01aa4f5e92c873b25094f561dd83e2a7a705c41d981ac96d305c41c949bd937a124c24b8b68937b275c24889bca7a305cc2278540a6b701fc9ad536d851a18949b64b6589222d929e7c0c301fd4f3631680e109194f2e14e8c54a61f05bc06d930ea793403c796829d21414c8e1cc827d26454f1e1c093c307b94f161c093c38fd21fca9e0c0a3277f17b414647c18c320e6413e82bd0f821f143e387f7059206ec98053bd851a029c0518100a6b30edc9ac472b84fa0e6415e87c10f8a1f1c3fb82c90e560f729ddc9d309262d929dcc55b0e414ede3f883dea76b0bc405a8ef881e72114079423181ba08c416c53b38086031a9cbc62d272d4ec616981df06b14ebe03f815ea75b17cc14753ab8da21bea9c2d38503214ea6022808ca74f0b4c141924ca74b4a5404653a3862e474a9d0c14f09fd) (ReplayFast.packedGroup 6 0x3174a1b82a3189d2bce64387470e7e076c08c8661096e2bcc63e85412892313c638832f0e4131c61e783d1065e3174379837915ed2bce3308119096e321c1e787510e7e0f441978c5d0aaa31c43458579197a320c3228c4f0c660de45794a7b982a132426f84db18e6323463e8a7b0e2e0cca53dc66118b200141a0821d07a20f4c3458579190632f41298c4f18aa09cc1618a7a98db1a9c6369457182931b662c83cf079a31b464684d918fa069c8ce833498db2ea4627800506820f3c1e883cd065e3174612cc5506f20f5c5764bdd97ba2f6a4f1c15313c52f9e1108571060d2f7662a8c7118b200141a087510e7e0f445ee8c870c9618e45854bdd98b200141a083d107a62ea462782c315851dce3b98be717b62f74646832318ba50dc627829518a92f763b98be718c634ac5ed8bdd28ba305401f83cf07a20c740838c9118e6131c32a8cd30cee49cc4038791025e36c462d4bdd992231cc26386550b1232f46278c25190e2f74234846118fa31b404e85e50a4e129492a844497bb162465e8c4f192231cc26386550006356460a832118b6317464d880310b22f7264dccc118e52f7633b8bdd18a930962c48cbd189e309460a832105463172612cc9118e6131c32a8d9710d219e437483cf079a1bbc3768c5d181f326c63e4be7994e0c7c60783251a5632445f38beb1a7e50dc6ed8cb697cf2f9c5eb8c25286e306c14a8c1e97cf330c6598cd717cd32cea1b8cef19660abc6554cef99ae0a646714cd799de334e6cb886899872fec6a4943719f20a546614ca7863e0c9c6098d57286e36fa607c3270ee6372c6e88ca7181e0c7c6aa943719ae0a546824ca79a5650d43368c91079e1cfc3a683cd064a0c7c6538c1b198632c4659803f1aa249c43618cd30d5e4b626a8c78d100649ca653cca71a420a546704ca79c0a338c00282c30cda1cfc1e8874d07a60f343618d510d5e2b4c6538ac69c0b19b41e7873f0e9a0f3414a8c1f19f200fc26f8655021e1b0c68186af25b219dc95381309bb70a546744d2b8ee634ac2d385a118c637466ba831f286a33a469f8dbb852a32da695c7731a56168c6dd8dcb991a383c18f94351aae36fe685829519b536ee2ce8327190534ae63183271af11dce3b985ab0b5216945f58d791aea0c8c5d4945e997f010465f8212977301045dc4cbf997e0012660c4c707f52f2e04682708ee72f2c3b98c451a5633043b98c911b7613246e84dbb800a01046344db187a20f346d5c36506d62bea6c8c1e503a60402695ccc1179636446954d97900a49ca695cc230082324469584c917713646002824319c133066608bea9b07090c6744cc1998233a2677c4cb0caa4a2a660d437052632da5e5d45d0b120c845e58beb1a7e32f414d8cb6979700140208bcb10d61ecc1098cbf848609146704bcb80820ca4648800517962fec6098be5098e31a25e5c32128ba16243288117065232440258bcb197a32fc33c8cc119661bc4a2c8ccc99830a6c1498ce293e30d7c1b589f097bb00141eb82c317b932fe6ab829b19b532f61e783d3289931a61228bb89797012c5e5804b098e1364a2c8dca9797376c26094591c012ee65cc82128ee708443b98bb906522f2a61ac4c70ced2f2e214873f0e9a1b0c002821d04e62f2a5e8c6af0ced2f2e1e883cd10da34a25dcc773177210a461a4bb98ee6010400282490ef632445dc84291b612ee63d8880509920fea5cccc990f611dce5f5800504921dcc3bd803d185250dc190945e8ee72fac3d68773177235d4a2780050b7e0924108821d0ea21cfc1e685db173235e41918d3f1a4a191c674827307ae2a8a5dccba9196e0a4c6744bb3858633a25d4c3cf07a617b4a264b998d5e34924ddc0990a4e1112002c00528ca2e64a198bb917662ee44dd829317522e642148ce897730014a3289bb19820a4c67a4bb3883a32f25d4c3f9137600145dc8ba917652ee6002946513760aa414e8caa97670014a3289bb17be0a7ca334ba988ce116ca2594669733001468189bb0526519466949bb800a51a45cc89bb17722ecc5e58ba91add2f2e00294630ea2079439f81d308ce19146df81031c0a2f4431d80eb17952ee66318467190d2ece67484671a0926ee002943313762ecca318bb91a052ece62a89bb973251a400281e503a62ecca318103000a518c6348d6f1376116c6d54c698ea21cfc2fc86470c6a2f2c1e983cd18130b8417a8ad097970f4c1e68ba593620b7c4cc49bb8ea20014a1981e50876123c39f85f90c8e36445e58dbb0c7211e407589ba97332e945d98b991a0638141588c0897330014a318b99000a50cc6cb842517a12e66002946328662e6415282b128ca32aa5dcccef084a2e9a5d9cc83000a50cc634841d18e12eb603393a8974b51a40028bad174a51946274ba5800a50cc3a881e50e7e074ca319435195603ec65b8cd3174a32f45ef80e508b21234660864d287232fa5d6d46928da2eb4681829718112eb6002946303ca074c07d94330ea21cfc5d984590c9a2e645d68425086e360a5cccb99084a2fba5d9cba900092eb60f28751091a2eb45d38bb9176618ec0748479137551b6a34800528661d440f2873f03a6320c6348c6317b611642468c7118da11e462a864d020218ec07489baa8d30014a19946928c6320c20b8c68a8d351a40025467800a5194a338ce91a0a))) (q (q (ReplayFast.packedGroup 6 0x10f42b485671be63774293850b16f5252e21e8df30d6634f224fc829093e31146d2449f887210845db8caf1b01100e24f84030ee11ea62b48cbc8eeb0fb44f681110ee9138e2b38b84887b1abc3568d2e80af15a42b58ca123da362a006cc0d001900e65e48caf1b1d0036006802d007600e46b6943b190100367018c151b9e19544148c5b0b3636a404c83ed0e7a15a43a58567087a37fc2ee8c450d82378c25e86ad16da2dc44a5849f09c61ea402b800c887b10f46b68bdb80a62d662d79250887b31c460a8dcf0caa316c2cd8da901320fb426383fb0ffe206c420843d17b6346c1928c810552340221ecc151b9e0fb42b4856b18b210f45ac4c718402081c64083251a35316e2b4856b0b7e16f465191ed1b1d015e02b8d8e981b3034a168c3298b3127c3b880571b1e138c6228de280af015c2b4856b0815312626084b9188a35a2621c5ed0c1d30ce059846c981b30cc6218c211876149c2b38b6f184230ec25c8c4518812f3e12f877a93db149c5ed48478d6a21cc4234829905230346b985b3194e30346b9882913da507c5e781531a6d30362b48c8718b12d7632a8c7124e120a663e8b5d105235cc70687450e7a15a4606846708ca316a606c50d13d92d764f68c451bd2143470688291ae631246068c451bd21d2c39e86c116ba36bc3a2856908ae116462dcdf91c121c6c3768b8096bb32bc6ca89ed0ad215ac6de847916ba143c5ac4c0d988a1cf43a58de90d822f3c60689ed03ce15a40ea8dbd01fa039c4e4477590421dd2624ce0d0ad2316c62484d718b1316e7068569182a375425e8c589053321c6f4873d0ad21d2c62d405d80ba1dc23d1c8290f4532fe32b8678997b1a9c2904cb38bba149c21f4cb189664b74009857b24a132be2b4856b1825326e93f8802990f321c64d4ca7a842312264fc6c325c1326e20a8d94992f159c2b58c95815e17d422a4a7b807e29ec9394c8d8032031a4f6c9ed18fb37a4622c5690a3527b663e8c450e96140c39e86c913d931f6281873d0e9631f43608c4913da30546ea4c878ad215ac217840b00d22f3a4f6c5690ace14746f489ed144531f67068de909ae288a639c5690ace15ac204840b0b02006422a4c71a54e19e2636c35506ae0c3c634c22f0b2931764ef8a290a9628ba62dc6c30a4129ee53d880698b3146c6f44c4f8c16191a622cc211ba930a65af849116f930963a7873d0c99308e0338090909f21644274c158ad2159c60a4c218cc24b7260ac1190965304e034840a981f1b9c0be8392980b082c104827297f70ed49694bf38ed21b225f7c1cd262927264e489d297cf01841114be58ae612925f1c81b0f15208e41187d697bf061c9384bdd8a462ecc3b4875297af05cc2a14bb38a461a5c28d4ba9813217742214a7b8f2204ba500c0ad015e0e4a3e8c6a327d915c63d88805008216ac1fd456d8b5632fa148c3cf079a327a13fc7d10ee6001413f8d1117d630a4a1b803d021a32dc1488571176615b22b8cd83000915b62b887ab042615bc2b683070f6e08822b8c7b5020a2f9a148c7731a2200141a08d2484ff2ea43e88773000a0f4402085ab14f62f8c5eb810d04fe2f7c5f28341048a084c3d587b5020a0c1c2b886510cb608945fd805700c22fbc1488bff09aa055c5004291879e0f4c274840f25a21604010829084ff09fc5f2800515df0d045774af5a68e2b0e3be87f084ff04342d580410992136c26a84df17f630145ff8c130cc22f940028341048a084c3d587b5020a202418383050ae615c4110822504fe015c0308bef09d2102c25884770a4a14cc2238bf294f70f3c1e68a7b15ea308426d84df1a322b0c68f4af594f6303c57a8bdd09b631125eeca7b181e2bd46fa8c9706712bd65ee80050b7e09242d5804118460d0410987ab0f6a2bd41104bdd800a09242d5804109b6137c10987ab0f6a30540d580050b7e34c41a08bdd044130561e783cd0782305438b8715053e37ea60dc1ef26c930561e683cf0782380438c829f1c1d303ea1b83cf079a306c26d84df199a336c561c1ab192929ee53d9437195e32c400283d107a60f341a08ac315f60b7c6554a7b867229ec610800515de0d046114a7b8b56010400283cf079a0a7c607810d15de0d0469c871514f52bbe1e783d107a62bbc13e8ac2981f16ac020800518d2343a5edc11117b52f761618cfe97b7196c2524ba98ee60cca581d437196d2bd61618c1e95e71fec43d47d18ee6318c3e88c5a94f70f040c081310f1a200c1fd47d197b62f743e88a7b18e613242638c15065e323253dc7d114f60f3c1e68af3182a136c6074af38096069464147d198da31640028341079e0f441e68c5d06660cd43e88c730232198425b8af3184a313a579c04b0e8e076ca2494590a811f4600283410cb6044418387d10fc2315412583d706e129ee6368c59000a0d041e783d1079a29ec62e8333066a2bcc3428c7315ea2c0c260839b18fa069c5274af398ba31641e783d106660cd43428af515e60de45d48c4e94f731c463983bf190e0cbc3428a7a990f0ce40258c83823204e2638c4c70982323438b8c7c98db1a9c53d804b18da3164002834118e2323426384d918e631f408c945898e3321c5798c73098231f40d38c71065e31745238379189e32f457bc57915db16243454a47879e0f441e68aed15ee0ea45234c718e2e) (ReplayFast.packedGroup 6 0x45d210cc73b07c615e410c85b520863604819829504ca0f5c80380a3051a0b3c1398dc91545086639d83e30e921b0c10c9043206641f414a826507ae1abc8038aa516a609cc1678dce8433085c6ea82950e861cec38e83e304322afc1328dbf1326430a10cc5b70e921cec36187430e3a0f8c2be87510e9e0bdc17c82e305e636bc4bc898b14fa2a940b88b6903ee03541c8828303d2046c10c830b005601941b18dd9a31210c47534dd58e921cec36183e323be45ec3578265042e372a6e8cb5305be2ba26e7c2f705c62b4a6e5cabd05ee2a926e4c63b20d13706167862e9b7f093c13290909b7b07dc0814db183ee06b26d7c2f712f24bac55383a1152d36a6034840c956b15e46d48d8108ca116c55a4da9885240d26d2c4291ea5366e963846e957f2afc1d38aa29b2f18b46534d95884a41726c0cd81055e0ab47854d819dfa0ac482149938af215dc6c0497985ee0be46c783e503f6264c1d58978956b1d0c39d8721207e410c31a82991ff6028c62b828d059e3fb412789e5157e28e42a593251569363e55383ab146936262188f6c9b0b07dc07d4d83821a30326c0c2cf047600641464d7381560a326b6c2cf051535a66b482af052a43a26b4d1cd053243224f2c0c313ca4bac5518d5985f2262a3bac2070ee92d762658b5c9aaf143ca2d472b85be1caa5e8c59b17a135569ff93f899cf07c49ad47c185d61f02174c1f505d122f6a0c88bc8a130b8467345078a0e14226a8c03d04252f7e01b8bde9a9300ec1fd4d3d87965102650c14b194131661d28c589a730e8ca004d378aae4f42698c1ef268d34ae2aa93129a3f155c9994d1b87d24ab268cc0d724d1343e1538293219934260e681d9020134061538293219133be20e8429208d33b6219841d20b1339e16e889c99bb005400b88c299b71fac12b82651cbd3366051806300ce3d64998828899af113406d848899a71a8c9d043498d1e0d22668c0a3013e4962666c64908ce03fa665d20d2432149c90a453f82e614fa662d2052406149c8fc4cc3939a124c5b04cc18092023265ac6df196932f6038840a9977075c0e781ae996b05cc25485570a7d32c600d8149282532b66568493092e2d8a656c9b9092227422f7c5ef08a9329e2e2840c994701b40f44ca1845a0d5a643c26304d24f8a640c493167531f66508c7d190e10946404c7d994231f475b841d1d7932866518c8719423202651cc7d1d693286643843723c1327e833841f20b5320664091ea990f10ac6434c8b882e10a482b4b71821a2dc2643c431083247fa640c437083e479263ecc7d1dae105c7614c7d8852104c7644c738ad6035c0f448c983e60572463c8c711921652638c6a727e64fd2633c837103d2dfe2b18b7e8a1328b42848b7e98c318942ca4c5b8e86213262cc2f72605315e051828e98a71cec3a1871a986f1d8c3604c318722075c1a84c2583de4d2260ec35f06ba28b2606c657060d2f960d29380976f019c0464b71807a49b4109449fa842127a2efc52717ca26ea2dec4d1098a372202bc5df0b7a15a421c851b00ad177e6578d85195e2dc421985df1ab92ec60d2937c9747176433b49cf80ce09bc02380908bbf177c02b4885899619da427d259047d1ea60238c228ce3509410945df8e7a1d2ca0f8c9e8b7b15a42b58bb123da2e8a2ccc2612889138e051828c897b019c9f442058cee213c2ed400d9052003464b84bd040a1164271859916e232ea2ccc45910522dc4633832b0542350a102c885040a003464b82a51839081644284bd001a325c10282a518a50816442800d192e273c2cc8829110a00344e78bb7085a305410285bd188a37222dec655066231146f94205992e08142ccc2a51975081664b820519961ea4338420587d230542cc82050bbe31146e483311be6131c95687ff108216fc2de80568ce316646128c15198a0fa42b384c7255a200c42c86710dd21bbc2ae81a919692ede4e788290b32325c5db82a519a232ec1f48c15198a1304956880310b230c432a8c0c9863325c612c33119b930363768670976f273c3d48c9710522edc35682a519952ede5db83311be52ede4148331085a35f24e7c5b700a24942442c829110a00324e5c49d16b522166398d9b084231146f744bd801a325c25e82b7053a336225ec82916e2003422c82a919d9003625e82a9001a127c25e8885056e3422442c463105230546128bbf1aca33b405981e703aa3584080863b01d215a42b389ca897b127c60a88290e9e1cf43a589cf176e19b44428d090c8e37646228def0d821ab425e8b790c763702442cbb70cda003424f8c150ace221462b82ad18c206a438c855c910b1d140ee874b00a20cac2d8821b064a0e443358885181a0ab41508cac981b339c14b8cb4910b1d3c0f385ed0516221411582d8979304441844bb7801a127c4e78bb7177e118c63383311af92efe5b88828976f322c1988e12939f127c15882b918ae0cac67342238b7e016412a8222939727144e7849d13952e7e2f6828e96e310c420b842916db36146578bba801b003424f44e3985a138c6188caf08622e7a271c4171859127e4148c37083a30c46578437173d10f62b4856719610036606800d093e10f46228c1510521cf43a586c116da30542718527087210845df8caf1b112db62b38dc90a4e2e1221ec00d181a127c60a88290f52)) (q (ReplayFast.packedGroup 6 0x103406e82d2911f48440398d96843315e439d8219111e26245688c31042e35b48ba9275075a0a3a6b6c73b186249a2568c989111e086456882171b7e021c8ba85790aee1d2413982cf1ada18bc11f838301ae0d540e781009b7f2b444c4821722ea36fc5d24ad1911e3fbc07c80f71312021c10b80430afa15e42bb87510e9e1d2413991711c1a138c11f8ad1086610748fc927f20fa07a40508b8c9c1b09cc31682cf081a38345684fef843249a44474fed85ee0be44d64f4f85ee0be44d94eb785323fe2706c41d24fd2a8e0ba92449313223c10c873b13123fb45514dcb87060ce2551ca8510fe2a8c8ba8d5525c2264c13280d51b92040441991e695471cec3a485b5008e1b0c18f8dcb18460d4c4364a9195460d7c5484dcba46648324c4c88f04321cec4c48cd980864a1461892630ff9262610c888f1312010c2be857910fe2a1407c8dc919b2372c55a8e0d18ae41148f38e0f84ca092c7f94dcb8af2264c8b88ad11b9616cc214921e9b972b4439d87490d8616e46e58e0f0d5e462266cc0430ea21d3c81982991ff2336404849898aee1cec3a48989250a30c41dc92dd1331366e3a1874f0e761d2445e80671719262643f80f901ee2a140218eb710fe1d2439d80430afa1d0c3a788bd00ce02ec5c6488f8432223c96c898895d32ba417089d693131cec7f78c311312193c6aa92e104c6378c4c886af247216cc6cd931500fe27aa6cdc635240926464c882f9157926262db85b50e921cec6189285039e1b0c4c48f4f075a366a4c4c989262a0bc44f58abd06ca46745485315931e275c989c36d12e5262617c82f3132225a41b28989233b0c7c1aa4f4fa33a3d3c14b90c2a35b3d4415891aca5c34ff48194dd99bb20ac48d5ce1d1e9a10c47a1519d85620a6478b4fef81fe21fc5d28277059e085c8ba488f843246ac96c888e9c07466c14c90bc911f1d242bb873b250a30c40fc899925ba15e46e489990c5a32b48b8902d1cb2419c84d919d1066380c7f7888f08620e0c548804f0682408a96ec1cf009a031c701831f00320d5411e51aba5b246aa5d2cba505ee0be41718994a5b3085c13c5233a466466c31a9198a59b0db450d52ad80de08f2126c24d1d4a093c732424d84ce093484751e793d62a8c1ae8a90a35708648d58dc9241946ae2db85b5063e479a6e5cdcb05de0bcc5a94dd99bb246aa8f3c7490e761b0c43f8a8501aa18b42bb810318fa073c2068355003201cc4369331076a479c90682f705e617f455351e7a3563a9c21b919aa2eb45d48f34df98af215dc97d8df902014a2e0f992cca5134fcc5154ceda0c633b4838521fa43e414a93fcfff0532417275ec0a11d7949b662b83af012935666ac9052a4d349d40218ebd24ea1d443a780430ffa4e926e7c5d5150d35661588efe9333266417c82e305e6261a43fcdcf10fe0bdc6ac525d88523bfa917d06905623c0a90fc2991ff92a1654282f705c60bcc53e5219884a3c028efc17d07292b468ef9078950b2b4455182df15094846039823aa41b2adc1778b4ca40b10c482951f9a0e60a6480151e7a00e0a5c78551df853240128ced06921360ac462b8f02a3130a648044e0581b238128bac2b105323bda8b8d06921360ac416784e31e05384e3af81f31c25426e834829920013ad675a8299200a400421b8e4aa12728ac28a8b729d773b7c9178eba9c1b076470682d29333424c4c782dd1331424e17082f1150941f603884f1081d411682281df274d41163a8874f0e9207a49d1835898132d3416f8ae2974b30245d24ad185de0b745684fd9a08a263c16e8fd91331411617082f1150a3f66316840d18f9373e6e7887f131d3f5e7ec8fd698e331c45ba503fa41e18d49084fd98c7618e47f34fd79fb218d47eb4fed9862024a7acc0e91e093b269f2828c9d871a3c0a09290991b003c6464ebd8336031a6fdc5790aee37ea75bc0910ea21d3c00c9295156a0e149984eb5a0f236547304e138696505c1ed4e0fa4ba1abc83e4de38e761d2434386c28c7b1d7431e4dc99b92378c83c4e0d870a02ac9984e09847a0b4a6e4c6351b91381605182d29c0707440d1809505a5380620084e69bff077c07d4dfba512040c6fcc0d70c5d37d6212843123cd30c60fd928492f31abc90f485d8042031a10cc21910ba0abc8208299055e0ac439d83e30af21d0c3a485b50d8645e47ae90cd18ae028c14682cf2126092c4bc8df5042e372c1af8a91061630c26fac217154525e615789789bdf053c11383569bd31a3c35d4de38c72419a6edc4e91bab05f42a14dcf85ea0bc45514abf9ca210ac81d49e582e20e424bcc6392395217610c857d0af2476c42e89e512f20a546c0900701460a3416882cf04ee010c3a8874f067a0cd408b92450056019484549798432476c42e89e520660f5c39d83e30e861c7414a900713263fd412589791545279610b91ab07ae1cec1f187430e3a0ab414a8f9121e2264c84d824b13ca363a42ec5b520f118f6347863d0d7621cc42e4ab581aa0b4a4bccd810e760bcc4f28978843315e410c82af05322afc2da8d811ff6028c14682cf04e62ad481d4abf84320a6415786350af21cec3a486c3157e360482290291ff6028c3578265051a2af46dfc2cf04e52afe2db82170e921cec361863507c62afc1328daf95462af41b589ea957f0abc1b1d1710852) (q (ReplayFast.packedGroup 6 0xc3c1a9414d89fa13e40a6840ca88b0fdc1f984f8a883083c1fb86690b2950e629184fea8671b4c0b19290a7134e24a12c2271065506618783549bd30d7c6f4541780860242a09c73b0e9219fc3615401a0b6106482853f9841a082c55a51f9a49e13fa66dccdb04c61faa540ca8105ba0b7c54f509ba3f2426a9d3d3a705c22b3a9fac39d0da619bc37c534789fe4d1c27c5315814e0a32875d31521d60a4c8734a8995120b7c16e8aa695132b541778a88a7e7483c8f4841723f94f5e2a181d70a0147e615593d6a1db43b48fc53ed8da205949f1c6f90f431e840c84a81959a0bbc54047a5a686058c3d253d7a1d20a4c83447a58fd21e92552d3d705ba2a929ebcacf05de2a0a975c9f505be2862552c2df15412a1e54382ef05ba2b4a543ca8705be2a92876c293055643b28c6d19925d6463297ad32125e948fe0b18ec2a2eb48fc8ba53a7935e0b7c4cb496b92d60b7c4b7421993160862933c1730aae15022acc559262d29f693386b8932b0e0c145498b8c1219224c3ca7d130e0bbc16e8994930f29f44c382df131529f617882f505c229f29d2c30b24f9434e873843121a54d460a78358937b0ee49a8463d9fb22ada10cc219137a28aa10cc9bd0c7a08642d885ad0af61cec61893a504f209cc1f18067011a0eb4009804506720b8c17c831d264a25aa9d2c2f305f225a28c4ce052661402680482971e193f6617889d093230bcc4c84ad1957a0bc44eb49bda74e18f410c85b10b5a15ec39d8ad1137a0f8c13c827300ce02340098045075a0c7419c49bd843216c44de93a715a209cc1138df89ec73dfc3578f829bf737ec77d82931e2d37ee15482971ff137e64e882e115c52b469d389bd0c7a08642d785b10aee2664049862d195a09644c78fd918fa45c403f800f00320374568888f05524f5c04a8e2693ef0a5c77f49bd93ee26f44cc862d012618f410c85af0b6215dc6568c7d22e22b44447840d05a2003c00c93d7012a0aa47138f7f08623d8a4fbc2190c7a26f40fd85790aee164c31780d71bf637e40218461012201a424449bd8c7a08642d785b10b5a15dc4fb93a723124e949d093d10c5a36a49e8862d137a4f4413982cf21d64c541548f7ea7a30b8c17c899aa74b4e9c10c85b127a24e9410e8272a7a309cc11393ab85f20b8c4cb53a78e7630c431e53a5911a0be44d1530b83ee4c2a9a4c52319a518f631e934914554e8e5a682f512e54d2610c93490b5a4e863a4873b0d854d2631e934926b7145c5c44b1986d60d7458c53498c7a4d24291935aa7030a9c1568f04a6cb2d8c93b8b7ca6b72e241b586caa69318f45a650eb9916419a872c27d21ca435421490eaa4ef050c95d8e0da4ee057a31ec2f70c7a38329a3c149096d4cce17c82f7135d18f617182f70c7a2b3c248862d167518f610c85ad0e921cec17b82e3159e1b0c50c85f90c222d3c2ea851726662bfc1b2863ca66716c4992c22704e54c56645829321bb437420b90d29917322c82452eb882e45fa95dc51702864aea133c30b17f5096612c826704b63962970c5410a7605dc9684259a0ce096476b52bb8802139e34684e69d774aec75d488d8baa145c44651f78862109482351719cb24124218906693ef08641b8c5b104f10b5e16b82e305ee27ca16bca1b05be27da10cd1710afe086414982ab04220b5c2bb91f70e7615fc1b88c31181147de31691f71b5209cc16790f121c2107487451f784e20b3c8fb52dd884a438231ecb4f0c7a2bfa93fc491167549b6060924ca2e315fc10c8293055608441b882d704e645c439d8c3124d30bdc1718acea4c7124457c46bb8d1e0d9435d5045823e07a27bac0d701420294639907d0911365e0be8175096d0dc610c8d970af23dd4316923f174a41141b84f7584320b5c6cb82110af215dc31782ab247e0aa416785771aaa09d46d48f75083a3e0290fc14f06ad483670c8f1d084a3c8a446c75d1119482e0208212a40b006c04651e79f2238bc2128f749b2f0b5c10c8d970af24624155829323ce138c8fbce8121d210dc87851e7a31208443168271059e32b487451898e7649a493a92eb276545c616790e90c7643c27f7cee323ee10649054d9785ae08641088ba51326084413c4be7a1e23a0421890d88b87170c5f3499380860234114827285af0b5c4c98fef1b2d41161d6828a9fdf07ec6fc4f1383de0ea44304d97932608646cb8219150a0aac4c98219156e0aa417b862d153a12447c049939326380c16b4d9b82ca4e1c9d5499384320a4c15582d71c12095c1218259132602ec02190910afa366a4c9ce81132639aa706c2f31541382655b82f71541380e39d8c309b7f18ec8e642d784320b5c6b68d9784860aac91f82a913263c4a0dfc1bf032135b655b8cd985f226321b8c2a705560aa47af42d78432266443f85790e761d241f19285075a073c0e88c5705ae0d54191887f0e760f8c4cc8cd90c5a0dc46568d97156d0dc643f873b07c64a140e78749133207442bc83ad18ae0b5c1aa8321067e336431683d5195a365c2cb873b0e921b0c9198fd70a4635443d783710fc617541b78ed702b2483a16bc2d30ea235b400782d69b2f095c12c8e9e86e31ebc3f183711c0535b62bc85771ada0ee493680c7003203647044d6d8ea21cec1f292eb03a2025406382d300320b5a568c577111e15e42bb862f1313) (ReplayFast.packedGroup 6 0x40fc31d8639243543966508b8ca1c3438421684391d5143868db842f1d613abe8ea91b508623aba769ced3241e10948fe50cb99a6141a849c5c5081137fe0e78dfe9d6b2d5452e83a31639380e0398ca69bab1d24a1c4d57a88a47e2680c1cf28ed31c650c81eb14b5141e2838c7099bb171c13a4b218b0a51ba499c7510e861d3c39d893295cb028404f81e895c3013c0634ac59f1a0a5c877406d80da103253ec5f10519294675a8293055643c487084251d01274e05581e892674b6c11f49278e360cb4390463d863e0e522f7c5c704ed053631e85ef029a4baa31ec73b186218f2416c1cd26e117be2f789d305be1cec31e8c31105a2d32492c30b17f6246e0eb83548bdf274c16f85ef0e7618f46188b4e91b7144c5ba45efa90217ba445c02102711876680903b052a40022f7c63d0e7630c44e982df16a217bc1d082ad052a0e5c4e982df124a222c30e863d029a086446d81f701864ef42918f2091b7236446d8a5128f6230a2f7c933111618844e982df0c7a086448d8a5b03ee030c08080ff01a20ffc2f7846c923724cc4e982df124a18f40a6874327264da448d837704fa148c86583c103ee030c0b98f21035e0aa41959002924b14545a0491b8a4a0b7c10c8743124a246c4618927163524ce31e888b0c3a187c31089d305be053410c8749126615740fb947101864ef408080ff03be148c6d483ff09fe4fdc8728b1a9267155c52d49278626477a48dc3f707ea249c6ea891a911708640a689d305be222c4998a7c924b0834107892523be2462499c61d0c3e0e5c1cf83ab126624c4590947b0b2929f631e888b03d6274c16f814d04321d245a8892912562a945a087570a9a19bc461812927da2d2c5628a7d1aae2bfc5a484a928b92b16495892906ca51f457f49d3905a0534571863d1c0652040a689d315c929060e7947493a7274c31e861f0c4205343a48acf14822b5c0f9836b03ee030c08080ff0a2e148c6d481df00ea49dc27f8ae093a705344e949f38ebe0dac0df49d3959e2b9c56c836b212518f64e9863d05c225c24e9c14d0c7a27d24b5c96b05c20bd44f94997a90e1e4a31ec14d132e18f456282e113a52b160a689970c7a05345724997958a33744cb50938a2a521266ec2f5159d2b1617082df135d268e00c840c9337268c4cd82f515a5268e17082df136518f631e888b958a053439d8cdd1862188417083cb04321cec308874913aa22c445789b90eae230c2b2929d28e6260494289ab039e4d0c36994190fd2268c347888a99bb20b40a6873b186237e2562c73b27aa1cec618882d029a33741b2873b250a073c10c8ae3158a1d24a339419120e230a66ec82d029a1cec66e9093137a290266eccdd043218440f58ae30c4251cc4cb8ae715ae2b1456587570da6159406683c9247d337639d92bb212626f466e52bb83022b8c66ec2190e761d24a398cd9250a0f8ca3381cf06aa506418f8cdd118600940638dfaa1274a745214dbd85323c8a66cc5f1051520b60a692690e7630c49d5463d8e764f520a6c623029a28ac0a6863d05ee28620a6d3eb01aa424c66c863d0c4618b410c8b89169a0bbc55b935b029a0dac3af81f316c62df49b292bb00ea20b46de87fb14e20e941ed414d8c462e242918b7326b60dac3af93f912ba4af4315862d0e9205342548b83037e520c53853eb8c46336431e89d0837f0e940948549037d4e2600c80dd266127465a682f513a1424e66c863d0c46189c315862d04321d245c48b8b169a1d5c1d382ef06d607cc55b83db0fea21cc3ab8b73212619bca2c93eb0d1e2df4a258b1299b30bdc31e8b4f168214543168b3b0a461754248920e8c7b164c31e8623145618f417c89708c7b188c31e8b890b260be44e9863d8e764a7466c873b0b264f5431e4a7d8eae29f231ec6230c5a1cec308863d14e22d8c5c589d1271207ac2b28757019a2c4c1f183c90d1e05041d6943316613bd615582a91de933662c98cd894fb07ac28a81290cde29f266cccd905f2188c31689a3195a0d94a4b4cd985e64e2466c549b8a46468aa4cc36506d62c02a4bc5d5233152560268094a73f16442c7831506264e7c01554938d0252429fec2991ff548d691a92c090670b3c41953fba7fa4feaa48c7430e761c74234871ea91b0ecca46548f863e09e2a41c3bf2905523618989e4a7631a043354ad1841a082c10793b093232644568548b803a1032a44c20b041209c2a43c1650ef906fe0f581bf07b551ee30e8743062651eaa42c12903e60ea42a68861037f1fd43fc87970f3e06fa53ec1410d1e29f2a41c0c30ab6501c0b7816d248a2fbaa40c60b0c91314e2ad8c52a8ff4a3410d804701fd314e3058c52a8fb50640e781df028e040c08080bb248935ce1c78d73072151c60b883b328e151eea38838f28f305e4146547783be040aa3ac1df020151ce39d83ad28e207341f254718c3a1d0c1c88393041e0c4c146802511854f8e2a693e2a8df162c31753b98e861cec9dc546d8bce183aa34c17107660c2c1c854678416083c1a954658be2138a0dfc1bf02b9518e3a1873b077e1c72a2fcd390746058c9c24c618c523182a2ec52324dd516e1898390a8b31d5c33786b8a8af1d443a781130271513e0b88bfa9bd317546f4544b844e512c0a78da906b251043e85449844e5122a26c04b0271512e1138276a893))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae675c84df09923b7275ccec109963ae2a5cc6331d2d52de855829f22b552d68ae84df1f4d52ce89a912d09ae3e82a58ce9504be3932a57ca110996137c89554ad8caa19e253fc2df14fd52ae74b8e4d053e39b2a3dce870a46524aa2bce631c9a09147414e87a8ae10d42138e86a8af3a342179128a27344e4748842522b14fbe89391fd9d1a45242189128a24f449c21484371d0d449e74a842b2261434e680882d020631cc0364fcb9f963a5474484171d0d3f2e9f784250862449a55ec39b23f92a465488abc9d3f45fc74f8431233139e64f485171571249e4938e731cfe10a473c4927a1a610dca3d4805900a3ac475484291d5920164028437086246c2402d1b70856472a030c061276251e40a68927294620148a2923b042e0ffca54492781fe201603093b128f2053412087430e76030c06094a701ee03e4a51945722b63e9ca55871b124e455c344901907fe3f2c2d2912d0f62136c402883ea9570534a51914508ca52a6896842922b1529e9d89479029a528ca4cd1451d2210dc8ac5497859e29f2a49d1451d2210ac89654798e761d24a3753d7841e4f5a9f6c2a51e554ec6a398522990319a464045a58b4a084a93fd1db086246e2917d27f14b53e0691782ab1f020aa4917539fa02a4c3615b8f32837f06fc986913b082a44c2986c421085a449a858d0b1261916e634485b8a6e34074857829f22c94296851829f2021404e809829f21494c8e8a590a7053e4052911d223292e44c4209913aa44744a489b8417229142c691190b10536407a912d0a1054a448a638c2a1244a42c24efc9df18e14c368509123053e403a493c7430e76249a93fc39f163547f60b18c1aa2fb082410a802aa1d3526450d5087876a0e4a590d18d085210748be49e1964227827eed32315c53f367af90cf053a410a701cf81239a0a848744cdd824212ca60ec3a507322952590c36b13b5281e1af836b140d2c562ea86429497307458a836b14091dd67ee84c71f99163693f8b4c80c30184316858d28e605343ba874927f202243158da9004a50cc1f88523037d1dd62c69473029a0184316862b1b524fe4306860b0e924af43408775148250e42838521228a52145b24775811203549fc87510e861d3c3a480bb01f249149cf81210cd5163603080d527f2183407f846701761634317c3f318f9163631692bd29260ed49988e0318f90186030860b03ee0efc061855b280e4c340b7816d17de2c842c69244837f456489c84172259018630581bf19ba51cc0a685e70c5e171439d87510e9e1d0c96d80610c1a1d2407f8a4126ca148c27f85071e6a442c8a2908716ca521438a8713064e0cc488e915707fe43ec7d3818d225a0d0426d8a4a837f337410480610c1a182c39d8c310bce1d2406b862923fa03fc5208d090b2a51e49b28681051651cc0a68523037e141c27f84fd090202c43ba41bf8c163cd4885948514ae2d3c88e81bf13c20cac8ab81891f4d453e27f8507227f45648a2841d227133760308a410bce182c8fe860d0e9231b49f647758b2a12b492245ef9e6a406414e90aa80c3183430587510e9e1d249e0846708c211a405d80c123fa337410485ef010e03e413780f7248a51cc9b88113024205346ea8c61194e50cc2919139225a44fc84391571f4e42ac87d914f00c2027401f84db0ee937563a18749276117be30585e70bde375431754a589d2146a6ead4730e92179c30591fd0c1a3404636846101ae12246ea827699bb3374043860b23fa030405d8749180a2e349f654a391b6288c2888a2c9dbf45648a284292259337630580c1017611842f38cdd0c5e035c244827104163b7aa50c76107bd527e27f8506a93b1d843205261a4c23e92a4bc41d0852449a0adc1f302b5521e589835d1455521688591590d5e4572a41c117027151f620c8f72a8f710ac86b5479876a5174a3c820f18c151e61da831328b951de46d8a18a8eb0e941cc8a52a8e71cec3a494718d0a1b0aa37c6850d8943be22484888c7f1d8431f879d260137568778dd526e529ce641866a837f1cec3a487130aaa1b0c5168b8914e62dd45c28b150ec206fa936c0bb24d931b6a338c6c98d3519c0a7921f283231a2a2ec8ed28f24b4a6eac93300e637524efc1f303de277a527ca4f073a0ea45294a4f966a0e6c53a47a18da6058c3d086fa93c3293c1ae89e0962b307458a4b6596ca2e22a19c503286551667a380e51d3d4c162a69304a897011408a8138a867355c283540da32e484c357920ea7ef04e419953ed84f209cc0338932a7af4dc40154bb780862eda640c123096d246e185891b072126ce1898332934f5104a064975808602324b6c97512da0dac1b2899e92eb26cc4ba835d134d26be64089ae91b7145c46d4bc98cae2f224eec7430e924f5a4edc9dd06be276a4fdca0d06be27ea9f5c3f507e211ba9dec49114414dc63a8874f02364112551c17915454da63b083daa6cb09bc1ab52eb8a461b2a7e5c041007a3f2a95dc20f023e49122c6c5870b1a18ba93bc75f07b547f61f991fca47f296c771cb1b07462d4231ad1cd0c6a472a76bced70c7618d476c4ed79dae18e477151fd87ea2c848fcc0d70911477e3af8b4c9633281c1af8a1a925f2c6449750ef80de24ca76fc3f30e9209c4872807312653b4e7698ec59dbe10dc20e8ec49dbf3b7c20f9206a07f) (ReplayFast.packedGroup 6 0x356c21b8bab0866359c2bb8ca509d2358c32a8da900d241f42b280e301ae2f8c675863b27ce207440b8498a7cf15842b184a7020e043c9f38c2a97472e8c3bd4be38caa2e3c2bf857d0ac2157c2b1818103ee07a49af802d008a30ac26584a117c649c2633c0e919d5153e2b085630caa130c2a78c670941153e2b086ed0986153aa77c0a5005553b657280f912e953ae00d92d0a9d30adc5f854e78dda153a708c2b717f9382e01580f9022535ee04f80a5109910fe2b285610bba10fa686c25f1aa1323e04c84408cb7196c7058d7a8cb7196c0248b591c2249442db8c8f055634325eac1190055196e32d8bd49c1710a4705465b886e382a183c65b060d53962ee844499b33364a23884ca9c719f43418c60a9c30f4434c8752a99f0bd4a674fe98c4648f235dc5170d750bee17d87611fd1537603994dca9bf0efc39154db8d2e1b0a914c2190c99402680482a905263c9a868d229047d39ce86890d7084a39caa00cf671ee2105c7c451f7a9b647dca0054dd8b9a1032a6dce5f1ca6105c72a54d98d3e13fa9d6c3872759535e311925f29ab535416a538582c64e149a0466785aa496406e823c8ccb199c3328752a9ab036414754d18cbe19743a9419383da0eac05a8192a99f07d4a64c3a707b934be09a813723a534b66978d2d03d14dbe34a86930b29339e0fa835d26de339aa5ac76b253952ce3b486010d2619f436146418c2e125432044e78286143c27353af83e24ebaa53c7630e35527614a8cfaa92712bc2a153b187662da27f4c61901960202743ce87292513368ae9163099a44d2546d3b1151a097c1298fe8a91b17ac22a548b8b921d4aa3cc47116b211b2a39d10d22221bb48895093a6e60b643169092a11f505401591d300ce0b62121c24304ae423aa07c20b05b549ae0fa83dc962b1d7458a412b807a084c935812a9fdb163c2c8940f00552bb62d68aed0c1d27164e282f51fd927164e289ac93af0bd44eb49c585ee27127f6cfed1685518e7a78b529f5f3ebca5a94b2a893161ca45531ba63603d2a0cc58300d93ea6a4e912f22c6137c7d453d589b644aa9e3c5770b02183a047c08f00c601a424640f1892a03c29d8d10f299e4032980d12f22a213247d4523f8bd2183a321c2fd0c2e124432147e9a2de44623e4c7370e8251c20dcc2df073209f43b0861903720b240dd81c1278d06e63e487c70fd21fc41c081b9260148f63b4864c826716ac264810f285104b609980030259422e061908a94670e74519522f831206347cf519187e65322502c36706b6281254bca35154e0e8c54b4a79873a29e2527ca4f247d463679c829d215d45fe8bf842d23312c868c68b21230e104c8c8521fa2ea48f26e0c5f11b81421e36e9086a3bf1d748ef52118ece4f52841c69d28313a8634e94489bdf1a646f74cb18d3632c269bc6e12919156636d855895231a8c90f487d8b9a4842201c6e31a6d0c3e1f584028103125c040413d828204f2124d10f29aa440a030c061294e4f9412493b128f2053418793dd0e92528c8ad910b1e6a21b41528925210642aa124d3b1294e0c3c324804328f205349ee80610e92530c54880910d121a0400f806700d2086c63083ff29463a8443e8248a10717c41474ff1a7f6444480682b71e552a463a1873b061e1c741da871b28c60184a5394c527ca1d443a7804301f202442aa922e951b4224122901c911f171c447487d9fe22a449f9858d16ca12441af8a8c861f529c187806127ba4904a39814d0e9209244368ea100ce0244024887c9d433a841ab8043148121f62e3888f037d09263a1874f0e76442c806910f0a0e39e41249083117a171c4478cd2861f0184a6894a727ba51cc2f38749298621b443e8521243e49f418785c70c1a1652a6ac41722095346a5394d129a716bc1ff54d1a8e60534a6654cf8492420aa66d1092133443c21491029fe3426412f82531fe1426683882452131532e1b38369144953262e28594a98f521435886b322cd5316009801b0121490602394ba9f9b47fc7e6523da47a510c920829d1e7548be0bf92949f5f52cc26984d51f5d09ae13587bd0fe947fe8ff82b905460ad477b51ffa3fe3bf414f8f18a3ff0adc91751e1a3fe478421091eaa3ff10b420a91fea987005400e8090a98301a49f454bf80d2329aa5ec415085a109c8ff44bb897e2a2c26a84bb1fbd52be963846ca4c3104c21491be906f019c75c4801906e200205bc1890262002405b4a11a95e498450854bb8b62086aa4ed49d1f5e13647d0549d89ba136c89a548387764d82a3ac3691459424606a80fa8473171c11c4ff595fe0d8450c4dc18b8e370212ace83221e09548414e6b9cd640cc7fa8e609cd742447fa82451cd54246753824721213fd612e82511fe9510e91e829f248148be15282b91ff5467e2748124a1c351d49174eafa1c23aba8c0caa1074a28da3cec79d26013fce887910308623a0a7dec08302bd3ed655b849115513b7671184171c593b0634285228f3b1e74a4e4e65813a510a727cfb31f7a131c7da4e49867a520c19a426184c2399472f8e4904a6393a732ce6504be09147344e659cca3a92130c26104d2094412e8ff284c309847f58255206109861308247211d3ae62e3823a9ccb092473244f589ea150a723ce4709be13248cf4e47a316132c8c04e399d7238e472084c71c8d)) (q (ReplayFast.packedGroup 6 0x2f623cac17d265901ee0e181bd038e1cb41d187a1032201ec3ca49dd8016000c32d85550ba5204e2b28b5b0ac62dac40888130152000c445c945128e2ddc41286db18c212a442bc5550a75204e2b08b6f0aca2d6c00180a91026215c24383f3128a209242bc6210e861d2400180a910261cc43968945128e2dcc63084970952270c4ee853b17ae150c33580d7080e151453381cd02f605f418193d7165234e406083a30fce4a6c44083ff0df617e4237485389523182409c56316d501ee215807b0106357c6158d41087e0cac4098c650f661692428c30328bd2096243884d09d210140ec86df0a8520764ee84868dbf1b7c37185949017188442640a990161124054800b0006196c2e9c5650ba62d6a40ccd93082635c240bc0d70919202e054800b0006196c2b08b6f0ba737dc26c84dd0a9f35c4a108c4687fb15842b18b7a815315842b180a916f615942b1844916bd02a6054854e815b137c2638c3928962ef2054c5d310160ff440e80a9015a11540ec81d707ea000c32d8817091a13bc202856112ae076c2af8b6f1032137c26381991871207640583f50006196c2b285610abe073c0e881d312ae2d842e98817091a13bc2028b6f09be131c61c81a1103315743e78522902f1d2424085008ba7002c27484131b2502a640585650ac22d842e984e9015207943a8848c8153202c2e984ed09d20fd432d85610abe07a4054895716de137c2af8413085630bc5d7811923b1174e405800b0cb6174c408c56116dd202e005865b1016153a407c42b1799202e299856508922d6c2e9c4c71ba5153e00584571ae1128600a80270271113e008888a87fb113c1fe44998eca192a1fec5650ac2112c5b0400b8a9e0ff42e9800b085212845f68e0b085218cc2b2843f101610dc40b8bab093201a402192988943153c2e9865b001610a4319859b0aca10dc5d582b718ca128469386af1022176c407885090230994675480f9032319c24c454f87fa002c00183ff08ca494402a881d086e0adc5d043fd87fa153c00183ff1049153e21b80030cb6153c26e83ff1021153e32d859b001618cc3768b97107220ec42b886924f50ff62e983fd0cb6002c21486330b3635ac2a786ed1ac631d46af843717462eaa2e9c4290006107421b8d5b07fe2eba1fec4330852359c00188528017174c00584291aed002e2e9865b101e0ff42348461085235ac20e84371ab62eac021806917fa002c6b184e91952304c2e2884d01ae0232005c437175610746ad800b17e12ff626194a51ac52ed602680c687fb203c2e9865b08522fb421b8bab083a356c1fe8bb497eb10746ad4bf187fa31925f1c43717552ed69f38c64974715842b184e9182611245bd4b9ba5aa160c6544b8f808a4d2a407c5d3086610a46b345d38ba6119c2318459101d214e21b83ff1781203e001880f07fe196c41284dd086e2042412c437178d203e00183ff101e207621b8b9a901f0ffc4078c8f086e2ed2407c3ff101e20e421b8bc707fe15842a88189102350845ce47a7809e49422e9c00307fe10dc5e944b18bd6165204ec5650ac202742f2844687fb166c675863b1a4e1abc13283fd0942176c4258105103612c46b18ca909d2160c2e684b525a23274689810717c512c62b085630caa132c2538c2b02220c9468944a1808e01a42df8c9d04de02421fecd2707fa358c32a84a1103621945e843fd8ac613a45b5400b8016128440d8865104a1ecc32a806907e62e3c2cd855f174630ac04693e717da03e407b8ceb16660a4c65c400b8942206c43288250f6619542cd8045008e30ac5d18c648007196c2bb881d0b5e000c703841d086e10cc6cc8bd31bda32a46eb85b70b5e3224703800b1bfa119460882a91a0d002e32a84c30942206c4328bd11a75000e2db8003190a16bc2bd85790016116c1fe400b9b5a10fc407882110720ad46a9800b1ba612c46fb8471172e137414f8c4719aa4b949838c56896311941fec2b71815002e2b085630caa128425384cb0222311c1908d1c800716dc2cb841d086e10cc31984b110a60ff42a780031b4e31bc23282b717e9000e32a83ef0ac2158c2ee843f18ea204c40788110dde1ecc41084a1094e132c0058003020e1e9c2e985a518fe317ca308c1690a718cc2db85790b2e15dc635885318f231d43768bfd056e11945f88b9b1952300263ccbb51b4632a46bf4c758bba10fc92985fe97fb2f1c6c68dcd1949214e3198d9f1b0e177421f8de11012122c42982b70bfe2ff414f86ed08ca138c66744b1886610dc20e845b29ce15dc2db8c6b0af612c2635cba118d631e46548c74896353a46f08449096137862048da9178213a45de44b19bc22f045de84e9096137866528de1056e30026f0c4e91c2137366e684e91bc1539e22d85b70a9e115c60382b718fd2e8e01e8ba2a87f006c09c53e7855233aa705c45f1abd207640e865a991f15942b08c8e97c70d046064b978ac2539a250c5610ac61954250481d8afe15f42cb85770ac2157c2b1881d085610a42138413179a2e5c6f38d931b5241f40348ca509d2374c2638655094220844018be301ae0fec939802d0076311c60594ed1c152f8e046802d07f520762bb85610ac635c420e84370866356c5d58d6700d232942748d630caa2074049808d048200b402280471856319426584a1287e1dea40ecd71083a) (ReplayFast.packedGroup 6 0x14d4536844908c611a42a1879503b22cb497c83a30f4234e45be84a709aa175435a45358cbe15842b1853489f301ec2b1880f170215845bd80030cda1cc40e181bd09f216cc9328b7d0a8a11242ab846f14da02cc428839707462cb40be8795096a16e2428d387255d13e604e86a70006203c03d8563170215845bd866d0e62070c0de872d0d16198422485570f2a29b459683a309f2289a407c5610ac601ec5bd80030aaa15842b18b7b0db6112497086610a7516e63738390813b01ec2b1809d144d14d668f8b7a813b01ec5bf80030ac60274536895112a615845bd866d0e62157c0e181bd0e5a1a1c342867f296a2e046308b490a6a16e48178b2d101e220444487e70ff60dfc430830306ce0d745588b0f29c20d4c11786de901f1be437b85450bf2112423587a708e116e63a08d1e8a6b158c1d38b80813b158c3368731038606f4396868517020eac27c407b80f6079406b809d0a6a000c2b0855f12b2255c4e68b850d2e125c5c1862129a21d4c32285ad0bd21654202881908b2121a29ac561013a01ec06b89cd0006125c5c186210a6a14de2d686448a6b07942af80030ac2035c4e6849717061884a6886a725c61a2a27acb97101e35c2242c3df15e61ada203c74109e6120a04ec09d00f6076469581e50abe000ca68840729461a2c29185b30a6e359a203c09d0892121c20283f300f6076469581e50abe000ca6880df01ae077c39881c3037a1cb434b902f0ea61b8c482840709fa14d423689750cb5101e20283f3089219b4274853b0aae16e4428409d80f6077c00187490c521894242850107ee1984482881880f713d4924807b0a4613d43a1807b21de13a4240854302ee05ec0e687950a762f5c31686210c4a101c1f98853000619b439881c3037a1cb42aa85b9013a19fc48245b992c6232c46e85b9123902761f9802b0006207c4d5846f0b5a4a148c88663013a49f45d0d487169926ae02189ab232210fc5cbc42917c526ae10c912689f3153427c45b98a9a0e8c27cd37f260913d627a84f9109a16e424449058b66494400a85948b73188431280030ac2255c5c19191092e16cc2da85ad139a11bc23580c30b721572429c629080a123240cc81908522fd227cc07b09ea148c1fa80030ac2255c27c848d080a112c428c6870b29207e69a84291a4d13e64ab83f50d0e318227ac07b000619fc291443f800619843318651087d027600186610cc6194421f8633085218ec21b84f909ea344c04e84a689eb19842bd941f24a2118c5de8053178e13145ce44a78ac2158c6af8d6317da04442539255191d02762b0856309ea119c6af8d63197204442539255013913e66bb941f17a513d69e08d06887f15842b18dad1a3a374c08884a7103e203421f809d191e381c66a93c1181501ee00185610ac601ec27a86250c5a214432886630cc213e42408a290a26368c6e38d170222129c40f880d013a323c66484e3180121463a4862500064d1c2a785b324a200548c844f58006157c426848d09ea10142a783f50b66494400a80ac89630fd42d684b080f701ec92444f5a9a2198432e81e109f901ee409800309ea19843a494450c4a18a403d85949027000c2d9854f8a6e359c2198d708a6f10a42138de689f710a470344f58e9213ec27c407b8e8601ec0eb844909ea122203dc0150c5a188431287510e861d2400184ff09fa12049288d1f12b6241446e8497115e01ec639853702fa11ac48e860f073e0b8c38a8ce480f7347c46e820f041a073469583951196258c48e851300f510d62c18587080a002a054c1770055002e6308487091a114c0ef94d90b29000e2a780a90016379c21a800b00060ffc5e6465b8cb6359c2158bc08cb710d42138baa8ba7075c0ef8c5b0a8513ee3a18481281213f2241c1d90906150a27cc4fb09f2077c3a4848c8a9f02a40058de7084e35c2056c44b0b2902a62b285610ac602a40568b7b16c2153c274848723f218844e684971705153e409800b0006196c6e984c70996153a254c48709121d240ef8500815b174c05480030ac612a405683f710a226ac5c0896310a526ae2e980a9135615544ee49aba94a02b2428c563109a121c0ec84e91a562e02056c4a90ba602a40018851103a0fcc056884d104a07644b186db0a8502b605487430a862f5c2e984a910a22074203853b1026002c001865b1356125c2aa89d512c602b24d5c0a90ba61884254853b0aaa2e2a428c53b0ac615545c044a98a3602a425487950006204c2e98b970a0620741f98851104a005448e9251119601ec2ab88dc90a3000c40985d30cb6002c0548b970a8a12a43ca881d07e613bc3a18bd710a2150c2038503092e26ac0568015123a2374928807b119502b60bb817b039a0fcc01580c1253601d41ff80ad1ae121463108743037a256c5988a7118c2214451549ab8e8606f44578981135631844b888518cd604a442844a9800602a42e983f70a3613a4254848723f2188463088af092e256a5cbc53b294a277624384890e864de229dc53b0a7a1d0c9c545d38016000c32d89dd0ba501ee2a6807a93bb15942b18b5f001627742748b97103101ee094807a972f15944098a210016000c92880530aae29940948c4693bb15142b2881313ba2d9c51080a90a06000c0de872d0aae29940948795164a0e8c3d0807b270a11949288053054a))) (q (q (ReplayFast.packedGroup 6 0x7248f144f5841a503a254c3d1028e4114253c69906a91216186835088a71d0c1c84407880e35d467482b105322c0c5f5440799d2101ca1a8dba880f114c6748d3f286a101c65b8297000a087413987731a2235bc002873f07a21d341e9832d1a4a1b0c6bc83410d5e2b1a229cce9286a32dc2298beb25ce0a4c631445399d250d414b8cb6880f00141618cb687b748bc774818b1e590dfe0f381d50ad60dfa01cc03910510dfe0808cac807336e420e8437007108d62638d4925da52b20fcc5a90ce252b20e4d209098e480a0e1c10f099606f632a84a482f71db432340ed8a924dea05fc1cf250902b64cb815c8153230c326409d864649f203dc17b0151002e02194ee800701ec2a78003013a02fc005807b0aca13d4a5f94dd0ac62d7c548881f14422c1c1ae8b3b18624ce4656407b80f649441ff804f01fe002c05f807b24a2003c2068583194e013c001856516b602b453289b9195a071c32284630c162d9c2a680b5180d02fe00585651442002c2b280ad14ca01ec0018b5b103204a4a0f925100a630bc20f8b9c815b002c2b2856116c2155c001800b0aca15845b0856316be24ec49e807b015a1e9c29a84030b2a1a7c0b98731038606f4396925100a602fc65688c3038e40bc59280ed0c8902b60568003001615942b08b6108ea072459281f9076606d20fcc6e702e60cbc19483908393158c2b2800b16be24ec001856116c214d403d893d0806165434f85f902e61cc42af81c3037a1cb4076832f0366501c0e981f913722cec0e48b670e121b6c305875316c64af40dc8ad68393000c3368731037a1cb41ce86f717d2222407487fb07b903b62fc866d035e06d465d81f9072e1c545108b3b16ce1bdc44088890fce1fec1bf83db06060d741aa8b06815b000c005856500f61cc40e181bd039202cc06189b9015a17e4235823505560a7c15a8407164a4b1c1c08cb90fda1e1c21580ec880f158c2b28b5f127a24ec05e80c5249e15845b084030abe1b9ca0284ab16b6101c1d98d4f1a82136c61342358ac615945af893b0ac22d8429a893d0806165434f80bd018a493c0b9855f046a1b9ca0284ab16b6101c2298483865a0c9c1c8445398fe319426d8c16880f0f3c06280bd211606948e9931516d108d62b281810ac22c94963823518fe319462882a318be069460b84db007e1544400883e846b15942b08b6102e60cc4196832703620d540fc8b0714422cec1ae83991a4502b60598003001615942b08b610a6a05cc03d893d1276158c5af81bd0392100c05e80c50b2a02b42308559262e14f498384ab164a0a3c345802b296a08d459d872b15ad02b627d8d7680f7000c2d98577001620646d484f48017101c409800b015a01ec39d873700064e3c2248d1f0e16213434581c703b2035c3b5848308a62e2c24b89d489072dcc24b89c288a7002c2418737000619b439881c3037a1cb4229812706520cbc9f18391149d114e2418453087d120e53884971301114e2038129187e10cc623443f9456125c4b841c78ed21d9434540ad8ac2002c05681c70ac62dec0018a2906d60d945a58b110eda49f45c18323092e27341fec1fb07c1071e056800b0ac210fc0e38b870ece1d945a583fd1705071e21f80ad090a21ec3fd886f0fb6002c39b8561037a071c2418b4b08a649da241c00b0ac21db42fe8b82887f02b4242887110ce002c001866d0e6215840e3872d09062e0c24b843f139a1d9c5c393110dee0eac53744838eca1db45c3848316951216001866d0e661cb435c84330d6d120e39b886f10e21f6c43386f708a70e5c1d4839d14de2cbc915946906060d24588443f815a1a9c00580030c6217543b787091c0d0ff6001866d0e6606f439686330c721212056c00b07fa01ec39d80030ac225644ab8b850d7e1da45c18813092e273406b8853015a21320a4c14906d60d7c5014149942e0d9457e407b80f6000c33085910b1e15ec005873f0e761ce42b0856316f6101c27e81d7039e077c0a48a29109a113421f85610abe2dbc2898dc717820ffc8ec8d67099230fa21fc56100ea01fc32d89cd08b637fa203c00b0006027635f852280f7000c330800b0e761cdc224848709062132005c0030e6206f403d809d094e1514005857b0cbe198432e8407091612a44088bd70f2a174c24184fd109a222c3108a6716522dcc1d18497087e270c2ea863b0c662dd499b8435a7e22d02203c07b0ac211245b7400b813a01ec27c84070016251421a8c610892209221ac07b0006129c27c85ad24ca2dcc22480030b5a16cc2a2866d0e62070c0de85570aaa11bc5338b7701660eac428400b9026027427c840700f6157c4a2800a880f0fdc1fa83f31039002e630843500161b7c2ca8453109a07942038752894f129c27cc56100f62dba253c09d00f6000c224853b13ba0fdc330840509d22514253938d0dc61b7c48285ad08d5129e0018625120a153a04ec56316d601ee04e86a700f6000c2b0856316f6203c25384f914da14d434585b30b5a112423545358cbe198429f44f98ac62e042af854d172a13e431094d10a6e1a2a27cc5630ac22dec39881c3037a2df45c0866d08924c2429d8b2d0cc20e8c34588510b6630ca253c07b0ac6203c5c0856116f6027435380030cda1ccc39881bd0e5a151427c85f928aa1bd4328865f0cc2221c44088730fce) (ReplayFast.packedGroup 6 0x215e1f983f711f61f44480472b8c2e1caa2c2c8df184a247a288c0d7091d141628285030b1e15f42c585850a22215c46389428a23253428888d112a9304621991e4981b0f141e582ff120d302e30b861917eb24f45ca89068a0b143428288c491a32fd446888c497eb140c42b8bf511a3144c28188570a222342463c513118d301e2ad88de9803186449f494d929a145c4624bffa78634e25fec2f5016a306a5fac51712992fce87694b720312fc65f88f21055242aa5f8c293053a3cd25f6c2b720792fae2d5920a8fb3169c32b81110fb221ac61a4be98d320d4a0e4c1c920992f8e0b8838c97b34fcc2098429240d072682c841720e1026e1f883f307ee072420b9215098e487202ec09b00b92f5e3b5929e8d730c2c1a983510e821ae25eac69917e52f4e3b1946e979b3f8c2649216978f0cb419881b497831d0438e429185ea0a42546c5f92885090e1218a8c977b0a349ac45378db600941f8855b018614da25dc50309752eae1f983f516fd0bfe17f859312552ea603092f285ff24ac5d485b911bd020617f80cd0c2e02025d4c92b17522eac5d7c62326712eae0c08025002e031c2be858b0c1e4faa5d4d21112552e8e1f983f70282050c4a9c9130fa2254a5cec9610eba25725ccd2110c1d2e5e46f854d128d215e34b94448db70fd41fb86db10ad2e5631683f307ea038424741cf83ae073c0d84b938ed21b0a5bfc621090d2df60b9939896f70fcc1fa86110c2e123c49a4b4997f61b74194871e966f0fcc1fb81410286243a11ac5a70469243e48787d112852cbe34c8355039e0f9a0b6c16d026a06c2592cb251e1129e66e5833c942f285c5888a7929ba492c9d29394964b49747814b11a6e64e5c6094b0fa72e329c16c4b038d8e1dba57ec70d0e0a1d4a579c45d10992bbe2d689b895630c2c2534a838d0e1b1a53cca1700d24e5c65382d901aa024a50bca17012529b6523835694ab0c2c1ac4a478b921a8c6524a1780d20244023887d0486285c0a68a2926722a92518c739186128a655b82e31505289e8f4921309be3f4a127c5c90d2e3292121c2431c1e093a50bca1727e22a1250bc7690c9a280e31094be93bb179c2f4875293af2a1443f814d0f39274e166935d173d26161d28984939b3d6483149b9a57a16542f6925893573f4c0748ef0932f4d7c0fb81e9020202e492649798a6615724a8c5e70bda4bca4a2d03d05523d6a482ceb5120a29541d48b36920b0e6c53c48918ada048c937488b8e921cec36448898cfa1a0c2ca488783a2496243dd02d0556466a43ac979243521c666893b290df518c7a789d690c33f0c4308fbf09a63f1a430c4d509ae46ea428d477207d18d68b78634906f0a3414485f3072120ae34c8358904b1da4054481f85b2497c40ec21928d9201e2f688068587423416190be903309bc10d48138cae0c22127c2431fd6093c81848118eca1932121c25b0485203e39c87490c99201e5cf828b014e0b62400d2a90259143e831863b20e1139e28781431c1a139a3cec0d505b11e46046804704e51dce06b880a8e8f17b462b46eb872e4b044488c708b830e5c2e082a71b01170643a901f05663cea2b6c6a326a111168b48f3d054a42ca1f4c6e507290f0e2da821a861f089c16c429183ea0e9405a931a84ff0e6c981421f8a96366a0f0c28901b6336201dc03b080e07845ff9437198e1e742338dea83c3087c66394351bd60ac467d403b807637aca1a8cc703c2087e14b8cfa83c300ec6f59435198e0784a4e8d4c83c30fe43b98d15043e00ec6f59435198e00140f081e503a6076c196832b1be230f469684df15dd087e1fc821f05220c3c197827e861f00ec6f59435198e0a7463b429198ee35341598c771a9a00ec6f583d3061e2ffa10fcc771be2087c63b80410b5600ec6f58bff078635341488ddf0ada13645cc43c3807637ac1e9830fa7820a6c663421f807637aca1a829d198d00ee10f8cc7007637c41878c7705460cb46a6430f843e0a7c663421f843e3534a1b82b917fd087e01d8df1286e2ffc15b832d18ed00ee01d8c77043e331ca1b82b717fd087e01d829f18ed00ee01d84c71b8a324468a84df187a13646ef866d0bf200140f0874703ca1cfc0e981db06561c746a6821f17fe50dc0d38cc706f234b41a08a46843f00ec26f8c3d06560ae46a6403b8b460fa41e783d30f3a331ca238da10bba50dc5ff803b1a3602643ff8807100620243c88859088a2ea44008c3d10361774002820317260f0c10f8d151922371432a810f094652b4295830f108219dc097868d09ce1bac2e0882a843f04141018657021a21043b8821f181920060028203056e31dc1928d150cae21042df8de48f3b0a6467d47338ad24d4a398c7650c161dda396c0d526151cae18084950f391bd632a810f28611b8e84f90f506f244020ddc92f146103d60228bd481df03bc0dd80f48d73075c1c846b78eb605942a58c1a81e3033407846b587364c0c0b193c48ce31dac1f1465f829a193232dc76d07c51916370945a8ba71d9c0fd83b107c908e611c864c8b730ee496245918ab6537a2a7c289014e274a2a1ce471c9d0c1e64087d082230444183453f906e0d5a29ed1b7236210748d7453b9e160a6c792453788da523423a4535942a124450d44fba88a13f40f4811928050da61b492cc89f328c41b38b528393)) (q (ReplayFast.packedGroup 6 0x23721bcc8af003a082c00a837b06f2022c7334379915e0dec00e8209002a0de40458e5086f723d403e88ca86f323d400e8015048a091c0458e9a868f43e41bc90a6868b128427a893b0c82256c30b8565041e082c10693f9282a0b4c45785d30e921cec3a180c903b207445688395122224741a2928512510d161e4820f04160834180876103ea43e4853908506f60df41a2834725211906105820d244d18be3ad94ce8ba722bc25084f5092a24ea2d5c399074a235a2c7c931074224622c5c1f50e5516161ce926a89eb038431684f48afb17e490f45639e660a7480a4561a7fa410a297c209041a14bc29b8efd052e3fea29bc29305523c62297c209041a4f22250c2090416128413988e4817f0d4c1a88739017d14463ac85fd0ded1286104820b048505f61de84a0827705f409d4505841e08341da88ec897f005c06b83d1029e1a8c1aa8c732576028408044bb8dfe1c9c37e447d89d24dca23dc391071a17cc27144018a2e37a21fbc6bd0d7e1d4a1f9c5ab0b3a40721f8ca8b097e12ec5e643db8a9215345c342ff87b63f6a133cf57239206247e0413b841e08343738394813707bc0f688a68053054c0ab8e90803f007c7548425236d007e20c84171d61005e1f98017003d00963fb83d8803f0fc45904017929e005c014801f05fe24ac3b58c3111320b8445f401f8052005c17b82df119e3fa445f40178276099c01493f112560d7404d83f7002e007c04880250b160a3c01493f11256253c17b82df122a4dd448443f78052099c04d80250b160a3c96b93f112560d7491e888b12560fc41f9851b09c2488c16f885687eb1d8ca3843c7816a09f478a43b18ed60f8c18f8b2e86931f843d642ed8e861c7a163c43121bd099e00f8017011a04ee1f8862e8137026c1ae89130136099c1a483f707ea1e544ac80290d3224941858be9044e2ac40eb813b07ee0fd43ca83f30fa2158c0f9890712ca0b1c46f82df05d90b1e012858b058d0d26014830b17d20fc400b83f3184631f2163c3b3058d0bb61e2816515e90b1e146838c84cf026c1b381f306ba00a41338b95058e033448688ef044e0c2c5f442c7858e026c1ae8912858f026c1ae81f306ce099c014801715620c2c5f48227113e308c68042678052099c34c82ed124a0b1a176c0c9005200942c583f307ea032c06688fd15620c2c1d842c78052099c1f983f70fa20d24163851b17a90b1e13380c9005200942c583f307ea0bb445088b311522ac418582c70763075c2478743263d0bb613383f707ea1e541f9893705da0b1c47e890310ae242447f8491080212748fd42c78eb600a40e083f707ea1e540678939118e24fc558830b05d6075c5f48935043a151c24e92ab106220d43e587fb058e0f7413d839707190d260148025121622dc0678ab1061625040eb8be90a221d0ca4b839484cf23ec06580cf114624dc48640ad8d320d5a04dc92b075a19c4014c8cd013600a44b08505128e247c6068ba30db625641e388b103e223441a4892b0ece0ec423d80ad06ca0f9448981cd04cd11ee1a482ff0052247c04d80250b162ef446f4349878e22c446888cd03e2026c36d89590052247c36e8ba312c230344a385050ebe0dac05688df28d2244c17a8349276d02b62b080ac878f026c36d8959119a00a448f894712c2141496488df13e6026c014891f0ba624aa0c9c82d04cd02b609480ac8137251c4b08193128e163c2be868b0a0a0fc4291809b23e9064e337896481db1d0438f402981da00a446f40ed83260f1c5be894712b2151c07643c7928e15142ab80ec85db1f6c60088fc81db064c4b0866f0da6163c2be80ed0d160fcc4a189590ac205ac176852f0a6e25745d5893d078e11f423d9200878f1d5c36983c7108a22049fa894c8a6f19bc3ab884685db250c33787570da60f1c41787ef110221249fa86f9181624ac1cb865b12b9064e0768964805303b44b28181172e00a4462802905da0e8c4b087570da6058c1bb83c7004a162c147819311fe2e5417f893512022ff42b287f11156211406a8b7b25ae25220c9cb3703d6058c9a187ed0f3e34f40c98935126e22aa014c3a312c21d5c36981810b1e15f4076868b06ee00a41f8801707ee19bc37c88810fce04e450e83c107aa0bfc9a1890681db1b6c07642ed92c20fcc1fb868c81db256407689611286182c36a85610eca0ddc1e383f107ea11ac23785450ab602cc29b875f0b0a0bb43cd453787ea0fc4305846b0ab611bc01280171256520c06342eda63a2112076c95d12b22e741e389610ac21b544a18c0b0e6a1f2c1768561173a25844a380ed128e2e744b083f1184a175442384c723d503b62b08c0b128621243f7884510b603b460388df127a0fc41fa853708d622c42fc82f90c810bb65ca8937120e22c413e82ec8d1b1a34347890e9153185c30c88a9172a22823edc6170c3624223bec0610f390d2645888d10ac230343ed877d182e0d240b58303289e247a612c93d09222572288c3f307ea144260bc8df181a22c40b288d10ef92fd61d78be292ab37ec4aa49bda13e403414f911092ab427c806829d1e55254e06a830e929f0fc41f99222908f250c606850518161754423494d937a24aa4a1c3f307ee1a3434789528ac7158c2b0894e926f0fcc1fa91f892030dac78948d1819a032c5fa48c787e60fdc48687d1126d) (q (ReplayFast.packedGroup 6 0x169c26c86ed193620fa00ac07900ee0d1401282e7048200741048015004602cc14e817d01ce05a2011c07d013601dc1a2802505ce009c10480230416083400a88c10766031c77c8f0f048a255203ec077068a00941738241003a0824105801500fa022ca2b409b80ee009404d834505ce0824106813b048e4bc209dc3450416083413e907e813701dc1a2802505ce090400e820d002a022c13e8e6c804b01e401288b500ee09042848027072e0d141048023041a005413e88a502760ecc1d688ad1136031c45386d10a962a34172407980ee0904284801d0412082c106801502c1009603b82410a12009403b8241004e0d1400e82090416083400a8505077e07fc46b402580ee090401383970412008c105801503020eec2828509018e026c03c81630b1e22941bd8167276a3c3c3c28245004901e603b8241068a0074104820b041a0054282850900f222940ffc27d02c101e601383bb0a0a01e43c38023030200540638077048214241a2820d078e059a0b4c08b1c99059e1a280cb0046060400a80c700ee0904284820904160dec9da8883048e3c3a03cc023030200540638077048214240138397068a082410587f902ce032c9da80b500f23c3c48c824507b1059e3fc87ed00ee09042848027072e0d1445388a510c64cd203cc34504fa009c1cb87cd0fda0b24397933480ef0df403c807711f101e6284889d068a009c011820d002a14141df88e9018e0f1c46a4077913a22ec0f8856d003a00540458509068a032c44b8027072e0f2c10481ff041a1adc46a83b9076623ac47480030c5e09f43fc87f31cda429c7fb81cb0f86039c03b807902d2059c15e87790f62169235bc89d03e215b4284834501960f2c0138023002a060405a80c70d7e1adc1d687a511d11ade0c086e9004e23ac1e086b7027623ca468c6970d89155e20a8f7282e7155c0b988d091bb01c465148d9917206ba469c0af0bea0a32468c1f72541233e06f802a904b21f4003c48b29b900060008007025d129608784a48667009c1e7888b0f5a03e407b831106660e443a281128f2b501422f87948b8b1714a454017802e2092466c0171371231e00b8996918b005c5774889802e2222461c017273503d600b80f48017005c00546df802e1b7a03dc01700f502a600b80a8917f005c84748b9802e4d7a45bc017296522ce00b936e9163005c69748af802e4cba455c01729c522a600b93d69147005c93648a1802e31b244fc01718d1226600b917c9117005c551413f802e04fa440c01721c9216e00b92ba90af005c6304847802e500a41ac017171920c600b8b32905f005c95e482b802e4762300c0170c011fee00b88c28fc3005c47b47cf802e1f3a36cc0170db11f6e00b924c8f97005c92747ad802e4912015c0170055165600b85948f434f44574479b8f360a4c99d479ba0020a5c78147358e6a48e23afc2cf22e91d5e15482ab1ed91cd615482ab1f291cae64f8e5e8e4f21b44aa46ff8e86193237ec20f041620aa2c2c75b0b091be606b8af28d6f0ea435b42fb83ea0bea187c623061d1bde2cf8d0c890b051c242417782ee524a284c50906891b6e05193ac8007000c67b46bf80062fda346c0031b69174e00b82c1068a474a2d5c3c91d8502de01b80b687470e8c3d0413d840e04f22b1c3d513c114be0f59304894333bc645437986ba384a174c209041a4c8a0bec209041a158c85341619fee174c83f40278b56009c2508378804f0de401383bd02fa16ac1a2820d02c24d520bec5ab041e083401388ed068a1afc452868d124205f448c852f0ec202cc24b82e88d1b0d14107820d004e23b435f88a505c21a3235fc379018614bc2d5c3790b56030c2d58379004e1af62ad8d09280d1a3e06b884c8adb083c10581410286239c2b688f08d1b082430590b08c833c5414d8ef88b570de401383bd0c8216ac1bec01d04120df22d5c5ab11d5190600e8209041600545e5820f041a009c47685ab073223a22d5c01d0412082c00a808b04c1163e48c816311b105f6013820f041205f4199437986f2083c106802711da0d1413e891c86f3083c106802711da0de42d5858f123116ae107820d004e23b41a28023002a190406388a506f60b8478a4379804e16ac951820d04120de41cf8ffb004e0d1434682df05c60aac496860b219d1a361068379073e4282320d2a3004d0de62d5802706f20e649ee88d886f30d141bc88e105c608348504379841e083401388ed068a4d841bc88d88b57008c00a80c711ba0e7c297458f841e083401388ed068a0de616f85ab2141009e0138379068a24a448e827d0b1e0d1410682df214105861a282df05c2229a013c20f041a0e340b8813b004e058434788dc82c3083c106838d02e2190405983450d1a0b7c013875b02c20e3c366858f0412306c35e85f921611af699b81f311711a3e2a589568d1b0de449446418a5e163e0138379041e08341d383ab0b1e2f8c46c402786f2083c1068931004e0e641d2892317c6238a013c20f041a0d14320827d12460e340b88027041200549fb464186f224c4107820b041a420485a90b70682245c27a896706d6234a2e9c247011639b2172c2e503de4cda27ac20f04162fa21bcc3fd06f11286061852e86f308241bc801d06fb082c00a8bca86f7235c05a88a486f3258c1bc820f041a0eac1d0891d17ea) (ReplayFast.packedGroup 6 0x1eb23a5cef51f320ac47724745823607a229acfad1f2e0adc774435f86ca0d7c29a473d8a0e2fca397c06107811c8684d93228e374bf4059879b202a0a7485346d587521b165b3849117151afe2488a6484070d0444a41bd800a080c6828cf119fe342c0de8cf88593043c0c4803705921e2c09841bd8b4217741f685270caa210c2ba880d104206f235bc2b50d230acc7c5445180f61144058466582ea00aa249c98d09262aa227bc4f726d5192e8f093f28c7f488ca5f93ee8c5f434c7e54617981e32022b2c76b0ac9023e40b808e8b1f2adc248898d102e2aa22b2cb2f0646163a285c28302f24d1492c43c98b5e23320a2c5650792142c0a287a30d2112ee2a684ba80df01bc03581e8804b195401245df952212d22e2c047078516f62de85c51fbe13647e445c58982130c7e845bd8eea3f922d2c621109a122c98a458f8d321b0a2b8cf391e5e10c420b8e1b297e3cc22b6c7490b921a3c206400d801a237203cc00d00f115ae00685c487ef00341fb4569801a274a2b3c00d13b9157e0068afc8a9f00344634549801a153a27dc00d09f514c600694ec895300342544529801a3372284c00d15c91416006866489cb0034a6844b9801a4342251c00d29c1127e0068bdc893b00344184121801a048221ec00d10550f6600692948797003496d43c7801a22f21e2c00d0f9d044e006811286ff00343a941e9801a07a21becc8719b652c2172c48b26d9079e006820b0e021c2430292db0b290756788826f1c3d060e1c1830b109d00e60858183026100365df800d00720754231874f0e7a192c006803903aa079c232837e83cf31146db81e7105107566b081d5195e0b946ae41d5988a0df40ea882886fb0df4414843317750df621c882886f7195c1a08d8324b62f42173c6450b29078e2d681e285cb107441442c99012206c2ef42bd806609740fc4247a4e61ffc082810d0cae360c2d3927314f6200c1b29452848b030c5d241e7884210e45b641d59b6e10dc20e81d51785078e2f687150c1d06f6a728009037907762d48cbe804317542eb8a3a801b008400682bd0ad21a1428c41d5995e362a07ec57117d50036006873d03aa4a145a0824503ce078c2b481d503ba091c07e850706d634b2123c00d16e9091601086850579059e007943e81fb0034511405782ce2d6a006c02100ae16cc00684c5093d015e624800d8e8a0af439e8545001a1c840108c2100ae359426d832f1875015e0108c210b66015ca108c3a80af00846108c450b7900360108c21057a079c0ea856b0b5a182c00680571aca119c6d983ff01f9015e15e80210e2a30840068d4b048a151439e81d503ba136c02b8c3a801b131415e860b0042091c233800d03ce07542b58bf9283e03f607e8cac848f131426082bd00421c5412285450e7a07540ee8d43185a015e1f28b4921c1008615e85450e8a1cf42b485670ad61c6c02b948d08b2008425982c9048e37742608d7c848f130c12342c9848a1cf43a28545057a1c6c30580570ad6118453381e703aa2d6c172816705910b960f381d517f202d4164c10113850af612282c9057a2dda164c56707b60b242a38a748593159c1ed8a6e80af09142b3805705920b9417383db0c162e0a173c56714dd0b962a3854914ea182c53842c980ae0b242b3856b05ca15242488b6085cb015c1648245092215ac53242c9859236cc60a8dc309ba0b92164c4c31b85015e12282c914ce17e415e8b770e8a1cf42a2871f0c162dcc2b38b6f0a5215ac5ad8617072e1d3c0f383bb076a2d0459482f703de06e499386b50c7e2b6423c827b00ad0b263a2873d0a8a091415e8b770e3e0e5c30585f90e9e079c2b4855f0ace15ac5c883bb076a299c5ad8b6f16d62dcc5a08b2902ca185c17b8c5903de1d8436a86b50c7e1fe43f881b904f61fbc4228ad90a62139402b42bd848a299c2b3854b16dd033606686170bfa4a3a122c2bd0592308462282450b7a310425c8c3a848b159c12282e716dd091612283bf16ed0b9e164824503c607543a5832306aa0ecc1dc854503ba0af40d780c3072e15a42af856b13862d045948b5b16d62c2451181f1078a1d6c17a926b02d603340a28ac28593311416442e59896130c26c8c3b087a30b2164c2bd0e7a15a43a586c50a0e37cc62084dd1052252c5ba42bd848a1cf42b4874b034a0cac1978c450d8a141c6018c7b055233f2123c4d91ac9091615e8d47048a0b241238745074e0e8417385270a8e0b945948c9727610b9e39e856706f50b2615e854503aa07740d88c151b650af6122854503aa07740d88c15280e1cf415e8d4b06fa0b9c1648b7686fb1cf42b38b87074e0dee94e8b4a85cf15ac2a38b670926275215ec5690ace15ac15e8b6113962d7a15ec24503ba1514a0382bd0926270a172c73d1a8a0b261d083a71652491c5a042bd848e159c2b585471985091e2b4856717022e1c24e8b76848b07742a281d503661d1439e872108ce11840d88c150ace09146ce8d611b66149c2608b6e848b07742a294070e8a1cf4390860b0ad632b202bc2db043a015a0ffd325044e3a8410a8217090a20bc461417d8c0618242ca41698c0a18344594167892a2dca0b0c6870cfe165209dd23d28261fea073d3e110d9026e0d1809480fb1e440494079808625d401580f915c901de95f9426804b043c26484a28047)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3acca5f91c091370a9c08b82ab05523d7c8ed91cd083a10dc8e0842f1d6519f615381170556476c14990cf05523d7c00082cd059e19f48dc91cd083a4704a6e845b109919f621491cc800f116c003437986f2269229bd1bf08623aaa08bc0010cfa188c32687370a6e226c3a388bb24be07641c881d1014627f423382a708d2201401380432766045c46148bb8cfa0004311864d0e6e14dc44d82a70c12119c40280a30e8e17b41e980270086019c015817507220c6c08d85950ad208ac07c808a91370a9c1548f5d1eae0a9c154867d0c1210a47a9843707fe387a421c459000d19f6000884301aa19f444d88a7804e229a430c52310c1226e1538537108619f444d8467100a1d1c05183329137119c4028067282d19f6000884301aa0aa415380271eba226c40f82d90e761d0c10c814d105e19f438f8463116b36947ab489b854e0aa47ae80011086035429b85ed1136089c11588b4916f10c47a948b59eba009c2098f57020203fc31d81f701123d040dd81611c91226e29b8001059e096c42182a9054e038c7ab80ff142e163a421c2a70002210c233889b100a22b601388a5114f207c16c860d029a20bc33e9490914b03744ba489d91660f1244dc843176e119c153880490870004421939705520a9c6568f5690870aa41538f5d05520a9c00088431ea611647ab848b29ba10747aa48438002226c11583f90b3e096c15482a7082e10c42168f551c3e210c5d68ca91dda2ee244dc2a9054e105c2188f55142e387a30ec70909c9045e08b81b08a6f0a9c149853708ce431430e84291a1d225ea3685c71112524244ad25513d9220e3248ba4909f0a541579006906320c48204845a07610dc728482ba0820ab478448218852107481a90370fcb01249a5441383f60402000c4130fca4f0400088948fcb213c000c41311a60004422903910560ff4410888328ca138c3478581207636a43f29036910721146c080012082220c13984130bda0a2c00088452076009c214841d206a40dc2d785cd26e650bc2ca831924f9220e20988451b024f949df48458826220c42293c1112b20ac1fe82790c922a12441c845109f03fc4154845855620ac1fe841311a6000441088452782519427191c30d1e16048e68da923821f9623c884f0fc92116155800105523d7c0008413277e004400c8f5d012209cc2f6828b1eae009c214841d1ea63d542d785cd26e650bc2ca922d24f920ae4228279105521162098845110620aa422c84508261fb46c048459056104c422888384e6218e0218067062d2116000841305560aa47af87eda4ea4efa3f2ca7f15390c5e27180a30b020c5c144441380021f947fd8299052e410c77e8467206a2afc3f280011ff60a5c77e8413207603e43f6904104e620c425f93729063107481b44bfa9ba12fca1744138fca00047fd82971dfa0a648218467206a104c4188e5088271f940008ffb052e3bf414c904308ce40d481d842f082640da418c42b0c391fb600087ed1ff60a6414b90431dfa40ec23390350856104c7288a17206d1fb60008293055614dc867861d08ce431421584131ce2285c86347e58556000414990cf0a6e433423390c5085243223bfd2290275000614a82a700020ab477b82af200e4014800846708523ff2303c161274112661e5823e885f01a44ba4271909a32b2016c7690dba181c459837f0c3e22da000c8d304e200b43b983fd00020a9c15693c1154a09cc78494dd1e021074781402d84e20ff400085ed05164efc00c94352782009c542802d085e1b743b18499116601841bf44998aee086413984a3047d10be15682a70c1e16bc592402d84e20ff400093c1277e2a142f6828b003250d415687ed07ae0a9c1b7802d0c1e517401682731e1248b435781e71e190dbe56982e316a509c64158001010b4efc02dd27504f100b62d68f090d5e3c32000c5c128ca12642e080a30512138c2c094650fda0a9c15793db11a60f5c418884501c60ff442782711cc2218c007802d0096013c11f8f9920a60cfc0a9836f0fca1e3c3bf808500b60004217905d099241cc23e906e90c70abc153905f0b820f5c18b80d3045a01cc247905d20d211e459f8af906ca285218bc027005608fc0ba831708f5213e0518289004e010c043888b109e11ea422c7ed07ae21149d3484f862200aa422c5c101460a242718581258a0f8404a93b3039a003c138847b061608fa418d411106219c45d248318b820ccc13c44998fda0abc9ed882b07fa2a14a0884989057261c32d899889331fb41eb83fd10562a1424c8d8e8fdb1fb41538295055e0ab47fc903327823bea415c3fd10da20c44154843a7022512415c02707fa20ac39c814d0c9a2a12418c1f707fa2a1c0a68a8525ea15dc2c085831022030c9858a89262a2a04345866f201120ae1e8835703be052c6808a410086153a414c98b28fd20863f6825704ca4102406c609002d1fb6814829305560aa485b917b27823d02379c6ed0de644923e7d3e107811f3693a80c6829305245c247c3a04248dc8b447a59f024e7c8a547a39e0e41dc80d47918f9614023c5d0151e660acc88c435f86be2d923c3c01b12e9080e0ab82028f0b02ac42d45638ac6296a0ddc92f163206ea1afc35f0f0a281c8744785a4c60dac24889fe8ef3404c89e4775a03642b414f91608ea716a46a8474f8176) (ReplayFast.packedGroup 6 0x874002800104de0a540728215004e119c9e0841908c2142c5d282c7285e4dcca6e807311be18840e889028a1716e4908865b11c51066000826f042e009c29c850a858f39cc20c82c71ce9106620b84191cfd14e6153813b0299142e000826f112e0a9e23384610d1e14e2072c0e5004e000410b833305b203743ce8215011a09da072c001287a0394153800104de142c45bc90524fe0ac445b8f5c914f38bc6c48f90854f08a40008027042e0ccc668889904de085428582a725e61e2492c80c729ba07440b68465003d221e4438eb1120e3ab2443c887237e107c8e54887920e247a285c00104de039414a82af054e43c43c48e8129ba4b72072c0e5004e000410b833305b20b540ec8807042a230c1888391117a142a075c60311e50396000826f0a160a9c96188a7035a2384443865b044e08743988fe911de25b447b80e501d50a9e000943d054d241e20e84371d5523ce3b48161118f22cc36142a7804e000410b822b059a08a4153826f06664b1c481488784de229c07f450b804e000410b8333042a23e400080271136142c29bd21107c20754443450b804e000444d8229044e08ac13788a707a6085c46392f30f124964470850b29ba076448388e911e250f430288f3003f007c29b91ae918f009c000889b045208ac13788a707a6085c16685ed054e176c47892c7118e21bc42694dd195a247415691cb1d5a247e21291bc923b3d8c7a34903909a14e2463c00104de03fa453c215004e211446388a705b2230c48e8902918f334410a822b0452231c44c92f324b2031c48ec1d108d205b248cc3e107c607449a64917804e035416c8219105e086c008804726622fbc322491185324332170c2e11221245601381ad05b2497c44d49139f763a9c0aa91a48ac30f5c2b0892e922326a41d089b485c30bd41708ac907422b52143c287022d243e44c928105112436866829923b5238e471890d05c22bac1d58a42921b260c1d589d892173acc14c8e709213431414c91b8920f0e4c3728116920b3acc1588e1e9207013492148ad934a0d744d847c98f9222b2480ca5d07560e7c5aa8b1d11ff1b7445648fd814611ec14448fb913623e616c88c303b20b540ea880706222fea44dc62b113523de73882971c3d1b5e1c6845588aa0bdc60e4515a7425042285c027000216c40d688cd258a226c92c81d50bda187436b855b113a06d438f886f064a04d447588e90e72231c4e2866b27261454259850b055a3a6c8bc917709d210948b9450b9e9a38747a484e9084a3d120d6c02703b2074445881ac83ab16c462140eb83aa03ac7ab42a78a160a9c44c48c191820bd41708ad5075628fa477c0010cb609bc14a82ad118223bc70c80eb1e3d23be114822b0c92196c16688c70a164382463c8ef1131230646388c091e70f5c46082f9120923c644e860e91c3238414a82ad1e2d23be5cf82a782ea0a9a475c8eb05ee4e8a476c15902a63f822dec5bd02a638e2475c96f05f2286a474c1bb05f225b2473d19b2326107c75348e592da0dac1b282e11581238e17c82e312f60eac4ce48e19e820a5c85b48df8d46053c284883491bb06ec17b856088ab115417188dc88ab115452e48dd95920e7c51f456186de0b8c2b048bb843a00140f487db097122b634288a58ec61c72422c2190665210e76b81531fad20c632482d703760bdc171923315a615861b28ac088ab0eac1cf8b5525962c72199c14d282620ba173c36513b60e7c4fd42a7850a045e013821705cd001e11e88b90fb607a2000c2a7000222b44218007272e045c65688a524bd088e00d88be822f00040039397108622b408b80d505b252fc41881170666001c00080d505b208644fe862b054e158405191891086088c6e493970e861154a5f88ad055e22ec82e847920bd001e1998001054e22b408b8007055e4104214841d1089001e83c8429083a414c003905c915b0ccc08b903b055e41a2422d035000e40da421c333022e210c15788452081210e7309069086e41e2199c2a700020ccc45388ad054e119c08b884e836307640e881b086670a9c00088430666019c4ba92d701f215a2199c84300ce0a9c0008897066625d246bc7410e6e1b0a199ccd100ce4bcc3a38333282d213e8b8884f1ca610dc828484f885210ac72f4843854e119c0008461091614e6a6e8c7c88ab17d422a88430a72213a410c82105de0bc4460484f8bea4b1c42194410721158608b884f0ac1231646283a7074a29aa46ac1d102d9231e1d38984914f035445348c5968e0eac52c48c192fa0eac4da4897804e08640a685e7112d15a63118cd1008622fc1e987470ad205d408d8391117b1cdc32648bb95560bbc2c98b3c91371d2439d8219029a179ca3688890d85210e05185f5258e1e5422a482b849e0fd2153c2a70002035407f81171b0220ac44d8f030852107477f8f0100d2210c587489b822e20ac156903b054e000406a80ff1b0210a481a84590916107481b884b80d2537458748219b1e0e941d38a3c8bb70f4c2ed467d808a0cf2153c117054e0ab47848f030852107421b8eff1e021f9470b45db8b5a231430e860e854f045c820903b10422112111c743004e010c07c8087111622a41c8411785560a9c08b80010582476c12d859f0cfa4e5c84a85bf1136035416c814d0d4e088c3da884b1b7e176a111c2230b86)) (q (ReplayFast.packedGroup 6 0x5044d887df0f324eba27bc80705a911562f68594885f1e24656879a87af0354160834507a6183446687330a41060e07c8747093a060c19c4379a00a0a5c784436397e23c1414b9002861b267c17c8b0085c341342149070855f0b041a283d30bda0b3c47842ad80020e5c17a82f706f10a567c182a920d50a1e160834507a60a3c3e5828681570e140558b9e850f0e140f441ad8a0a165207dc1d903be174c8cf9296805b15ec621802588da0ed4963401f8e0e1c3c1bf4001803e00b4000802514be03ec023821b0af24f94146836281f7007c0168001004a297c0d682e101f622da0d6c01f005a00040128a5f050e0f5c07dc4e30af24a3200fc027000200940d6829501f600b452f88b7004e000401281ad052a4e5c07d8a5f251a15dc10c82d900da007a0d6c001004a1ea407d8001004a297c40240fb8002009401380fb035a0a56023821b0432230c16c801b25dd06b607d9397055e00b4000802514be0f5c18b928d0aee086403682d881f7000401287a9055e00b4000802514be0f5c18b928d06c6492c9b98579274a315a016c001004a52ec008924125ce297c01693bf085e0a54156830c805b03ec3119339000200949208a5f100a03ec31183d30002009492092e714be009c15691ab035a245416a8917100e17b441086b9005a21b20d6c0fb00020094305882901f6188c00080252976014492092e714be20840d681b508ba240a07dc001004a52ec008924125ce297c22a93bf13322a146ff8bef03f64a8c1e680fb18e64f1c036801f052a0b1a22ac001004a16c4013889b0a6e51fc43f43d7855e0ab4453436387ae24341b1890887af0a5415790f121b20d8e2148d68850f0a541578be6848b0d9450c42058c4e20bc69b828e83cb0184a36411580e213da072c1d303ca040a012c025022a0394000943d246a234c23741c783ae222c2a44025822a00941028001287a071a058c7ad108e02c20e3c1c7048a15b421482972191081608a8295004a0ab479180011e3e10a4a1e8f1a804b0a1c07293bf24ea0f5c143800101ca4efc05585ed0516045c2dd826f0c8a00644698115042e090401384550c621dcc30f813b01521ce439b85cf09060e442058325287a00920bfc2df13e22b1c1ae89f8804b1384430817f236e472c8ee8fc5084e49cc8ea87ff09d2206c01291d082ff0d8c0bf91b1237610cc357859b236a08142748655236505fe214817f0b3a473c27486af238a1954102456d916a3d7222ac00111a650d40ea8061287a11b429e85c90abd0f5e00080e5277e02ac2f6828b022e085c08a828704de0ff422a861f014e234c3b986b90c8a0064013813b020202a40fb860b0e721cdc2e784830722102c192856d08c61f341eb8b4f163e0eac52d47cd855a3bac7a58f5103161bc452282df14c115b627082ad0ada3e4c7b58f7f1de6109c9398f890ffe13a440d80251f0915b6156850b07ae15b42148f6f0d5e2d3a2b6c91d0ac60eac5ab450b9e8e10a47a144558bda0a2c00088d3286a075403086dd05ae0ab40008027287a11b4386855f0ad62ecc45988db28010a1e0728455050e220c0728115050e1154000850b287a22da143c11501ca15b43e693bf01560a1a3e6c00111ee071c218943d04890a1e00080e5277e17b414582870ada221c2e682768adb04540728295055a1f349df80ab0ad91f3670c8f23086e3c7a2b6c45501ca142c5d28001042a085c46993bf0bda029c145864524a2085c01387fb120609da22ac11501fd10be47b81c708620912186ce191e3610c479142459ea60a5c86241c79eba0a5c866411581ca000410a8115048a071c44185b90f99091608a824501ca00040e388431ad22434214943d12110b86485890924fe10c448841c7848a03940008887061a09da08ac245022a0b84233842f0a7905fe2168429238d045623382450002085410b802705c203e407b853d02fe280c326873f0176118417387ad0ee607a408a811f1b520cdc2c181c685cf02ec230877305cd05fe12284670a7a0b8407b80f9010e000413783fd01ca085410b802708c21b5c2b68455029a075c0ed813f1116028403d817f0d1e044c090885b1b52304c27e83371d824f1a22ac14d08ce14f407b80f90d1e304c54880bb08a914f629e92612396105c8de4455804e053434784191642348417381e88833237416b42e188ce2014122c24501ca142c5d28649048a0a540728001042e009c23393c10a162e9422a813b07ae053432687370eca23045b482e0848b0914157829501ca000420c884321e235a4214943d21b1210e04380270146138c14485f31116243a173c7cb1979091607293c108ce0ff414a8001042a085c01382450276053432687390e6e1d94493845507ae158405d80c311020b9a2b0c02711160e4a173ca57163e0b9c1d58a48848b0a5423380e52782000420c845507ae0ff416b8087048a085c01380bb08c21eb424285610dae47e42c690dd21cd1b5e2b683f5278e51b43478da888ab42e486084292179106613b824581ca1064122850b1105091620c864904890c5e7f78df51d7e105c765424580020ff420c826f01ca20b418680bb048a0c5c1168455064a23f436b445585ae0abc473884310620f5c48043178002085418b889908aa0c4436b430d842e50bc9b994dd00e649f4351889f0c4a35ec18688988833) (ReplayFast.packedGroup 6 0x49416a821d25e60f4c00082ad078211c41fa889d14121b6428294db28a217da255d329072a1b942ca4177800205dc1dc84aa8a874b1c23945338d8e13cc51688ed1c8a055c77044f3a44221d2255c4ab287a0092255c025000205dc1d692c70b26085404a828f08dd12767f38fcf086239120d6c533192905de01282c1068a000410b8215066605dc1da81ad04de1e749c4808c835b06b424e44718ec60ab21c2c1ab145a0e141588912870b4ae470e41aba35a0e1415881aa870b3d243568f4c835b05dc012821705820d14000827704561b640ff832d06660f4c0d6871106fe50f41c2850517661b1ca5186a509e63aea1c2c025042e0b041a2800104ee0ccc114831f065603fc6688899105a12aa0d6c177004a00041da92c7051e50f42354177804a0b041a28217066608540bb826f11861e7400d807c82ef000401282c1068a085c1998277045608a416681ad02ee165c0ff832d06560a3ca1e89c5043a0ab447586c7070a38e42a1807f02a622b42fe8fcf08623f9a0bbc217063e0cac160834502ee2fbc6ff8d8507820a14141859511320494257855c82ef085c668817711310abe9638470835b0004012832d05820d140ff81ad04ee087415686c711d650f4157838588fa31f2157c001065a0cac1cb943d055e27120d6c001004a09dc166822904560cb41608345042e0ccc18f832b07a606b45f78dff1b0a0f0414282830b2a226409284ad0a0a146c58141ad804a09dc114822b05820d1410b8333042a0a3c6688899070a06b2255cd0102490e160008385065a1b1c18f832b287a12ac28d42af8b7a0aba255c2c1068a1f2c09284e9095611ac9e68c94870b0e1436f41ad80020c7c195876f03591b7e0cd83c08c6325e423745978b2e0bd417b89d8835748848d241778db60b041a281ab08be15741e081770c610abe15786df09b613748c546dfa30a137c8d442af9f623ecc26c8fb8835b0b041a283d3018620b468083c1024a0a140d6428f804a0b041a2828f055e1b7c3c4889b04ee4964a6e81d101b20f9c9428739042a50cc392c5231da51b7e90881d48d673d0c14b90b88d43430414b8f4c8d3b42fc14b8f488c3f15ac20642af804a0a3c2d882c1068a085419988f9055e1e24a6e925118f90abe1608345004a08542d8833311f208ac10e81ff055e0ab4012828f000207542ddc3b50a171d1c07f428f85820d14023826f11f501de350869d0b290096160834507a600040128077051e09cc13c822b04521d144ba8d5522ea1d7c18e85bb0ed649d404693ad008a0dfc127850b0e4916ee9fd808d008a1d2c291923b0d66055c5164541a5120be44e48970863b32b47c0407b8dbe01ec2a0428f80ee009413c861f0eae35548ba82730456089c114875f051e48ec363842d283e16ea147c3d3000249d404693ad002601141fb850f06720a3c2c4831c8eaf09e403b89928e8b03841668cad21351b2e3fe83d912e9187e03b80250c3e09cc9fd822711d1187e13c814d19a2010c45f801b00ee02322cbc9b505f22d5224ed33313a101de2c98077004a09cc1138d551f024fec31d8ba080ef01dc13c808701120354160834507a603e42cb849d01461eb430f933d067118c6142859480ef164c01280770b7635542148f808c3f1e143a245bb8eae356203bc0770b2f0b041a2884525e501de13c80770e5a021c1e980d501f2127400082730456143c1e087630d0a1b1c29bd4db0a35143e160834507060a140b083388a1717d496381611b9501de012814d0f3a089c03b8d5527f606ec31d8f8080ef053413c8089004a1e74113852300ee117c24594dd16420d7c3254077829a4bcc000846b0bea01dc0dd853689431e24a6e8a50885f47dc155831687af15e462b41558d5a0554516407785ee2142012c2c1068a09e401283d704e6226c03b43c9879215b203bc229045600042dc807710e210ba1ebc593004b09e41398229004a33040128273045208ac1608345113609e400080770f1253744ba82958e360a5414982a91e4610a478d429589420de203bc2c1068a17b416685db24ea02345cf80451b9500961608345113601dc139822b07a600944a8860d11e101de01282c1068a226c139822b01aa25442ed86c707a623c42d78597000209e4353850f01aa00041e98273045608a4979818301120904160834505060e0c5d9851b067213843e580f50a02537437c850b052a01dc1548f7907ae131c5dc4077a0ca4124812807720c115b67a382a92059142e28582a907ae2ee42148f8f09b23e4a1ebcf3f1ed23d941eb8f6e8a17142c214907520f6409c836807789b2195c03b450ba0aa413c811904b07af195c261807687930f24154850b1e990f268158429206100961398227043a0094156c86f11d623a4156402584e608ac160834511360f4c00080d512a200942d784670792183c22c87070e1e122c1eb873329ba141c1a5cced05523e247b8841d1ef50096139822b04f208a4012834a8a6f4bcc06a80f919a22c841438b10804b0b041a2889b00020f4c38c92f301aa25442ed818300490d2e160834511364bcc62185230695143e39683c08393500415481c8869700041e9827905820d1444d8273045603544a885db04524bcc0c1822729461b2c0dd850f05523e247b384291ef50c363c494dd23ee0a4c16342ad8a2e0ab4186888d0696))) (q (q (ReplayFast.packedGroup 6 0xa5c1bc8025084a392a04dc007044605ec0db82d5013605320dbc0070f12006ca6e81b682f7006c11180070f1205ec40e93c70462496420681d107ce03ac3924223800e006c43f92f3156a207444781b78942297c14c417ba78e2074333409b85820d141f381d105a649642e386270c0d022e00c8222800f006c23880070b26024a003c4710116000404d8565029a05ec2388007036e006c6b682f31fb1026e2388007036e022c00d8001013608cc52f823d062e0b361878edd086251f211ed24b075a4e241f381d1161d08ce23881b70036022c3b58777082a492c9cb831c813705340bd89910136297c6ec8d6d05e20bcc989409b9aaa193c2ec85d5047a01fc4c7400788e2000436d83af0946006c26d808b029a05ec0518bb107ae001c9cb8261047a143c24e4007875e11c400086db09460534118808b02f6028c26d8bb100360f5c160834507a60b341198cdb047a14cc02780950136001a299c00108e2128c0a6808b02f61274217939526e60e0c93e44a38ed60f9c41984a2875f11c400084db075e143e02783b901290ebe00d84db075e00041eb826108e2022c28782d102f608f40518bb1272e1276045884f055612746568ed902a621ea287c3af000211c41d69188875f0004238808b00360f4c166924b09b60f5c1d7804f085d0ebe04a809b075d136e2c98470875f0ebc0cd8c5703d2160495644159aaa10543274471852a022c32443d7a92a4a341d983d6882b0c5c21291e705563c021e4c69907e90c5e15482b1062e297c6aa8d950c9d0cce315847085df058436142958036382417782f3169908f64b482f913d5060e1ae8a9481d7140c865408b8116000400d94bb00222e7c1da81d50c4620a41d6924114be0c7c32687390ed203ac9cb835310da3a7c24982ef135d03ae0458001003652ec0088b9f076a0754311924114be060a045c00101d60eec1d68b9f01b2207c167801900224b1c2c9801b2672310c2d7808b120503ae2f6801b05820d141e9800101d60ed4387860b0e0e18345cf887f03ca0064403837f079601dc11e40eb81d6207c06a82950036024a075c01b052a024c19982cf052a019c166801b01d6000498583c107064fa4520864d0ed21ce400d835501ce0f22199c29500ce0b3c166801b01d617b4160834500024f1c43f85db020207dc1e08383259e0ce2187cf611ed61094710429599b603ac00085ed003603fc43f86230c9a1da414a845909160c3c40f94d703be0e0c1a8886d092615b2187c29508b2122c00d80eb01fe21fc311864d0ed21cdc66d83d31cf2537424f8ed2852b006c07580ff10fe188c32687690bda000414a881f29ae077c1c1835110da0f2214ac01b10fe188c0c1c2cd18fa240c9259373274a4b1a075c01b0146060c31180eb0446505a075c1830c4619343b4873908ce118424580eb00021d1c1c1801b0672336c63e829513fa0d4c43684931d3d0a56925809d23d9060e23380eb00021d1c1c18c430b5a0ce2075c0010e8e0ecc1c180a30156006c160834507a64df406a881f059e03ac326873903061ff4089843c830734041aa924b18f903ae05180010e8e0ecc9be80d5103e0cbc9e380eb059e035405183d30446060a075c0d5103e0b3c153406b93ee3ff2012cf01052e3ffa00dc0250c92009400d922701d614cc961806b25ae1e2404694dd12ea012414a42f5a41a0a4c1bc92191c2d03ae00080250036489c11582790b62085419680eb00361e24012922729ba4b0c06c862305820d14363864d0e7250cc76940eb85820d14075852285cf0e5419c85ad02ed0ab6188839482ef17a43708594803700943988177004a188c00d817b055a2e7c9f09274855b006c1d680008447003c111428f8e661a7c2ca401b82ee0a3c137802505820d1431180471186006c4fe808c851f0a3c32480248393072417382a905ea3d842108f6a851f0a3c0bb80250c460f4c0009275173e4eb4156876906fe09cc34a82292752143a17ac42d0aad0b9e173904708424142173c42d082a416a156c00102ee0a3c93a8b9f07664c94012862310e24eb405585ed07a6182424f81fd29460ffc1ec81c9011a011413994dd0b4a0f2422e896d05ea26ac4e682a91f0e3d9c26d8b40851f0004012811d02ed052629b8522823b035418789fd04560224043862305820d14985898b1fd219241e080ab119a0e0c14188bf0c46193439b873901aa4c2c1e0864913160b041a283d324a2127ca51828f1fda2904173811d08d211843ca92930c960524662841d19950a3e1978a72848b2c7c5ab4177804a2ebc0bb414592fe26b44e389a1138226dc4df81ef02ca05120bbc0250c92000413c817705820d142d88277059a08ac4668229065a0c7c01286230c9a1ce439b866b048a4b1ca1e8902848b0f4c1d9828303fa048444c417785820d1413c85b104ee009429c80fe82ab2bfc1228b4e81f712b428e4025804a05dc2998155051e0b041a2800106560c7c10b82150b720ccc19681ff25e60b5492c821d04560ab436380fb24a20a661638299062d14ce160834504de211416a447185820d140a68627070b22249d0415582ee0a3c01282c1068a0004195831f042e0854199832d03fe4bcc16a92590456074406c85d3018e11c41f38523070a14cc15882991e423b9c7938e1902aa3c8a238c2c1068a49640ec84ab03be) (ReplayFast.packedGroup 6 0xbd4012841d0e3501ee03c8c05000e027c043876900f609cc04d813f8d0e04ea03dc07900020824196851517261a4c4064079846201ec03c40bf82f20f02058c13f035d026e8f786c30d3208fa03dd3f1039101e6118809f00f202c4000807b079a07ec1d68523013609bc196831f017e071c5158b8902f606aa04dc09b0a0e48ea0e3d4a3207d05ee1b28b128137001c8ba82732846053c2a4407b800201ec196800705ae01e40588523013637449ad81ab09e60ac40bd407b800e0b5c03c80b100024fec6aa841900f6374428b86af24761cd404e851e836f17cc187407b85ee17541b7407980f601e400083bb0391026e003926880f7027c021800700022e9475e927512ea0f343fe83d880f3027c0db81c918621cdc39c83cd01360004196826f041203dc07c808701620534003831f042e0cac05f81c7052a01ec22f868f0bee304c2e785950cd604840a8807880f7148428380bf18621cdc39c83cd01ee03e40a6807b0016116c09083f115b62de45858a2306ca0b0a03dc0f701f2010c34785f71826173c2ca807b0a5219aa14ac09f010e06dc10481c9079a30c439c80f701f2010c2918295055613f214ac121017622620e3c00705c648cc7eb81c70a4640fa0e3c15713e9026e04f81b7041203dc07c8043000e000436d9437038e138c05181e90b02162414487db0f961a941d6809a836f027c07c80b1000e301413981b7052a08f425f809f008630c439c8523047a02ec6ab42ab81761f2a14ac0b1000e027c6028273036e0aac10e800501f2021c021883111be08f20dbc21d000a03dc07c8043038e138c05181b68447222c3e581e88393001c16340b1800e0a5404f808916b2001c00080b10e1e30c43838223013e021c6c88a41039209bc18f8523076a0d4499f8419070d07260a6837f013e001c13983cb047e0d3c93e8a47039102c604f82e70b620ffc17385b1016230c439c81d50c1e17ac9e3822306f10ec61d883b9082e3e4c14b90f28773436c14b8f6e87633ddc14b90e2875f1acc35084171e8a0a5c85d4379980a027c044814d08261a3c068806d0a4650cca008bd9052e4352058c00105ce027c04380890b62075491f81790c1e17ac195826f278e30141118007078204fc0fb9311035e02c46d48463090a106459042e7800e4f1c04f808704e608fc602822301120b9c6188739106a034420942e7813e021c139822301122d6400393c7047e000417383c1274a4dcc0e4c52103910096012829305523c72173c09f262236a429181c8858f49a46044223813e022404380f901ee119c16383cd180a30c43b380bb0056044c0908aed000e148c11142c78002027c00393c1180a0b1c387870708ce021c0a684610d1e0b9c139831f06f21064451835086f32c8430f8d291a6610a420342e780021c1c387800708ce053410e94dd000a2c841bf823908310b1e07b80f90112021c9e380c301760f0401583cf1116044c18884ab0b620b9a155c2ab21860a4c81942ab85563ada156c96b11ca266a0bcc31f072a05e40ba8898847318343028076846702ec061802b078205d4156409f813e192400083af065a08cc1638007075e16b41bc809f130e1db400a80a90c9a160c3318621165e08e413083b108ce49440088493277e1c6a1d8c09f000e0b1c11989870eda19343108c7d109e10341498019277e249a1d7c007058e08cc4c38379013e1db400a86090c06231a1c3d4a30d390de6119814d013e001c1639339130d0cce2b5840f0d36180218ed42f062f49f49b9406b80d60a4c1548f1a861f0e1c145430d8a0a4b4217ac37905260aa47914233800e0b1c13c85b1002a027c09d814d0c9a1ce410a800104ee523c119821d000a01cc2e6942f106a4adc93e81df23da0bc6226884c85bf2d4416f8ae6858f03fc061809f058e07ec16ac3e7029a4ce2163c2c7059b001c55242c78002001c04f82998c9203fc41693c10c1608dc3e7948f072908de39b86fe82f73e243578f8c813f001c14a809f01fd034e1328ab705c6373a052c0a51b7a3e42052c297056243c204fc17b00020ee40038237133209e45da809f014a00040bd80d3000e08dc4cc8279065a523c1d8927d029a1e842a0884d0a4232b4a06423781a605ec618873928ce07ec05d80c1265620d2069c0d30463001c14a40d381a650f40bd827900020eb4069846703f60f3400380bb051220b4118823704c22ada118c7211b9218e431d829321e1034e0bd80010776001c0698999000208c4026817b077202545da8277003250bc11f93c705310a569d58df884470fc414a40d382f6000411880bb000e0eb414481fb079a3404416810318e6034c111827725ce51fc2bb840d05310a565b982e315b108c6003823104f2266211bc06f046d08c60bd81fb079a08c4003884f21a60a4c2c084e3124d08f6290873c8463001c8fb842f05264f04163417b800e2a14000817b291e09dc118927d26e608cea1e8c7c8463001c542817b04ee50f4111c007285e31f20dbc581117505ee00382791509026e0a6876f06fd006e1e584b8800f006c003809b02f64b5c049417b8036026c003829527b2024a095c59f0255026e04d8001077605ec04d8007003621fc19992f28137026c0bdc0070f12489ca6e801b036e05ec52f92e7058e0a5c166417b800e489c0db878929ba0c3423382f50552)) (q (ReplayFast.packedGroup 6 0xae488041798dd6000491292c082770004a55406b829e1a8c52a4017802e082409d81790c92119c035809b80024fba035c17900d64d8400b809b04de192411b89fd2782158406190e082f301ac9b0809b002e000407f8d091b2209bc324823713fa086c0bc8a030c060a6c2b0839109064c54192930b035e118c17f8a75074e296a0d7c237000206bc462429b802e03fc32485b107fe026c0359361002e03fc324821b055a09bc4fe933f05362904407936500020aec98882b108523cbc15090a28577026c0359361002e03fc0bc8a41101e02246c88d090412304c8708db103ee148c27d42b18ac64422156c3a51dc505e6520880f000205e2153c28b051216044d1429b80023ce415090ae852b000479c82b922c9026e0358001002e50f414a401784f201ac013809b002e48f43a882370ed203e497b80f7010e09cc24c84a90e9d0a6620e9116802f01ac09f809b010e009c139923d1fd229049d08933094e16b433180168137026c3248467000209cc230877329ba488a14bc56910c50a5688c8293a24210a488a4287800232ac14d8c54834b000480a829b214d026e035813f0462026c5208027034a09cc113822f267e0c640be423380021e2a118c001046208cc15982a11fed08ce000864082f710a407e901c813708dc0358d09004e026c4fe86230456193439c817b0ee64e54500839106221eb20bdca41000236a40bc409b8136290404388d30ee605ec139423180024f2209fc0010b82403c79682b7224504ee32485b1027501ae035923d180a047609f93a080d701ac08e92d70462030c14c423180d6047411b86490112021c60293e10c1608ca111c001137901ae07f806b063e0cb41958001287a528c291910b1f4e44b48ae90fb1f5e091a10dc76500c2193204dd4a30a460862035c273023a4b5c324821b046e301403594dd1482021c29182190a0e03aca6c823e80d702240438d190c42035c9b9942f0136153c035421b800232ac9e58be0843300042f741f1a1463cbc15291328393000492b41c7800211120dbc001213e4fb4888411d823a19249e089fd036e188c15341b7a78208ac06a80a30bda000404480f908ce0a1c6529222835f127c7d74025804a44aa0d5c4332261047607f93e1035627f41378731023906ae04393e10c9250d42fc827b072e000499f81b711a61dcc0d5827304220cb415d83b30f8a1fdc52081af0c9a187c3a48178835f277c3aa83dd2946148ca428b4e835717b44698773132a29040d2817b82f608fa0d2c80f06a905eea6e80010b9605e6291914e829b402c80b8025204104f680a8bb92251027e07c809e82670ed45cf40d383e22602016c719287a00b2067c07706a902c631e83c0814b2ec40d2844e813f03dc08987ac812f054c099407b86160f0203cc6a3110101ae9d287ce804b2f244119426800f1b841ca4001813e01ac049806b000e0004324807b14510006035809f2482000423380072782038c50b802521d601e40a6858f00f70bcc16e8ae280f3027c000806b01f2001c01283e715090096000809f01f20b5403582cc8003027c0358093004a01ac04f800700024f9403c9175051201ec1d68a8480f700943244079813e01ac9f28025142e001c2e2804714be086c2bc8219051a029403c8a8527e2034c1d74079804a029404f806b142e001c9f086470ed2025c543402580d6027c9208a17000e4f949df802480d701ec04f806b000201e4058814d0c9a1cfc0218ebd24ea1b2a058c0150ed21dfa04dc0690eca0ccc1bf406b80f201ac3244097875e1abc1d8406b80f6027c00380970fda027c38d82f5004a10a40348cc100d5025e04f85b107fe01ec03c809f0b62005409d814d2672000418f826f013e001c93a807d277e019403483af06a20ab203dc079013e001c000807b029a025c32484670c9a4ce439f8765027a02c4075809b164102c6000809f00f205ec04b864900f60534326873f0eca04f40588467000e4f04067413d81ee03e40448461018602ec3b987cf1826512411140cf99da2f6414990d4816301e403d814d013e025c3268765267208dc3248007278202240438001041208ca04bc07900f6053440880790c9201eca51809702f606ac39c80791482071c27f800706c6234c3b981ae812f01eca5181ab0e721cdc03c800101621f3c520817b013e001c043876d02f2234c3b993bf012e4d9418f832b065a09bc3aa807b00ea0e5c34681c9260e026c8ca91a11e92469c7db916b07da033c62e80370cae04f494541c982f601ec23181c90462468c21491828463001c04d41c9a2da483c5139197212e484c1bd8fd2838f01e40bd807b013e001c28381c706c6234c3b98c130695071e03d809f00f205ec2838001016206ac3b687370f9e1ce45208087000e4d940bc88d30ee6304c04d817fa32e03468d1841d231d02c603c817b00f6027c0448087000e07dc97f81ab0e721db4520810101a24efc0e384ff09fa5124a6e8da901ea211c2c180b111225154a518ac50d3a05fc5a782450cde2d020e3c007000207dc08080d1277e4bfc0bd807b013e141c609836304120cb419593650d3a2b14058817f08c650045a78bd9052e1abc86b41afa9ba09ca0d5c07900f6197a0bdc07b0a45033e4ef8007159e28645a782df15fe2cec52d8b4b0c36033c0b286d10b55026e0bf8154804b) (q (ReplayFast.packedGroup 6 0x68e2c4851481c70ac416e82b917d902b68ff82b2803b068c52f8001003a024c27f81a3282e01a42338065002e038c0218c2327e202b4121941f2742235c2c7910908ca452c8a694a7228e1bb404844ff8a460074a0b800100d2010c61181a314be13fc89f41a3803a505c034819b8002488a08fc1a3033607a208dc11b023d14c63a6873f0d8513ee2d685670e02183a27ccfa109823e9226dc7630d8511be3a4873b05c506ae0d594a8884f4ef451543f390ae205a12bc26504ae419a1b4cc13194a18a434741ab86d206ac8944369884e0d6e216914884b7096c81642df8ec6231a123c7630e3d08ee8e48f7d030e3f520c1c36706b6282a09ec0610abd02460c18360803b00040488a5f01220124611801d2982507c9d08093027a136c12180e30b1e1e92075c4df048d024611d813d08dd023e34c8418803b148c0008091003a2a0c1ff401d811e00740488093079a0ff42c981fb14820eb42a48a5f0bdd0076048804929824fa400e809314620b7a047c13d09b6023c885915922b603ac319914481d736bc1b484f8811f0fcc10480910092530426d80eb05be21b43a49109011e507c2878b6487e70244a60913f0122012461184fe812313ec09e83f3008e024403482c680f70cf403d83388a531a1439144cd9f4613748a644b1883a44f2237c7a51aaa10a420943f38f4a48ec2138412878f1d0439b86c086df447415c8f34835b11bc0d6847485eb0e746cb838c8477011c0488069244505fe35f8a7082f713340bd912d09b2455a0bdc4d3099e44ba09ec00127ca530c049817f04761a141e4876307ea235c34a83c702f604f42d78605118d08ee049817f148236449f294c309b64f1c11d817b29a604f20bdc5ed277e05849d0879c827b024c520817f29864f946c8823b2482090c26d82f5244601a40488045027a05ec2d6867f09621b5a0bdc6c71952284209ec3f302f604f211dc06725be08ec1b78ab10e762e7c97945158af6183a0bfc4db02fe024c9ee83fd2482164c9e3932104860eb499f8c310e7607ec07183cd1a122904639871b1b52163a010c02114ee176451c450fa98e521488786ad22251416258846c89fb215c24644bd905e0b620bfc52302fd0e8e0f581290a9a0e8a0bfc4fd0a0a21b452f94c1097a090c73c817e8a0b13f452f84fd012603ac52085af09b612f41a88357041e01dc2f689d70bdd13fe1218e7889fb528c76f84fb942e0b1a075d4c101d513ce11c84e380c2007a26dc017012512fe39a87c2897300043ba43eb80021de20f3c60d03cd01761f5805c8957121446644a380024dc20f2c01703c900e601b803885d3000417444a1a82a230a20dc7610835127e351889e893b00048584499890a1f821cec6e1073905f624c817c88ff125423f4499802e0052242d3f90029027610e809c87e30fc4a1942f985f24e42238c4cb0de9111600c853088031d84200442f874a2ff220dc5d70c851066a338834882b3e5c7cd829d1dd10c6e18d83908827404489982b71e5d10360008534855b0ab420640cf819e082c1a8440f955e2a7c1b589e6855b0ab41b3836d169d10365508ab906d627a212dc25b23310fc64af851711950556525815487bb140ca4f43d7945e0d7458b43cb86ba2c2208fc11f03d109560138846849b093412a43b987960ee21b0c361143d060e0c189ee87972a5c1d4839b15350ee651e8a3314690ec64168392875f0c441c6439d86260e3a1cacb7716520e745a0428f851e0dfa19dc66106750a6609a813700550a5e22f85f6813b00141e54017802e20a4324860b072a1924233809b072a02749b080270c9200040218237052e119c14c80c30176293c911839300d2199214bc39501f2027432493c1052e27f21cac0ff29020a64324809d046217b49b080170002342411b8395149e0e4476489fd18460c2c024924b24450a6604e80012232448414c8001013a448488c80170852530488a43958e5a4c549854387884a3962164c4c505910de62d6868a86b30f443ed802b03d2047c1ac436f8d32159c177409d86f2005c04e820b04c223d204ec649013a180c3b4860906dd0d86553836116090de604e87690c921824301801729860dbe463867f10190d8e21c8e88869f27a4550835d151d0d2e089813886670df43f5430f8d46053ca3390830b29027604e8001199a4fba163c64b058e2f648f1841d23e10b1ea5e841b1821039e2139278813b027432484670086203c00b80012986505c163806901ce092204ec09d009229044078649002e4f94a6294c31846211c4fe8413277e0c3a04eca41101e005c1a5809d0c4614fa04ec34b002e530c40782c7008a005c520880f06ae08dc32486031316000491185cd10fa4dcca6e859525ae1be49ca8383013a19ac199847d294652a21a5c01701ce0004a6643339e6644a48a68fa321f220f48a3430f86ae1c9a17bc00105eb3cbc808829d21450bce01388890e390b9e74f82e7086e10ac8c342e79d3a10a475242e3a83e1b0a159cfcd0a760a84159900685bf4f94a1942dd9e0a1adc7ad42c798460b1a16bc5770b061a2a16ac4371ca90b3620e841f1cbd0b1e9f288ae8587405488c82b522950a8e16182b905463c7a161cf57054a432215dc5f306fd0ac68eb869120e50ab6a3a8a188537440480682b52221086e84f9111054644020d7cf2b2222) (ReplayFast.packedGroup 6 0x1542d884850bce14fc9d0827710d901568868f9d1e56440c87a883d222500b63a487430d020c7c33585b10bce14fc38c83bf07760cac1cb80010bf2490444c8385095e12b41ff8fa90b4a051405a8570804316c4242800709ee20bc2de862301f600b2003c5b102da011c02a8021063e0ed408e81d5000d00860b6805500a2011c2d88485023a00841c6833718861a04417823a804305b410a8055008e047448c887f01f601442d8851303ae0bfc0da86b9064e0c4c24c8c430712091c4368021221d075e24283d303ae0c4c41784990bda310c2af81690a8e14720ebc38d066e1c4c621416d8b6212141e985d302da1cec3a1882f0b7a0b443408313076a1c7c5fd82b103ae172c19b416d894252ec2f4827681f716c424292e7009a03ec0b687470bda028c36e83b50c2a1df45da8469040a19ca30ac229045618542ca40fb809a4b9c2d884850b7a3344337801708ce2ed42348fe90ce609bc114822b117200ac0be8135062a34dc3a3925903be049407d854c8ce713dc25082d907662352337c5b125ce068c6218467093209bc04d45bd8c4651b20b6cba908ce11a497385b1090a05b4000882f0d0206841df8bb51c0a09bc9f7416d809a334492c85bd176a07441df816c8ccf0bf41b383de8c73007428945ff828614347de45df803a03fa2e8c3cd07a221b22bacbff1a6114ae00b8ba0896f000488444a5802e163400b842706ba18e4a4344478d2e1e42144c5a10fa61f5408288550aea21942ff85d10ce507662f1852b094a495422341b38bbe12da038c4f100e1036e0ec80da833344d474c843122cd053614682890be6279209bc1f7036604d409b8198804b053407e90f7004a44d21e3c027186e0f1c0b488a482ef028c9b64151a78e310c0bb407180e20542211ce8d0843109489b4363884610841b142558de21bcc8b44225a2c21bbc8b141a98b7e08920ccc1a904aa0662332c73b0e861c7231ac6350fd1197e2bb928c8c9f50f419c464d896a0ce2183c30724f91906342860d0c81192e23094911099191e10580730055190ea098de310ad05de01381768c83009c36c8246801732941b48587001518f63008c4289f71d0439b84fa88473a54211913a8c772c4c31cc491160d036e0ef812501b507b60f581ec85470a8c701425ba252096c8a2461ba31a4072143c28719c5031e00a802b0c36031a260c0011421097e26c84c122a9096e26a8fa284af097c12b825a84bf452480a825f221118be60c822f288118a68a884c722c5189e5028ff48c3722e4092441580021052209c00108250bbe27a82ee840b083410240cd8eb2033225ec485097907fe24281fe8c2f02f498745158eb61452168c5f105a11156106845481cb0394317454f87a2153a177c69905dd08161028a7c892b082c45d40cd892a033215fc001057d0bce3b182f28a6b14d4533461586260ac2309c6130c2a210202bc05713850f8e42c8532848b09142b142a180020a8488c43e187c60f8439d940a85433ccc15090a68c0f0684a36423b85b213dc0ec92d2846b08d48a1418d831a08ea300c5ed28ba4cfa0d2c1a522310b4616893148bef089c5484347868e44622c7c7390b1d0e4e953853282ef05dc1c945ef80ee22822d5c5ab24b11336266914681bf122c43e80de84cf036c42b884c831b063413345c7a9ba122c2e3419fa29a451c2619142800f126416981d9000d065e0cf819707b117a6009920486b7036c24642f18056036c17841ab835645141ad912887430e8479745c1a85e1e242e040dda1260374070840a8ba7126499485d28b831704a6e8577131106360c5818d1ddd174e2e982d28bb744ac89a84c3225d176698084c527a9173e106822b059e22722e5c19902cd171e9b9926f285d037e244848701be3ae22e2c4e9096917063c494dd093250641694565843a001212cc2590ac916f62e9925885db25c451084951455036e06d88ce83431cec17640ed8e7203b20ccc1a1033207a22d5cdd5105d16965348a5912fe162c53145478e72169217acc0f19020bd229aca750a8e29ba1c6c027073a0e3441785348b4b1d043a4828e8b2f29c44c0849514c9163e3a087490e9a0a3a25bc61718310cee640833b096d15be53380b5138515b613b92e68a830cc419587228807100c65a8594881f004c42e427d95be09f45954375961a0d745a2411d86ea005c00a811d24790f5e202851a87570f5c5a843a5a24a448c376911e86db00041b643a19e7210c470d4375800251ea1b6cfad1f360a9477442bba86e0aec62b424587560e941224361946e0eac55d41ed83da25c21a4c541143e0e845064183881e532c511836d168905661ba8349042502461b08183012100a695981590051155ea6e8556835f00040d74569a6e61ae2014d10b00523e9a2b2d0151d1a09748844561a56a516488445579522102465e85c906ad0b6e31682da8a27144c000949885b7038416d454d80023a1a2a0c3a70732284a289c0010a26297c743453f80ee0d4a29dc3ad0b2650aa29cc0012266445415c8f2e82b305640ab8e368a6f3a5c72682b71c3514d60ec82da8a270ccc289411382265132299c67b0ade19d228ac0012991144e4f48513155913fe0f994a0873700048a243918002442a16ec0d526290a6e000829a8567215c24342b1871e0e4414186648487299c5a0839b1651))))) (q (q (q (ReplayFast.packedGroup 6 0x814520820d0bda0274012817318860224043860701da075403d85ef1a120b7498592a30d8e4b4c1198325031a12da11ec6dd011217b410686150f3907562f682dd041a192c34782f11a12234c0ea92c6840b00940d6c5af02b505ce0b981ad0bda009428982dd020607341028c430efa08ac22a86450a1508160b985bb188505ce01285af0a99057e1b5842682b700040d5402580020092091c4ef01b90096012860d02be0094091846708d21184245815b0c7e1e720adc20d0bda05cc3a386dd02be0f4c04e82cf003e091c291412382be00941e9815b25f603fc0918283272a01ec87091190e0e1c3c3978bb306fd048e0af80250c1a177c10680ff0f5a2e7c68480d507a617b40b981d50a46173c0918cb10a35075636e83d30c5a0d4c00f831b095500960af8c430b5e009406a81d508d2117407f848b1096488a0ead14722be10a48974025988616bc2a280250e8e52ba012cc430b5e4f1c0ea815f013a083414183770a8a4fbc911801d0f5a0374654824109c20c4401241e381fa44a20afc15f278203fc2f68a41051a006499f93c703aa05b411f8ab10a45057e291933f02be027436e83b5048d06b69e080fe831b12940c6856282e7163c459852082bf146ca1a813d0e1a17b410687490d3e03420adc72d278207dc2f69315020102762d68c430b5a17b4106809d0d02165204ec5ad0b061c24380809d0246056c0f1863d064e05b20adc5ad18861a140f287090e0250d42d685ed041a187414781e70a42053e13b85128247035425e40d990ae1a3a068c60d0db20a3a03dc07b02b603449f8815e81a30074068855702b6053c1838a9100ce036434b835502461bf403d80891bde1eb442380bb08a206b49d2933e82b703440ad85572691056e03d815b02bf1294000909882b730c43aa801716ca01ec21380750a2e18ec1b281410b7205fc0f5815f0f3221e435d842904a901ee06883ff0aee36a411e807b0a4650e41028cd30e7205ca03dc23d07fe15dc6d4857f283e50f402480d10d2e0b8c26d85010ed6056c1aa8a910246019c61188470f5a153c227807a82b7034434b941f047a0ffc2bb8da90a024e84a1e8049003a05b4043823f0e5a056c979423d87fe15fc02480d1055629020b9cc310949056e641828681a303440b984a5002e109c2c6836b16ca1a6427a83c902b605fc609801d0112220405d8a4115620f0411e86c5075214f211ec51b150649420b9c0d11826005c1fe93f116ca14840b9832d0002531a0b9c01727e21484163842707fa30a42868ced02e614ec233823c82e70ff41d6859303f60f34520854917e1056e00b84270b7216340f980171852109c28680c303ee03440a1807507aa0d9c1b584a516ca13d41e486c50a2a1fd43f887f30f2e1f9c433815b024e4f4c00b8173074e1d6c1758b3117061cb47ee42eb82e6030c0fb84910bfa2aa459186fb010e02242a288d881a301d400b8427185203442c683c7074a07cc28693190f2e1fd41ef849109fe0bac3968ad687bf01d400b8427185203442c681f30a1a4c643cb87f50f26209c0a18b631c021ca400083de878f07cc28693190f2e1fd43c9882702864a2c9b487291c022d8a1d2c01701a216346148075084e07cc28693190f2e1fd40bf8f130d8a0e945b283970d0a146c1e340d183f6304c1f385210a0e03421d2d1df09ce107444943998b9a05b21adc07d04ed0d4e9cb85cd27990a1e19c8a79183109f6120801c84ab00048814225a25203f480a417ba74a4dcc1a94145a3da0d4a006c00d00df113c9be400d832a0c94195845308f623f400681a7066201bca6f943d258a09540bd822516562d1c1cc814484ab4b14441406f80964b9c09a819d032a005401d843d04ee01bc2504225874a09541124145a1424454892911f09b209f2006c03b032a06740258015026a02f4015806f087a15b401d8195033a012c00a8135017a00ac037843d034e051422d800c828b0514235414b82960d42006c03b032a06740258015026a02f4015806f087a0474229833106560c940d3847b0b7209dc97394df174a003447e828727420d6c65691fc850f1474548886d050d10f60ca8135033a005401d80bd0879114e00a819d0076065409a83250656012c22984a1817a00aa229c06f2712114c2504287a202444c88886e30dde2cd201dc2870a620a1c39f8149294600ea143c331286e0cbc00082868227012c09c81130bd100960eb8024893300043d18f37056e4582089c0f901ee044c2b2816c8913122406181f707fe15fc0228135108e0402244c045011a019ca1e816c87c725d41c6c06702d90b4624382d109110e2632a888484d7020c0f987610bae09ac3334011802251e21c2c5b30f4d097693983e31005025e12e8096831713440c5812c85a716a4019825d04250ac6523835284bf030c2ef423b8cfa023211ac73917810816a5192ea83af176c12f862882db09cc00e40d98aae1f42064c5a9189a084a02aca79173d00b613c8512804300fc2d38b5c800f001c27b86230b6216f4242882f0d021d0c39d80210e3e156c23180010e924e5c07d802d00a20c94539402d8dd21a0419b86690982015c894914d046a3cca010c5b1000e13dc2de8485105e188c315800127124e5c07d802105a6032406c802d00aa051613b8a5e80ab0cac2d88485063e1c641dd882f0d02) (ReplayFast.packedGroup 6 0x6ca07dc057044a119c38d405b8eca314c62740118ab60efca6f81a100b603ec91881b524b20c94a27801080b7041c2ad83bf03420b6c00a833d11620b64114805b05310bce0cb93a8820f007428982db002a1644083852285b7030c16d42e38bb213e498042db877e1af216bc473258e487a137ca111f5e13b4259410181fe040406b807a800f001c920426d84de405208fc11f078109ae18b85c084a3060409641f38b5a1c2430282ab0b29060e389828d06f1000e0008002820f05a41fa40d58d5e4d3c5e7406b85fa09aa014c02900d62ab2041c06d020501ae00b8b730306020c03583671445020e0f98a2280d7288c0c18029000252843fb885f0fea21cc3de87970106175c135841b0bfe09b410e8ad916b62dac10882db01aa00940358b77003a041a035c2db10a6122c96385f500d61b741da82e305e62dd2083c5fd1cd500a60c1834515b2041c000802883ff17cc146402983fe00a413c943d1fe507fe014941f299900a6183802905ae4242014c1ff07aa039433f86870d0a00a4128430785ae4a9418382ea85af5094175410795b2060c083800105ae07fc17542d781fe0b5c9cb807b22110b5e07f826f221201ec3c48227804a3fc2083c18315b2041c0008277044e0b5ca6e82eb22123a0c20f910485af0bac245845b1fe5041e1a28ad901aa0904043808901f20b5c9cb879d00022c3c8c48e0500f622a41bb87ad210a453487c9137020e204c3db85c285af03e406a872d01120b5c13780bb061a1eb2183c0d5044e1e747028749060d0c3608d8338860f021c044835885d70f2c51142e3944610045844183830610d417141838306164c56c41838d4e288c00b8acd16861d742ea8517030607fc57d86bb111a21dc10e885f272e1e7459c86110922000458a41838306526a171cb450b262b7216ec4670461094e115825281a328241fa4005800a034216bc0050695065e0028196826f001409b42d5800a13ca168c0050b950b3e002830c8237001408d42cd800a13ea08fc005023d04f6002813c803f001400f42cb800a138a147c005051d006e002801a858f001444e42ab800a15aa146c00507ed0a2e0028566850b00142844283800a1392132c0051ee90486002812083d300141ec414d800a0f1208bc00506fd013600281e8805309e400283270146045c198832d04ee19c4a4b820d0be60fdc026814d050a1534232800100520d2409d911f223a1344511404d81460cb4193804d012a0994416883684cb001408b80a304ee525c10685f307ee0cb43388285149e50f4757420d841a0a341158160822f028c10682d715ee315c1468279042e085419681170716185413b42638a6a29341ed8b6e84ab263424b8ab684a7535425e41e7800a079a003c26f000d094641792f2849b000480e82b522c9092e01d801c848f1a043448594847f4ba41a988d2847b090400e823f047a091c734824b0499091e11e8265049908fe11e8263049908f611e824d04d20944844423d9cc63a54129824c840b4f3446982d0827700047cf409381264fba036c0d700da537409d40e581ca36ac51140e586ea2892036c0e501ee035c09d806d04ee197a09dc0e5027616dc3d3413b800203dc7e540e582760b742bc8581000203dc0e887a701c904ee07b8721027610dc25141db8dee1ebc42c86af09ba1bb429941d38f5e21641c441bda84215ec96a4005800233846818205000a08741e781d303b60f34129823f19be08f40de8327064609cc6718c9307721a142e841bd847e337c11e8c1f192233e400285bf040a342c2cd86af0712132c434886b0f1e1ecc37b8c55063e338c5ef8be108ca116c23381bc847b001410e8325065209cc11e423f840a08fca1680050682094c102821d07a2342c29886af152650f4139423f800a0d041818205047e091c327423f983e0014129823e848f507c102423f843a0f4413b89e3174d08160008407040a10a467a4139808a04e211ec5310ba108160008d0283ab137c1bd41398bd204e20e2c4e928d5070623381b48323000474c415d80023a120a1c5a10cf24bb468d4141941e294c0ea800102ba2f5c58d814115e20d7488041418002283c00b8b3117ae2c6c62c87f10f8e08140a081910fe6219c34c8bd3166a17f43638b290cda12ea0a0c1c50282050c5788b2d152217dc10e8acb0c320b2a0c8cbd71636081400b8b31141e146c2818c590fe21f1c3fc879f0fea1e5c0f58001165204a4464835d15e22a442fb821d045e2b2c30c82cb038206442978545166a1904294420597ae2c6c5078a9906ce005c59885d722f105769f88a0f14a607ac00b8b3116360f0462c86850ec61fd43cb83c915e205041ae820502ba04a459442058a0614344688b2c83ab0e5c5eb90e081bf037c656409f8caa2f4201dc03b013d063601d844482eb05d41d74025802e00920b9c4850b5504ce1b19138813b1cac04e82cd05a902761c3905680231d1c9638011173d00960b9820518860634012809d0d8e50d42f6820d0266141c2c784e2826704cc03080af0d1e01ec1cd418d82e600741028c43004a05cc043818d0e0a1c3423181d500c21be20ead4350c3e0b1a0c6c205188602743038173031a4f0411e8746831b05cc04e820518860224043860701da075403d85ed05ba4c2c95180250d8e29040c6828b21c2212c1ee91c6831b)) (q (ReplayFast.packedGroup 6 0x9644f34029a87a01c40144031a28600c404b8033210a45248a690150caa01c4746910900ca09e416991290f5e21645e88425033e44dc22b8824806701c412c9149229a40542d48e8d0066080432a83ef19e616fc02c910905a61abc06a87ab0192184c3ac87b5108206a436785fb068603ca04bc031229a01c4a1e91432252131c014c029229100c68a18031012e0cc40f98fa2812f025c7d18065285a44a204bc0711d1a405412c91090062450c093810f02a6131404b914708ca452413c8f330dee04ac3d58187020a44642128323226e43e4088845706822094842403180623e8ca16807c8063450c08780711d1a00c48848153025e1e343d7914908621664894943d202901f68fe807180fa507c8a6809f202a01c47d1910922920ffc2d7914b03b6451c072c4650f49027ea1e807da21201c47d1912900ca452403e90f9013e45340ea80b9939e421204fc0711f4644a40329149003a44a401f82410292002a03ed12900ca01f4193914c80fb44a40388fa3229200fc26f827d001501c6038806522522f6c24481130f4901c60228071229a45244e7943d210a442489492230d5e0c9487c83410fb22e6c8a14071a67a44a41988065a02a0fe40328071003a05b4602806724464ea42e6907d00fa3ccc14e90a7004a1e9203ec18d007501c61fc93ee80cb095c0f18fa2805344a4746803522120194005d12900523e8c9f78431244601c48a6910903c608241088047003a09b4842800b026207e488c8069003a01f41fe809f01ca20ac462409f917207dc6d880b9023501c60148fa327de44240f18211064e00741368131210900a69f781ab24462e3c038914d06520cc4014816d05820c749114071803a021c0229129221230143579223013e4054136832b064a421487c82b106821f648a1811901ea320c038818d02de04da04fd10904221dec0b687af08fa216404f914280173a348948417226e01a4548801d14da0d6c0a3800b148107e689481d5063e43e20f9c4c9287a44a20f1d1fd03e640548949149085a45140f184c9228632a491141f38732488a0f4c27903af50f49f74131843a09dc10e827321f2011c8a4813103ae0cb48a641d783aa50ec8944131824e0cdc10e827704e6052488c85bf21f20d040868241283e44a42ce803f082e44dc09882210582075c3eb830506ee0d1c0f082a683af00fc64c4131821a1eec3dc878f0faa04c41cf8304829316d40a4941f225213248a194a52445052609383ff04b504f63068015279a04f45d2868105661164911413d8e2a1c2400a83e503a2008424640e78506079a06fc23d01be096203bc70d0e26052438986c70c0a183407387192546009c09e807702a9039e0eb8463072245fc0738433230d075e2918719004e1c4c0b484da82371eb407b811a839f011c40c41cb896a2a4460c418b89ae062c3788392838700047ce41c1876a23fa0dac241023a297c1304145a4fa10442e481448367147c283911c8363189c1a741a58e061c2c08b414b845a052a032d14904d23a32031c06300ca0b4204bd1091d1a3e8c894809722850686031848e810b005c042835a833b00048b4829f216503f607e841281d3389476680e91d1505ce01e8172832b000474741738ea61ec43c787ab103607e40e1854b24e104ee0fe804c826b200468d4107800214da015c015008649d475e87fd03d21e1c01540c781464eca062c6830a45012e1608345105d006e9ca81e080233e5c7d682b502750036008801d001a3b042894011801a0b6c1de80110e261c5400d8331036a073c34086850002012c3808467002a07cc0aa8248809716b4083401b801a004438a8713003606d41188329002200342d687150e021c2416d8015289e180402581170d0220ba025c5ed0b5a1d2432e825308a9006e00680110e021c2406280c7033a0654025801b04e5012e063801105b6012c00a8239017a2202083c0150c0a08e445040c7818e003400887150e2606c4083800105b611840d28271002a008465640c78c160042062c10726b2003400887150e260b6c0628107026a0042062c5ad002a073c0d89259231220bc11480bd018a198433180c6826b11842ac800d0b5a0b6c00a8329283622c40b94107801a00442d693c10e8e513c3318455045609ca001c003252103ce00180f281f7000c0e5405180062122008c0fb00a2156c1df9357001a1a1400883bd020e0c9c24e829b02aa4ddc492942a820f156c9ab8011001a0ef4a27810702aa4ddc1aa942b039e0cc424e410780024d9c10d40fb80a2003434487a680b700049b140518ab60efc0068bc7027d0086340868910ad00461df93b8801b156c0068011077e0cf2008d4df001a00441df81c080230efc006805101f63ea4008805b05b61ba40c081b503620cdc60c860b0c96015c7d1914d225200848a140fb80220b6c1de860b1749016e9ac83b7278206d2028d4df0b62003408383bf01da073c30288a0801b537c1df81a10022016c99f800d020e0b6c07d861700a103ee246848708c248c2028c01500a209cc13c80732751014602881350532191c042c06904ed016e008810705b6513c9ac83250109003616d801100b60034a279359076e0c949e08cad0465003616d8011077a016c5d28107267e181430683bf195a03ec00682a081f7090419a80fb03660b740eb41b38c5e) (ReplayFast.packedGroup 6 0x390c7208e3f1c76149c096400381320fb42d482130f621e3c3d58809040200e405b8ea3178a3b1c76a8edb08f2043c9388029008a110c3b8805d030a1aa435585e100be000a05bc2c9032902767688e3d01ea3b3a028c46717b600bc00985a904261ec43c0878f00fe118c22c80511da238f407480b680a301441548e8880a3026424d802f0b52084c3d788590f621e3c3d58809013a3a8c5e28e431daa00e423c8443088215cc2f085e30a5a19dc3f786a90d56014204ec09d01970aa471b409d805e16a410987b11076062419c8c810a4a1542009cbdb00fe118c22c8e571c6639741648e5b013a2d642748013023102061548e9880ff16bca108b5908ce38c470b8e1d005e118c71580e51c2a137471380131c5a16a410987af10b22f4432892d1083a13a4711407d91560532035c0db09f900f601e800d00fd00f603f806b16522dcc01e8b41138601f45bb83950da616143fc87f3102a219c040816b16de032c46b92671a3e10ec23f8b5a810301ac5948b77007a0e543698b41138601f42c287f10fce0e0413d8b7301da17f456c858b0f122d6a03fc03d16822dcc0358b29138601f4533827f0fe6219c3f887e70ff21e7c0b1824303ea01fc5bb86d31a720c0c040856f031e049c19b80cb8cda1442040c03d00d60f0403fc03d16822dcc0358b29138601f4533816304861d8400a86850ade10bc078854516b601fca5385f900e21f043168ad880ff2dcc36681b90d6a4e7456c406b80d62dcc4e18497007a2d043b0807d144601fc1488a6702e20ecc085800d16120bac5bb8ce70bfa0e9c281917b15060542035cb73007a2d043b089c303ea2ab417d808115b22d6c9cb821d00d6288a01ec03d16520eb4338403d9446270c0658ad900fe52d42b7800116e6125c07787830fce299c01e80cd24222dda066c0cd26824e745ad40cba96a299c4e18b7324222ddc0658619092e0be2076d3831385039670a8e291c6203d470b40d389d203b2054c0e50e3610a417b40418a3e141c769403f8b1a1b540bf403d83da034a005c639023600fc01e81ad28da183c2f5800b0d1e04bc4ba808d009211b201fc5870b0615dc9e3876d015100f631c811b008200040988467001200fc03d93bb0cb61db440792f70a1e49d401e93bf065a0862098c001023636a40df412f88c6056a020c0410b5a1b1a020c3e703a24fc400a876b023601042f585e70c060a2c127848f025d046e2a6846701fe1164098811b07c204ba08dc131023604da098c459026200049ef814f0012528c0e8880b29ba3b1209bc3711731046e23380ff2912180c2f6802d029e0c7c135811b025d04c61b8948927e20f9c02081d10bd6179c301884d025d01063b58040825f000404b412d88f21102095d43d033504a6a5c8e9480c7018c9d4411b8af216242f582b2823351ac326411791a629f400541138b6248fc05840ed8812102c2c194ea80ef03b403b823482232254659410b87661ae41859469045e48ac37282ee821314841c8404191661b2201ac03500823932082c19d204103ee0cb816681cf1c2407340f5898605ca035c36700d5014e029801c81e7082c30a40058c0a0012072c0010c350356185817a80cf137c12e40458cb20762003c00705e604e2003c045000e0352022c1392752019c022833102d9011600e806700d200640068015008a148c28d8bb3088e2e4c17a81cb066a085c9e381a308064b92003d275277e001ca4b816c81ab4ea493a808b277d03260d193c70a09020e04180fe8097012c75c40b981462b8204fc215008e144a04bccad001101f65b98301168101c63b18169022d01961c68cc080b7205c03d404d91161f2c0264053841e014a02cc001049a4482029c0f90176046a01fc07b195900f602487e524ea0fc201dc001224100de00080088067165c09482ec8053074c3a9400b80d20682004d149005245140058009229a507c01d400b88723a32004c00b04ae00cc7d1800b202a00f401491452212055c2d486b108e2450c33683390606135c679875302b250a43d587b10f5e002408581090f7e1e3c42c87e3025a14cc33b83730aea07bc69885730ca60cfc3fa87f9050e1f7407d90a7069a0b14140400b801600a40f48512801702e40198fa30052451488481570d62135c005803f006e44a4799914906f643e418f9119031611948a3400b843a08f4014914500663e8c88481570d62080c87c831f2232062c8a384d700a604b40c38f3308ca002c8a44053805245140198fa32212055c358818b228e135c3c788690a661bbc8a58463035500ee01481aa806700a40d5943d00a62f6c01990152292167c0149145229601648a686ad00ca43e4a0e886b0f660adc2cc8f331d1a0ba402d8721003a4464051803b17c9019619082c280b350b4029c257044a00ce01481ab005245140299147099e00ca029d01508c61194986914a806750b48a64031808220fa014c053005200c4038827508fa00ca014c02900b23e8c019805300ca453426684df2252118c072406580e200c40e28013267a47f202cd149006201c4746805300ca44a40de842080a701c40eb4033a29201c4211402980fa50f40148fa300fa014c8a49015221200cc99e914c8067167c01880711d1a0b4c35787af10b25074212803321f100a60388e8d0052054c88440338b8a44da014c0710052))) (q (q (ReplayFast.packedGroup 6 0x14c0288039072e4604951836080a3004c28d85128073014c02880d711ea005c55b825f146e07ac05980130a26214c01c8697155a016c02e8abb0eb20e8c10f814115661b9c2248ddb21dd016e26d80c500f900e60298017156e00e402d8001055a443a02dc05300a2035c009928280a70124029801300b6017c002837c80bf00ec134815c80b7014c1cb805b17ae06c400983c9149e3404558405b872e014c1fe82ac80a7004c199801314be0b9a028c037002e3ed2023c013008e0234034812a809b004c9d44041808a2ada00ec165164d002e05e81fd050900160098037000a000488784371d050016009800514be026a002c005003a004c07f832d00164f7403083b5006e082410b827700824e542524041806e005ca179423102e0d7c46b80d1052e0b7a00ec00b000a004c07f8d01065a0c7c03084a7233a49f41a88a0908be1a3c8f680408017004c07f8001000a002c00e806d0026340408f831f020620b401b8209009a085c0298051284a052c2f784a707d205dc0a285230265014e8b284371d2d01360098a5f27dd007600580050026009400e832d00da0004195831f03863404888911321ea443c08f8207021a195c1bb845b0612441c1f685dd08ca51cc144402580260b9a005c005002607ec04140058026001400580fe800b00dc00b85b1000a51b430785eb0d1e1b1402480250eb61632024c013279d00169ee85b1041201249ee870f0e0e16c4104831f03ca0b2c40b868f022a0aac2f582c7000a033c0aa805e80931c3c3838037002e18140f282d5051e01c41af805e8017004c0054025806e005c2d8946d0c1e17ac347842702fe07ac01285f900260e5c10881130b1a2fbc05982be80531a1403b84da803b03fc009c001001201ec00e8013180a190c03d80d7261600a45208d09003a301404380890026005c02d868f05e2112c024804d02da50f4198832701960cb409284750f9218c2026c68f0896004c00e8c050b9a0582024c07b0d1e004c02d824f01ae492498580290002235c26d804904c6157479b901b053a42b40128498809301ec226844b01ae4c2c0148d0900264fc400b80b701964db405881788053004c00e93f1010e022400080f901ee02ec0618009180a092c3d6807b09520484024824f00524db4a17816d287a190c924868f08c2117c171804d11ae136c46282630109013619687c9052605d452740498002002403d809d002500a606b9395009a0372009c0130002148c0d5401380a6004c014807b006d00a603f801c8027014c00e94d3006e037c014807b010e004c024943d01321d2420c8cd7243e03540f040538052055406f402983f6004c00081010011004e014801d180a50f40b6846701be012400b80a300a606ec2519325045e004a029c4670002459400e8c05001203dc07c849100a602ec232845b21fa092c3d6915f22823eac0909153098a0442051c029287a05b4000800901ee119c219841d014618cc89e80530176116ca6e82e504d500a60008009186200a403d40a3802e0074602943d02da03e423380df009206ec992822f08b6004c1f58bf306d253741328078802703dc07c801d0146004ca1540dfa87a000406f846701ee0024887816d083a088c88280a308b60b94a6e40dfa87a089c4aa40db886e00ea066c0030199034e00090ff1e520a9484e40bf800207c2055c32f081901d61cb8a4f12360912022c6490007000c03a8b7f08b2066a001c0ab0c120004001807503360ffc02240ab8c72000e03a819b006e01d422c8b7f0006005c055943d04f102ae52f83330925021605f911e800750f4001407580ea53740428017036a09dc00084930011021603a801d00d2005ca6e835a80eb188404280d3003a4ce406d85cd20fa4dcc4e7801700d24ea4304860302fa127ca1785c101c24e544d983b3015604ea001c01d048201d400140db81a6007400b806906b5034e06d827701b6037c2d8937300e617343108017002a039411b82150c0605f4178849f062a50bc069939481cb037c2d8808526e613bc23e85cd0c0605f411b830f285e170418f93950156120c33540df84f2036e310801701b621f408e823d08ce116491e880f2672202c0ef835702aa15844c640db810a048c06e939709e210149258355272a0c640be40858c72021406f80db0b8e11640ad40df84e6021606f85b1039e021206fc279287a153206dc0db00e6005c9d4827881b717343048603134e05f2069c0f31ae5033622c85af287a0ffc13c80df04a9032e10485b111660fd430740b781fe273c9cb807a813b205c237819a8007507c001409980b601ec0aa868f089a291c20c400b83f6040c9f893dd002e01b4291800a81031ce427582ce80ff18b44a9405f8a0e042202ec5fd1575014629585fd0755011613b94dd026500e62ea85d7157100be37681dc80531cec22d868e8027222c24a40038b5e0ffc231845908ce01fc5ed801300060644014802f053a39da017c02f0b52084c3d5880900720a7473e818909ba0b245b88e7b0b8a39ba01cce431c6a39942f284771376034c720402997b6004c03f80030322118c22c802901a602740008e931c6e0b24747402988b2122c53c81e08007004c03f808100262f6c03f84630006032c26e82a91d25000e2338bdb005e004c2d482130f56202403f846308b2014404e80990006) (ReplayFast.packedGroup 6 0xadc794400b8002016401a40098bfa0252002c00b287a002c00f800d00ba002c00f800d00020eec00886850d121a04002806108b60224027800900ea00f41114005876a001400f82af243d00460058001004d002e002801f0036002c008813e8017001400f8541003e001400d800b0a86007c9088005001a00041da86dd26ae070417f81af1236158a005c179065a0c7c005401b801a017c01f809a80230ed416b400b86da034c05f81b701d6071a002c04508ca003403780610166155400080090a8a007c03b800b00a6016c0509211210e00140148d7b004219941cb826f14ce02545a086370039002e0228465001a01bc03080010012007c03b800b00ae00cc7cb8011053e1c5c38883b51f3628447d7807b00a1002e02280b30aaa00040048545003e01dc006800b14ce025431b801b072e0eec1da8b41003b2af400e8c1a80370004006849d010a00d2005c04508ca003403780610aaa007c000801b0676002c508401b80ca000403b8717076a006c85284df0209019600080771f2e004414f83b500363e6a022c045003e05e40388001001248440d7815500ca00f601e807c80cb006c10293a50ad1011603f801f065601140008009076a01940db836d02a6011c0e440458002011203fc01f243e04fc0008009076a019600d802880bb1274044813e80b3011c0324037800200d600493ef013a00d4094943d00fd00d69f780370012027403b84371e7250f415b8034808b023c0044037870a009a005c685006e1464010800b090e13bc0d24037808a1c5c3898059086600da022c04508ca1c5c389803705c20174214803b056a486a02ed1b5056a47ca022c7170e261a14a5180e280171c0c38584570016112c022400b8e261c5c22f800b0aaa3254056400b88be155438b87130016325401482a280170cc419386810d121c0c385868508960084049805d0556514428c809f0015011604982ab033500f6022803c806701140194095808a2dca02bc04500ad00be0228dc0805301140144025808a0092013c027012a08440324027812a025c8878027002601da013d1671d2a0b4c3d8878f0bf20adc79c804f08ca457c14f802f215e3eac01384dd02a6094204bc045012a08441998279156e002404e863300ed0256a1e8009012a027403b863300ca01fa04ad43d2039023e0228098810701140474035a03a10dc72640318572386a017c077012e084415a863500fd008e011802f034e01ba017c077056e0e82011c211006a01dc2d0802300620fec2398803056e15f409f8859258e0e0c0174023804600c626c80951d25008e0228211006a01dc5b980a300460ad425c8083223d008e01880230dda200c328883925ca01bc29281810aa5028e108803500ee028c011829f0caa42a415a80832235028e03b91511d2617f415e910c812b10ac004407780ee3a5c8b28437001101de8b28009012a01dc2584095a2664594043c429001102060548001002501fe13c8333008101c634288d7274201c43e440198032045a03dc7490101000e001946c80f3000c0d1407380060b32035c00301290046000801080d3011c03c402f9e5200bc79b404983fe0122026c0fb009900f60af8b64803f000403580a500d20134052804700e6000c00f803d0b5a51b4166828d188601ec2348009043210544aa8157013101ee03580a500d2000c00f803d002600fc04a403d814a01cc363801f0026000c03593c7000e32a4508803c80e7148c036c001002606aa035c001001202740cd401f8002004c0cd86050c1a01fc035937300da021c001808f0146007c03980a5008e01ea052c009013a4fba051c06b00e64dcc24f80a2810f1834001871503ce039c3318001011e18b4043863d04d501fe0008009013a01fa051c62d126501ae139804704ed004e04e80088017004c0354005800a002a04ec0050199019600280648133001421f403d800a00f2019c0050065025e00280a480c70014031409580260322049c013048d001e0028006811f001404b4071802601c2046c0130c85022600280b8810f001409e4085800a031a037c00500dd020e0028be48057001401540218026008203fc005012501f600289ae80f7001411d4079800a0f8a03bc0050fc901d6009826680db004c2c74061800a103a02fc0051919015e002805680bb004c147405b800a2ed2029c005292901260098160807f00144ba4039800a49d2014c0051959009e0028094804b00144b94017800a023200ac00512ed004e00a8005802600e400b800504f1005e0248025002e0ff4009802703264382013c027004b005c1fe80250052055200bc013002e057406d8036804f00e400980ff004e1a6465080c1007d009e00980ff0072009c06080bb000201e40d9403f8176023a00bc3fd006e005c01f803907fa293c012805300b601d43a4868f048a01fc18588d3071d016e01c83fd004e004c3a0874301fe35ec06088810489014e012805307fa293c013805b0e821cdc37292b10d860f5c0b0405b8072004c96c83fd149e0174012805300b61a3c009823f0761017600985890c8a0c4c0e692871ae5016e0138743090218943168de31ae60c4c06c405387fa293c0138053102e08143a48743073a01d46f183f280a70ff401b8017007d0096012943d002609e401c405198ae17c415d4039802603fc02989e904be)) (q (ReplayFast.packedGroup 4 0x3fc409f8685065e1034007810706fa09e40a980410bfa27ba007c009000201dc9ff941f010e104a006c0470012000403b832d02f20c9c0d785b50d0a003452f83c3001e005411e8be9008217f404840158cfe0044000804b009217347e5400d802200240bc821504ee003405380af002a0234017401580124cf4481400da92e07fc1064009803612fc09f800d0642002c0008077081a1a9c20980210012019a006c4bf027e000403b800d0672195c00580230826007404a85fd0285004600a8010801b00040064015802a011c00f8001065a009c743401f8002009400f8076804700042fc800b1e5e0cbc1958f3d1df20134011402580020dba00ec5f9006200740128412803b00c400e85f909b200ec0198063020e0cac014403b8bf2000424c8f3706560ae488f4033806217e42188d55052a0cac01d40318bf2007400d802080530004018815c804b0cac29c4021881a137c209401d800217e425f80470331005600a801b808e00da00ac503002301b409f800b000201dc002841324763fc40088ef9003600742068157026a02d400a85fd0049007600080111df2002c20980772476006c68d880310b23fc42d1832f097e1ac4a0e83212015006e005801b0825004691d800b0826004400dc4d309aa02ac25f40118c72090407e400da016) (q (ReplayFast.packedGroup 2 0x6c01b8007007201540404001800a002403c8001002616b403980030016060c0358069006d002e00d801100d200b2004c0090036002c24e80370086000400b8083003218b4045400b800200d401580098012148c008400980120034338832d0016000403b93ff0826003c2188106801b000403b8009001a) (ReplayFast.packedGroup 0 0x6e01a4004800100da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31457 : (runProg 6 (evenMask 217) (s31457,get4 s31457 0) p31457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h48 h76 h86 h88 h90 h92 h100 h102 h104 h106 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7195 u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4984 u76 76) u106 106),(R Z7781 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1770 36),Z6083,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2781,Z6698,Z2781,Z2781⟩⟩,⟨⟨(R u36 Z160 36),Z3873,Z7296,(R u36 Z160 36)⟩,⟨Z1049,(R Z5215 u106 106),Z1049,Z1049⟩,⟨Z2015,Z6220,Z2015,Z2015⟩,⟨(R u90 Z2998 90),Z6791,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4348,(R (R Z7501 u88 88) u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨Z1202,Z5605,Z1202,Z1202⟩,⟨Z2241,(R Z6388 u88 88),Z2241,Z2241⟩,⟨Z3208,Z6908,Z3208,Z3208⟩⟩,⟨⟨Z671,(R (R Z4764 u48 48) u112 112),(R Z7646 u92 92),Z671⟩,⟨Z1471,(R (R Z5859 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z7020 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7214 u88 88),(R u65 Z28 65)⟩,⟨Z939,(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z7852 u116 116),Z939⟩,⟨(R u36 Z1826 36),Z6118,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2840 127),Z6721,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3992,(R Z7400 u88 88),(R u65 Z225 65)⟩,⟨(R u22 Z1084 22),(R (R Z5264 u48 48) u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2104,Z6276,Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z6824 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4502,(R (R Z7519 u88 88) u116 116),(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),Z5662,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6450 u92 92),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3227,Z6941,Z3227,Z3227⟩⟩,⟨⟨Z710,(R Z4831 u106 106),(R Z7678 u92 92),Z710⟩,⟨(R u22 Z1509 22),Z5963,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2546 49),Z6610,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z7085 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7245 u116 116),(R u1 Z45 1)⟩,⟨Z970,(R (R Z5098 u48 48) u112 112),Z970,Z970⟩,⟨(R Z1893 u38 38),Z6152,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2883,Z6742,Z2883,Z2883⟩⟩,⟨⟨(R u102 Z286 102),(R Z4074 u76 76),(R (R Z7431 u92 92) u116 116),(R u102 Z286 102)⟩,⟨Z1129,Z5432,Z1129,Z1129⟩,⟨Z2141,(R Z6322 u104 104),Z2141,Z2141⟩,⟨(R Z3118 u116 116),Z6847,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4648,(R (R Z7543 u88 88) u116 116),(R u15 Z518 15)⟩,⟨Z1343,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1343,Z1343⟩,⟨Z2345,Z6495,Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z6971 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4884 u106 106),Z7703,(R u15 Z732 15)⟩,⟨(R Z1550 u86 86),Z6011,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2607 49),(R Z6648 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3527,(R Z7121 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7272 u104 104),(R u1 Z104 1)⟩,⟨Z986,Z5147,Z986,Z986⟩,⟨(R u102 Z1960 102),Z6192,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),Z6762,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4178,Z7459,(R u79 Z346 79)⟩,⟨(R u22 Z1185 22),(R (R Z5495 u48 48) u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2189,(R (R Z6354 u88 88) u92 92),Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z6876,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R (R Z4716 u48 48) u112 112),(R Z7562 u88 88),Z618⟩,⟨Z1402,(R (R Z5828 u48 48) u112 112),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6544 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z6992,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4919 u76 76),(R Z7734 u104 104),(R u79 Z752 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6046 u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2712 49),Z6675,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3582,Z7165,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7201,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4989 u76 76),Z7790,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1812 u100 100),(R Z6090 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2791 102),(R Z6704 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z179,Z3879,(R (R Z7317 u88 88) u116 116),Z179⟩,⟨(R Z1070 u86 86),Z5221,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u104 104),Z6227,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3009 90),(R Z6797 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4360,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u1 Z408 1)⟩,⟨(R Z1260 u26 26),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2246,(R Z6396 u88 88),Z2246,Z2246⟩,⟨Z3214,(R Z6914 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z689,Z4771,(R Z7650 u92 92),Z689⟩,⟨Z1491,(R (R Z5869 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z7028 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7227 u92 92),(R u65 Z32 65)⟩,⟨Z949,(R (R (R Z5047 u48 48) u76 76) u112 112),Z949,Z949⟩,⟨(R u36 Z1830 36),Z6130,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2849 127),Z6725,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4020,(R Z7405 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1088 22),(R (R Z5288 u48 48) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2121,Z6290,Z2121,Z2121⟩,⟨Z3075,Z6829,Z3075,Z3075⟩⟩,⟨⟨Z472,(R (R Z4538 u48 48) u112 112),(R (R Z7524 u88 88) u104 104),Z472⟩,⟨(R u90 Z1324 90),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2303,(R (R Z6466 u92 92) u104 104),Z2303,Z2303⟩,⟨(R u63 Z3233 63),(R Z6946 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,Z4838,(R Z7684 u92 92),Z716⟩,⟨Z1516,Z5990,Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z6616,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R Z7091 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R Z7250 u104 104),(R u65 Z65 65)⟩,⟨Z974,Z5116,Z974,Z974⟩,⟨(R u102 Z1899 102),(R Z6160 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6748,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z300,(R Z4100 u76 76),(R Z7437 u104 104),Z300⟩,⟨Z1153,Z5443,Z1153,Z1153⟩,⟨Z2145,Z6331,Z2145,Z2145⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6853 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4664 u106 106),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u79 Z551 79)⟩,⟨Z1364,(R (R Z5739 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2355,Z6510,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R Z6977 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4890 u48 48) u112 112),(R Z7714 u104 104),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6016,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6656,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,Z7131,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R Z7276 u104 104),(R u65 Z118 65)⟩,⟨Z990,(R Z5175 u106 106),Z990,Z990⟩,⟨(R u102 Z1970 102),Z6198,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2958 113),(R Z6776 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z369,Z4206,(R Z7472 u104 104),Z369⟩,⟨Z1190,Z5506,Z1190,Z1190⟩,⟨Z2217,(R Z6362 u88 88),Z2217,Z2217⟩,⟨Z3177,(R Z6887 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),(R Z4734 u76 76),(R Z7566 u88 88),(R u15 Z632 15)⟩,⟨Z1412,Z5835,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6552,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),Z6997,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4933 u48 48) u76 76) u112 112),(R Z7749 u104 104),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6059,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6680 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,(R Z7174 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R Z7205 u88 88),(R u65 Z20 65)⟩,⟨Z864,(R Z5000 u76 76),(R Z7825 u104 104),Z864⟩,⟨Z1817,Z6095,Z1817,Z1817⟩,⟨Z2806,Z6711,Z2806,Z2806⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3883,(R Z7341 u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,Z5244,Z1075,Z1075⟩,⟨(R u36 Z2036 36),Z6234,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3037 63),(R Z6801 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4454 u48 48) u112 112),(R (R Z7510 u88 88) u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),(R (R Z5643 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2256 36),Z6410,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3219,Z6921,Z3219,Z3219⟩⟩,⟨⟨Z694,Z4782,(R (R Z7657 u92 92) u116 116),Z694⟩,⟨Z1496,Z5922,Z1496,Z1496⟩,⟨(R u113 Z2538 113),(R Z6590 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z7034 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R (R Z7235 u92 92) u116 116),(R u1 Z37 1)⟩,⟨Z960,(R Z5054 u76 76),Z960,Z960⟩,⟨(R u36 Z1834 36),Z6136,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2859,Z6730,Z2859,Z2859⟩⟩,⟨⟨Z244,(R (R Z4036 u48 48) u112 112),(R Z7409 u88 88),Z244⟩,⟨(R u22 Z1092 22),(R (R Z5299 u48 48) u112 112),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z2130 u106 106),(R Z6302 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3087,(R Z6836 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R Z484 u26 26),Z4550,(R (R Z7528 u88 88) u116 116),(R Z484 u26 26)⟩,⟨(R u90 Z1334 90),(R (R Z5702 u48 48) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2321,(R Z6478 u92 92),Z2321,Z2321⟩,⟨(R u63 Z3239 63),(R Z6950 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,Z4856,(R Z7690 u104 104),Z720⟩,⟨Z1530,Z5996,Z1530,Z1530⟩,⟨(R u113 Z2574 113),(R Z6630 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,(R Z7107 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R Z7254 u116 116),(R u65 Z69 65)⟩,⟨Z978,Z5127,Z978,Z978⟩,⟨(R u102 Z1906 102),Z6175,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2912,Z6753,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R Z4116 u76 76),Z7444,(R u79 Z328 79)⟩,⟨Z1171,Z5461,Z1171,Z1171⟩,⟨Z2149,Z6336,Z2149,Z2149⟩,⟨(R u63 Z3127 63),Z6859,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4678 u48 48) u112 112),(R Z7553 u88 88),(R Z562 u76 76)⟩,⟨(R Z1388 u92 92),(R (R Z5749 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6522 u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3261 127),(R Z6981 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4898 u48 48) u112 112),(R Z7720 u116 116),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6022,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,(R Z6662 u116 116),Z2652,Z2652⟩,⟨Z3555,Z7136,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R Z7284 u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5187 u48 48) u112 112),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6206 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2986,Z6782,Z2986,Z2986⟩⟩,⟨⟨Z377,Z4230,(R Z7486 u116 116),Z377⟩,⟨(R u22 Z1194 22),(R (R Z5594 u48 48) u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2224,(R Z6370 u88 88),Z2224,Z2224⟩,⟨Z3196,Z6896,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7633 u92 92),(R u79 Z647 79)⟩,⟨(R Z1416 u26 26),(R Z5845 u106 106),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2515 49),(R Z6559 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),(R Z4953 u76 76),(R Z7760 u116 116),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6067,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z6686,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,Z7183,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R Z7210 u88 88),(R u65 Z24 65)⟩,⟨(R u90 Z910 90),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z7843 u116 116),(R u90 Z910 90)⟩,⟨(R u36 Z1822 36),Z6106,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2815 63),Z6716,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3976 u76 76),(R Z7389 u116 116),(R u1 Z201 1)⟩,⟨(R u22 Z1080 22),(R (R Z5254 u48 48) u112 112),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6250,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u127 Z3051 127),(R Z6805 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4470,(R (R Z7515 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1274,Z5650,Z1274,Z1274⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6434,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3223,Z6935,Z3223,Z3223⟩⟩,⟨⟨Z704,Z4810,(R (R (R Z7670 u92 92) u104 104) u116 116),Z704⟩,⟨(R u22 Z1502 22),Z5954,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2542 49),Z6595,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,Z7051,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,Z7240,(R u1 Z41 1)⟩,⟨Z965,Z5070,Z965,Z965⟩,⟨(R u36 Z1838 36),Z6147,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2875,Z6738,Z2875,Z2875⟩⟩,⟨⟨Z275,(R Z4050 u76 76),(R Z7424 u92 92),Z275⟩,⟨(R u22 Z1096 22),(R (R Z5308 u48 48) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2137,Z6311,Z2137,Z2137⟩,⟨Z3094,Z6842,Z3094,Z3094⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4632,(R Z7534 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5725 u106 106),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2339,(R Z6486 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4879 u48 48) u112 112),Z7695,(R u15 Z726 15)⟩,⟨(R u90 Z1538 90),(R Z6002 u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2593 u116 116),(R Z6640 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3503,(R Z7114 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7260,(R u1 Z91 1)⟩,⟨Z982,(R Z5141 u106 106),Z982,Z982⟩,⟨(R u102 Z1956 102),Z6182,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2929 49),(R Z6757 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4146,Z7451,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,Z6344,Z2153,Z2153⟩,⟨(R u127 Z3152 127),(R Z6867 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,(R (R Z4696 u48 48) u112 112),(R (R Z7558 u88 88) u116 116),Z585⟩,⟨Z1393,(R Z5817 u106 106),Z1393,Z1393⟩,⟨Z2384,Z6534,Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z6986,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4902,Z7726,(R u79 Z748 79)⟩,⟨Z1627,Z6031,Z1627,Z1627⟩,⟨(R u36 Z2667 36),Z6668,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3561,(R Z7156 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z152,Z3863,(R Z7290 u116 116),Z152⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z5191,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z1978,Z6215,Z1978,Z1978⟩,⟨(R Z2990 u26 26),(R Z6786 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z390,Z4250,(R (R Z7494 u88 88) u104 104),Z390⟩,⟨(R u22 Z1198 22),Z5600,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2236,(R Z6378 u88 88),Z2236,Z2236⟩,⟨Z3200,(R Z6903 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4751,(R (R Z7640 u92 92) u116 116),(R u79 Z658 79)⟩,⟨Z1452,(R Z5850 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6566,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7016 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z787 79),(R Z4964 u76 76),Z7771,(R u79 Z787 79)⟩,⟨Z1712,(R Z6076 u104 104),Z1712,Z1712⟩,⟨Z2753,(R Z6692 u116 116),Z2753,Z2753⟩,⟨Z3618,(R Z7190 u92 92),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,Z7197,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4986 u76 76),Z7782,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,Z6084,Z1783,Z1783⟩,⟨(R u102 Z2782 102),Z6700,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u36 Z161 36),Z3874,(R (R Z7308 u88 88) u92 92),(R u36 Z161 36)⟩,⟨Z1063,(R (R Z5218 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2016,(R Z6222 u116 116),Z2016,Z2016⟩,⟨Z3002,(R (R Z6794 u88 88) u92 92),Z3002,Z3002⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4352,(R (R Z7502 u88 88) u92 92),(R (R Z404 u88 88) u104 104)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨Z2242,(R (R Z6390 u88 88) u116 116),Z2242,Z2242⟩,⟨Z3209,(R Z6910 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z676,Z4765,(R Z7647 u92 92),Z676⟩,⟨Z1478,(R (R Z5863 u48 48) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z6574 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7021 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,Z7217,(R u65 Z29 65)⟩,⟨Z940,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z940,Z940⟩,⟨(R u36 Z1827 36),(R Z6122 u92 92),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2841 127),Z6722,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4000,(R Z7401 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1085 22),Z5265,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2107,Z6280,Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R Z6825 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4510,(R Z7520 u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),Z5682,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z6451 u92 92),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3228,(R Z6943 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z711,(R (R Z4834 u48 48) u112 112),(R (R Z7679 u92 92) u116 116),Z711⟩,⟨Z1510,Z5968,Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6611,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R Z7088 u88 88) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,Z7246,(R u65 Z62 65)⟩,⟨Z971,Z5099,Z971,Z971⟩,⟨(R Z1894 u38 38),Z6156,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2884,Z6744,Z2884,Z2884⟩⟩,⟨⟨(R u102 Z288 102),(R Z4080 u76 76),(R Z7432 u92 92),(R u102 Z288 102)⟩,⟨Z1130,(R Z5436 u106 106),Z1130,Z1130⟩,⟨Z2142,Z6326,Z2142,Z2142⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6849 u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4652 u106 106),(R (R Z7546 u88 88) u104 104),(R u15 Z519 15)⟩,⟨Z1350,(R Z5735 u106 106),Z1350,Z1350⟩,⟨Z2347,Z6496,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z6972 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4885 u48 48) u106 106) u112 112),Z7710,(R u15 Z734 15)⟩,⟨Z1553,Z6012,Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z6652 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,Z7123,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R Z7273 u104 104),(R u65 Z115 65)⟩,⟨Z987,(R Z5165 u106 106),Z987,Z987⟩,⟨(R u102 Z1967 102),Z6194,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2947 113),(R Z6765 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4186,Z7460,Z353⟩,⟨(R u22 Z1186 22),(R (R Z5503 u48 48) u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2191,(R Z6358 u88 88),Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R Z6881 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4718 u48 48) u112 112),(R Z7563 u88 88),(R u15 Z621 15)⟩,⟨Z1403,(R (R Z5832 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6547,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6994 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4924 u76 76),Z7736,(R u79 Z753 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6050,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2717 49),Z6676,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3585,Z7166,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R Z7202 u88 88),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4990 u76 76),(R Z7794 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R Z6091 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2793 102),(R Z6707 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z188 u76 76),Z3880,(R (R Z7336 u92 92) u104 104),(R Z188 u76 76)⟩,⟨(R Z1071 u86 86),Z5236,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u104 104),Z6228,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3012 u106 106),(R Z6798 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4368,(R (R Z7507 u88 88) u92 92),(R u1 Z411 1)⟩,⟨(R u90 Z1262 90),(R Z5635 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2250 36),(R Z6398 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3215,Z6915,Z3215,Z3215⟩⟩,⟨⟨Z690,Z4773,(R Z7651 u92 92),Z690⟩,⟨Z1493,(R (R Z5870 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2535 113),Z6584,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7029,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7228 u92 92),(R u65 Z34 65)⟩,⟨Z950,(R (R (R Z5051 u48 48) u76 76) u112 112),Z950,Z950⟩,⟨(R u36 Z1831 36),Z6131,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2850 127),Z6727,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4024 u106 106),(R Z7406 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1089 22),Z5289,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2122,(R Z6294 u88 88),Z2122,Z2122⟩,⟨Z3084,Z6830,Z3084,Z3084⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4540 u48 48) u112 112),(R Z7525 u88 88),(R Z480 u26 26)⟩,⟨(R u90 Z1331 90),(R Z5692 u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2312,(R Z6470 u92 92),Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,(R (R Z4845 u48 48) u112 112),(R (R Z7685 u92 92) u116 116),Z717⟩,⟨(R u22 Z1520 22),Z5991,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2551 49),(R Z6618 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R (R Z7092 u88 88) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,Z7251,(R u65 Z66 65)⟩,⟨Z975,(R Z5120 u106 106),Z975,Z975⟩,⟨(R u102 Z1900 102),Z6168,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6749,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4106 u48 48) u76 76) u112 112),Z7439,(R u15 Z308 15)⟩,⟨Z1154,(R (R Z5450 u48 48) u112 112),Z1154,Z1154⟩,⟨Z2146,Z6332,Z2146,Z2146⟩,⟨(R (R Z3123 u92 92) u116 116),Z6854,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4665 u106 106),(R (R Z7550 u88 88) u104 104),(R u79 Z555 79)⟩,⟨Z1366,(R (R Z5743 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2358,Z6512,Z2358,Z2358⟩,⟨(R u127 Z3258 127),(R Z6978 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4891,(R (R Z7715 u104 104) u116 116),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6018 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6658,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,Z7132,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R Z7277 u104 104),(R u65 Z126 65)⟩,⟨Z995,(R Z5177 u106 106),Z995,Z995⟩,⟨(R (R u102 Z1971 102) u104 104),Z6199,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2961,Z6777,Z2961,Z2961⟩⟩,⟨⟨Z372,Z4210,(R Z7480 u116 116),Z372⟩,⟨Z1191,Z5507,Z1191,Z1191⟩,⟨Z2218,(R Z6363 u88 88),Z2218,Z2218⟩,⟨Z3188,(R Z6889 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R Z4736 u76 76),(R Z7573 u92 92),(R u15 Z634 15)⟩,⟨Z1413,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6555,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R Z6998 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4934 u76 76),(R (R Z7751 u104 104) u116 116),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),Z6682,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3593,(R Z7176 u92 92),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7206 u88 88),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R Z5001 u76 76),(R Z7826 u104 104),(R Z888 u26 26)⟩,⟨(R u36 Z1819 36),Z6098,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2808 63),Z6712,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3884,(R Z7350 u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),Z5245,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u36 Z2037 36),(R Z6238 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3045 127),(R Z6802 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4456 u48 48) u112 112),(R (R Z7511 u88 88) u92 92),(R u65 Z434 65)⟩,⟨(R u90 Z1268 90),(R (R Z5647 u48 48) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2257 36),Z6411,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3220,Z6930,Z3220,Z3220⟩⟩,⟨⟨Z695,Z4783,(R Z7658 u92 92),Z695⟩,⟨Z1497,Z5935,Z1497,Z1497⟩,⟨(R u113 Z2539 113),(R Z6591 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3432,(R Z7035 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R Z7236 u92 92),(R u1 Z38 1)⟩,⟨Z961,Z5061,Z961,Z961⟩,⟨(R u36 Z1835 36),Z6140,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2871,Z6731,Z2871,Z2871⟩⟩,⟨⟨Z247,Z4040,(R Z7410 u88 88),Z247⟩,⟨(R u22 Z1093 22),(R (R Z5303 u48 48) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2131 u106 106),Z6306,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,Z6837,Z3091,Z3091⟩⟩,⟨⟨(R Z485 u26 26),Z4552,(R Z7529 u88 88),(R Z485 u26 26)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5703 u48 48) u112 112),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2326,(R (R Z6482 u92 92) u116 116),Z2326,Z2326⟩,⟨(R u63 Z3242 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,Z4857,Z7691,Z721⟩,⟨(R u90 Z1532 90),Z5998,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2575 113),(R Z6632 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z7108 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,Z7255,(R u65 Z70 65)⟩,⟨Z979,(R (R Z5134 u48 48) u112 112),Z979,Z979⟩,⟨Z1911,Z6176,Z1911,Z1911⟩,⟨(R u49 Z2914 49),Z6754,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4118 u76 76),(R Z7446 u104 104),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5462,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2150,(R Z6338 u116 116),Z2150,Z2150⟩,⟨(R u63 Z3128 63),(R Z6864 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,(R (R Z4680 u48 48) u112 112),(R (R Z7554 u88 88) u116 116),Z579⟩,⟨(R Z1389 u92 92),Z5750,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2373 u38 38),(R Z6523 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3263 127),Z6982,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4899 u48 48) u112 112),Z7722,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6023,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2657 36),(R Z6663 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3557,(R Z7153 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,Z7285,(R u65 Z130 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z5188 u48 48) u112 112),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u102 Z1975 102),Z6210,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2987 u26 26),Z6783,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z378,Z4234,(R Z7487 u116 116),Z378⟩,⟨(R u22 Z1195 22),Z5595,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2229,(R (R Z6373 u88 88) u104 104),Z2229,Z2229⟩,⟨Z3197,(R Z6898 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R Z4748 u76 76),(R Z7634 u92 92),(R u79 Z648 79)⟩,⟨(R Z1418 u26 26),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2518 49),(R Z6560 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7006 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z764 15),(R Z4955 u76 76),Z7761,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6070,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z6688,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z7185 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7211 u88 88),(R u65 Z25 65)⟩,⟨(R Z913 u86 86),(R Z5009 u76 76),(R Z7846 u116 116),(R Z913 u86 86)⟩,⟨(R u36 Z1823 36),Z6110,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2826 63),(R Z6717 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3978,(R Z7395 u116 116),(R u1 Z207 1)⟩,⟨(R u22 Z1081 22),Z5257,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2083,Z6254,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z6818 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4472,(R Z7516 u88 88),(R u65 Z446 65)⟩,⟨Z1280,(R (R Z5659 u48 48) u112 112),Z1280,Z1280⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6436,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3224,Z6936,Z3224,Z3224⟩⟩,⟨⟨Z705,Z4811,(R (R Z7671 u92 92) u104 104),Z705⟩,⟨Z1503,Z5955,Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6596,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z7068 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R Z7241 u104 104),(R u1 Z42 1)⟩,⟨Z966,Z5071,Z966,Z966⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨Z2878,Z6739,Z2878,Z2878⟩⟩,⟨⟨(R u102 Z277 102),(R Z4054 u76 76),(R Z7425 u92 92),(R u102 Z277 102)⟩,⟨(R u22 Z1098 22),(R (R Z5309 u48 48) u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2138,Z6312,Z2138,Z2138⟩,⟨Z3096,Z6843,Z3096,Z3096⟩⟩,⟨⟨Z512,(R (R Z4634 u48 48) u112 112),(R (R Z7536 u88 88) u116 116),Z512⟩,⟨(R u90 Z1339 90),(R (R Z5728 u48 48) u112 112),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2342,(R Z6487 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z6957 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4880,Z7696,(R u15 Z728 15)⟩,⟨(R u90 Z1539 90),(R Z6004 u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2594,(R (R Z6642 u104 104) u116 116),Z2594,Z2594⟩,⟨Z3505,(R Z7116 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z7262 u116 116),(R u1 Z92 1)⟩,⟨Z983,(R (R Z5144 u48 48) u112 112),Z983,Z983⟩,⟨(R u102 Z1957 102),(R Z6186 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),Z6758,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4148,Z7452,(R u79 Z341 79)⟩,⟨Z1181,(R Z5491 u106 106),Z1181,Z1181⟩,⟨Z2154,Z6346,Z2154,Z2154⟩,⟨(R u127 Z3153 127),Z6870,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z587,(R (R Z4710 u48 48) u112 112),(R Z7559 u88 88),Z587⟩,⟨Z1399,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1399,Z1399⟩,⟨(R u102 Z2394 102),Z6535,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),Z6987,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4908 u76 76),(R Z7730 u116 116),(R u79 Z749 79)⟩,⟨Z1629,Z6034,Z1629,Z1629⟩,⟨Z2669,Z6670,Z2669,Z2669⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3864,(R Z7291 u116 116),(R u36 Z156 36)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨Z1980,Z6216,Z1980,Z1980⟩,⟨(R Z2991 u26 26),Z6787,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4320,(R Z7496 u88 88),(R Z400 u88 88)⟩,⟨Z1199,(R Z5601 u106 106),Z1199,Z1199⟩,⟨Z2237,(R Z6382 u88 88),Z2237,Z2237⟩,⟨Z3201,(R Z6905 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4753,(R Z7641 u92 92),(R u79 Z659 79)⟩,⟨Z1464,(R (R Z5853 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6567,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7017 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z792 79),(R Z4979 u76 76),(R Z7776 u104 104),(R u79 Z792 79)⟩,⟨(R Z1737 u38 38),Z6078,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,Z6694,Z2755,Z2755⟩,⟨Z3619,Z7191,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R Z7199 u116 116),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4987 u48 48) u76 76) u112 112),Z7787,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z6086,Z1808,Z1808⟩,⟨(R u102 Z2787 102),(R Z6702 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z162,Z3875,(R (R Z7313 u88 88) u104 104),Z162⟩,⟨Z1064,Z5219,Z1064,Z1064⟩,⟨Z2022,(R Z6223 u116 116),Z2022,Z2022⟩,⟨(R u90 Z3004 90),(R Z6795 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4354 u48 48) u112 112),(R (R Z7503 u88 88) u92 92),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),Z5607,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2244 36),(R Z6394 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3211,Z6912,Z3211,Z3211⟩⟩,⟨⟨Z682,Z4767,(R Z7648 u92 92),Z682⟩,⟨Z1481,(R (R Z5864 u48 48) u112 112),Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R Z6576 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z7024 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R Z7220 u104 104),(R u65 Z30 65)⟩,⟨Z941,(R (R Z5040 u76 76) u106 106),Z941,Z941⟩,⟨(R u36 Z1828 36),Z6126,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2846 127),Z6723,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R Z7402 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1086 22),Z5266,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2108,(R Z6282 u116 116),Z2108,Z2108⟩,⟨Z3068,(R (R Z6826 u92 92) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z455,Z4534,(R Z7521 u88 88),Z455⟩,⟨(R u90 Z1322 90),(R (R Z5683 u48 48) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,(R Z6454 u92 92),Z2295,Z2295⟩,⟨Z3229,Z6944,Z3229,Z3229⟩⟩,⟨⟨Z714,Z4835,(R Z7680 u92 92),Z714⟩,⟨(R u22 Z1514 22),Z5970,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2548 49),Z6612,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7089 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,Z7247,(R u65 Z63 65)⟩,⟨Z972,Z5101,Z972,Z972⟩,⟨(R Z1896 u38 38),(R Z6158 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6746,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4096 u76 76) u106 106),Z7434,(R u102 Z291 102)⟩,⟨Z1141,(R (R Z5439 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2143,Z6328,Z2143,Z2143⟩,⟨(R Z3120 u92 92),Z6851,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R (R Z7547 u88 88) u104 104),(R u15 Z531 15)⟩,⟨Z1355,(R Z5736 u106 106),Z1355,Z1355⟩,⟨Z2348,Z6504,Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z6973 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4886 u106 106),(R Z7712 u104 104),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6013,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6654,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3531,(R Z7125 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R Z7274 u104 104),(R u65 Z116 65)⟩,⟨Z988,(R (R Z5168 u48 48) u112 112),Z988,Z988⟩,⟨(R u102 Z1968 102),Z6195,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),(R Z6767 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z365,Z4194,(R Z7469 u104 104),Z365⟩,⟨Z1187,(R (R Z5504 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2203,(R Z6359 u88 88),Z2203,Z2203⟩,⟨(R u127 Z3165 127),Z6884,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4720 u48 48) u112 112),(R (R Z7564 u88 88) u116 116),(R u15 Z622 15)⟩,⟨Z1404,(R (R Z5833 u48 48) u112 112),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z6995,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4926 u76 76),(R Z7738 u116 116),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),(R Z6054 u92 92),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),(R Z6678 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3586,Z7169,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R (R Z7203 u88 88) u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4991 u76 76),(R Z7809 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z6092 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2796 102),(R Z6708 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3881,(R Z7338 u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),Z5239,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u104 104),Z6230,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4440,(R (R Z7508 u88 88) u92 92),(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),(R Z5636 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2251 36),(R Z6399 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3217,Z6916,Z3217,Z3217⟩⟩,⟨⟨Z691,(R (R Z4780 u48 48) u112 112),(R (R Z7653 u92 92) u104 104),Z691⟩,⟨Z1494,(R (R Z5871 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u113 Z2536 113),Z6587,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7030,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R (R Z7231 u92 92) u104 104),Z35⟩,⟨Z951,(R (R (R Z5052 u48 48) u76 76) u112 112),Z951,Z951⟩,⟨(R u36 Z1832 36),Z6132,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2852 127),(R Z6728 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4030,(R Z7407 u88 88),(R u65 Z238 65)⟩,⟨(R u22 Z1090 22),(R (R (R Z5294 u48 48) u106 106) u112 112),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2125,(R Z6296 u88 88),Z2125,Z2125⟩,⟨Z3085,(R Z6832 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R Z482 u26 26),Z4542,(R Z7526 u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1332 90),(R (R Z5694 u48 48) u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2318,(R Z6474 u92 92),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z6948 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,(R Z4852 u106 106),(R Z7687 u92 92),Z718⟩,⟨(R u90 Z1527 90),Z5994,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2572 113),(R Z6619 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3489,(R Z7093 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,Z7252,(R u65 Z67 65)⟩,⟨Z976,(R (R Z5123 u48 48) u112 112),Z976,Z976⟩,⟨(R u102 Z1901 102),Z6170,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6750 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4108 u48 48) u76 76) u112 112),(R Z7441 u116 116),(R u15 Z309 15)⟩,⟨Z1167,(R Z5457 u106 106),Z1167,Z1167⟩,⟨Z2147,Z6334,Z2147,Z2147⟩,⟨Z3124,(R Z6856 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4668 u106 106),(R (R Z7551 u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1367,(R (R Z5747 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2367,Z6514,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4894 u48 48) u112 112),(R Z7716 u104 104),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6019 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6659,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,Z7133,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R Z7280 u116 116),(R u65 Z127 65)⟩,⟨Z996,(R (R Z5179 u48 48) u112 112),Z996,Z996⟩,⟨(R (R u102 Z1972 102) u104 104),Z6202,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2965,(R Z6779 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z374,Z4212,Z7481,Z374⟩,⟨Z1192,Z5587,Z1192,Z1192⟩,⟨Z2219,(R Z6364 u88 88),Z2219,Z2219⟩,⟨Z3194,Z6890,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R Z4738 u76 76),(R Z7613 u104 104),(R u79 Z645 79)⟩,⟨Z1414,(R Z5841 u106 106),Z1414,Z1414⟩,⟨(R u49 Z2509 49),Z6556,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z6999,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4935 u76 76),Z7754,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6063,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z6683,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7177,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R (R Z7208 u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u90 Z904 90),(R Z5004 u76 76),(R Z7834 u116 116),(R u90 Z904 90)⟩,⟨(R u36 Z1820 36),Z6102,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2811 63),Z6713,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3885,Z7351,(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1078 22),Z5246,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2040,Z6242,Z2040,Z2040⟩,⟨(R u127 Z3049 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4460,(R Z7512 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1271 90),(R (R Z5648 u48 48) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2258,Z6430,Z2258,Z2258⟩,⟨Z3221,(R Z6932 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z702,Z4802,(R Z7662 u92 92),Z702⟩,⟨Z1499,Z5939,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6592 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,Z7036,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z7238,(R u1 Z39 1)⟩,⟨Z962,Z5062,Z962,Z962⟩,⟨(R u36 Z1836 36),(R Z6142 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2872,Z6733,Z2872,Z2872⟩⟩,⟨⟨(R u22 Z261 22),Z4046,Z7412,(R u22 Z261 22)⟩,⟨(R u22 Z1094 22),Z5304,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2133 u106 106),Z6308,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,Z6839,Z3092,Z3092⟩⟩,⟨⟨(R u90 Z491 90),(R Z4624 u106 106),(R Z7530 u88 88),(R u90 Z491 90)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5704 u48 48) u112 112),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2327,(R (R Z6483 u92 92) u116 116),Z2327,Z2327⟩,⟨(R u63 Z3247 63),(R Z6954 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,Z4858,Z7692,Z722⟩,⟨(R u90 Z1533 90),Z5999,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2576 113),(R Z6635 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3498,(R Z7112 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,Z7256,(R u65 Z71 65)⟩,⟨Z980,Z5135,Z980,Z980⟩,⟨Z1923,(R Z6178 u88 88),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6755,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4122,Z7448,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z5463,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,(R Z6339 u116 116),Z2151,Z2151⟩,⟨(R u63 Z3140 63),(R Z6865 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,Z4688,(R Z7556 u88 88),Z580⟩,⟨(R Z1390 u92 92),Z5751,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2382 102),Z6526,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3264,Z6983,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4900 u48 48) u112 112),(R Z7724 u116 116),(R u79 Z746 79)⟩,⟨Z1606,Z6027,Z1606,Z1606⟩,⟨(R u36 Z2664 36),(R Z6664 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3559,(R Z7154 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7287 u116 116),Z141⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5189 u48 48) u112 112),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6211,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2988 u26 26),Z6784,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z379,(R (R Z4238 u48 48) u112 112),(R (R Z7489 u88 88) u92 92),Z379⟩,⟨(R u22 Z1196 22),Z5596,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2230,(R (R Z6374 u88 88) u104 104),Z2230,Z2230⟩,⟨Z3198,Z6899,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R Z4749 u76 76),(R (R Z7636 u92 92) u104 104),(R u79 Z656 79)⟩,⟨(R Z1420 u26 26),(R (R (R Z5848 u48 48) u106 106) u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2524 49),Z6562,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z7007,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4962 u48 48) u76 76) u112 112),Z7762,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6071,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6690 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7186,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R (R Z7212 u88 88) u116 116),(R u65 Z26 65)⟩,⟨Z917,(R Z5010 u76 76),(R Z7847 u116 116),Z917⟩,⟨(R u36 Z1824 36),Z6112,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2834 127),(R Z6719 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3982,(R Z7398 u88 88),(R u1 Z213 1)⟩,⟨(R u22 Z1082 22),Z5260,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2084,Z6255,Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R Z6819 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4498 u48 48) u112 112),(R Z7517 u88 88),(R u65 Z447 65)⟩,⟨Z1287,Z5660,Z1287,Z1287⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6439 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3225,Z6937,Z3225,Z3225⟩⟩,⟨⟨Z708,Z4812,(R Z7673 u92 92),Z708⟩,⟨Z1504,Z5959,Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z6604 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7083 u88 88) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7243,(R u1 Z43 1)⟩,⟨Z967,Z5072,Z967,Z967⟩,⟨Z1885,Z6150,Z1885,Z1885⟩,⟨Z2880,Z6740,Z2880,Z2880⟩⟩,⟨⟨(R u102 Z282 102),(R Z4056 u76 76),(R (R Z7427 u92 92) u104 104),(R u102 Z282 102)⟩,⟨(R u22 Z1100 22),Z5310,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2139,Z6314,Z2139,Z2139⟩,⟨Z3100,(R Z6845 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4636 u48 48) u112 112),(R Z7537 u88 88),(R u15 Z513 15)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5729,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2343,(R Z6492 u92 92),Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z6958 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4881,(R Z7698 u104 104),(R u15 Z730 15)⟩,⟨Z1542,Z6007,Z1542,Z1542⟩,⟨(R u49 Z2597 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,(R Z7117 u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3828,Z7263,(R u1 Z101 1)⟩,⟨Z984,Z5145,Z984,Z984⟩,⟨(R u102 Z1958 102),Z6190,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2940 113),Z6760,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4174 u48 48) u112 112),(R Z7454 u104 104),(R u79 Z343 79)⟩,⟨(R u22 Z1183 22),(R Z5492 u106 106),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2155,Z6348,Z2155,Z2155⟩,⟨(R u127 Z3154 127),Z6873,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,(R (R Z4712 u48 48) u112 112),(R Z7560 u88 88),Z588⟩,⟨Z1400,(R Z5821 u106 106),Z1400,Z1400⟩,⟨(R (R Z2397 u106 106) u112 112),Z6536,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R Z6989 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4910 u76 76),(R Z7731 u116 116),(R u79 Z750 79)⟩,⟨Z1630,Z6038,Z1630,Z1630⟩,⟨(R u49 Z2706 49),Z6672,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,Z7159,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z158,Z3866,Z7292,Z158⟩,⟨(R u22 Z1025 22),Z5211,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1989,Z6218,Z1989,Z1989⟩,⟨Z2992,Z6789,Z2992,Z2992⟩⟩,⟨⟨(R Z401 u104 104),Z4340,(R (R Z7498 u88 88) u116 116),(R Z401 u104 104)⟩,⟨Z1200,Z5603,Z1200,Z1200⟩,⟨Z2238,(R Z6384 u88 88),Z2238,Z2238⟩,⟨Z3202,Z6906,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),Z4757,(R Z7643 u92 92),(R u79 Z660 79)⟩,⟨Z1465,(R (R Z5857 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6568,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7018 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4980 u76 76),(R Z7777 u104 104),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1757 102),Z6079,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u22 Z2768 22),Z6695,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3620,Z7192,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7200,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4988 u76 76),(R Z7788 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,Z6087,Z1809,Z1809⟩,⟨Z2790,(R Z6703 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z173,Z3876,(R Z7315 u88 88),Z173⟩,⟨Z1069,Z5220,Z1069,Z1069⟩,⟨(R Z2024 u104 104),Z6226,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3006 90),(R Z6796 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z406,(R (R Z4356 u48 48) u112 112),(R (R Z7504 u88 88) u92 92),Z406⟩,⟨(R Z1259 u26 26),(R (R Z5628 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2245,(R Z6395 u88 88),Z2245,Z2245⟩,⟨Z3212,Z6913,Z3212,Z3212⟩⟩,⟨⟨Z688,Z4769,(R (R Z7649 u92 92) u116 116),Z688⟩,⟨Z1482,(R (R Z5865 u48 48) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7027,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7224 u116 116),(R u65 Z31 65)⟩,⟨Z948,(R (R (R Z5043 u48 48) u76 76) u112 112),Z948,Z948⟩,⟨(R u36 Z1829 36),Z6127,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u127 Z2847 127),(R Z6724 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R (R Z7404 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R u22 Z1087 22),Z5267,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2109,Z6286,Z2109,Z2109⟩,⟨Z3071,(R Z6827 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z459,Z4536,(R Z7522 u88 88),Z459⟩,⟨(R u90 Z1323 90),(R Z5688 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2300,(R Z6455 u92 92),Z2300,Z2300⟩,⟨(R u63 Z3232 63),Z6945,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4836,(R Z7681 u92 92),Z715⟩,⟨(R u22 Z1515 22),(R Z5974 u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2549 49),Z6615,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7090 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,Z7248,(R u65 Z64 65)⟩,⟨Z973,Z5115,Z973,Z973⟩,⟨Z1897,(R Z6159 u116 116),Z1897,Z1897⟩,⟨(R (R Z2907 u88 88) u116 116),Z6747,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4098 u76 76),Z7435,(R Z294 u86 86)⟩,⟨Z1151,Z5441,Z1151,Z1151⟩,⟨Z2144,Z6330,Z2144,Z2144⟩,⟨(R (R Z3121 u92 92) u116 116),Z6852,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R (R Z7548 u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1356,(R Z5737 u106 106),Z1356,Z1356⟩,⟨Z2354,(R Z6508 u104 104),Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4887 u106 106),(R Z7713 u104 104),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6015,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6655,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,Z7127,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R (R Z7275 u104 104) u116 116),(R u65 Z117 65)⟩,⟨Z989,(R (R (R Z5174 u48 48) u106 106) u112 112),Z989,Z989⟩,⟨(R u102 Z1969 102),Z6196,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2955 113),Z6768,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,Z4202,(R (R Z7471 u104 104) u116 116),Z366⟩,⟨Z1188,(R (R Z5505 u48 48) u112 112),Z1188,Z1188⟩,⟨Z2214,(R Z6360 u88 88),Z2214,Z2214⟩,⟨(R u127 Z3166 127),Z6886,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4730,(R (R Z7565 u88 88) u116 116),(R u15 Z630 15)⟩,⟨Z1411,(R (R Z5834 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6551,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),Z6996,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4930 u76 76) u106 106),Z7739,(R u79 Z755 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6058,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2727 113),(R Z6679 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R Z7170 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7204 u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4998 u48 48) u76 76) u112 112),(R (R Z7824 u104 104) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),Z6094,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2801 u86 86),Z6710,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z190 u100 100),Z3882,(R (R Z7340 u92 92) u116 116),(R Z190 u100 100)⟩,⟨(R Z1074 u86 86),(R (R Z5243 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,Z6231,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z6800 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4444 u106 106),(R (R (R Z7509 u88 88) u92 92) u116 116),(R u1 Z415 1)⟩,⟨(R u90 Z1265 90),(R (R Z5639 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2252,(R Z6402 u92 92),Z2252,Z2252⟩,⟨Z3218,(R Z6918 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z692,Z4781,(R Z7655 u92 92),Z692⟩,⟨Z1495,Z5915,Z1495,Z1495⟩,⟨(R u113 Z2537 113),Z6588,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7031 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7233 u92 92),(R u1 Z36 1)⟩,⟨Z952,(R (R (R Z5053 u48 48) u76 76) u112 112),Z952,Z952⟩,⟨(R u36 Z1833 36),Z6135,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2855,Z6729,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4034 u48 48) u112 112),(R (R Z7408 u88 88) u116 116),(R u65 Z239 65)⟩,⟨(R u22 Z1091 22),(R Z5296 u106 106),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2128,Z6298,Z2128,Z2128⟩,⟨Z3086,Z6834,Z3086,Z3086⟩⟩,⟨⟨(R Z483 u26 26),Z4548,(R Z7527 u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1333 90),(R (R Z5698 u48 48) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2319,(R Z6476 u92 92),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R Z6949 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R Z4855 u48 48) u112 112),Z7688,Z719⟩,⟨Z1529,Z5995,Z1529,Z1529⟩,⟨(R u113 Z2573 113),(R Z6620 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R Z7094 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,Z7253,(R u65 Z68 65)⟩,⟨Z977,Z5125,Z977,Z977⟩,⟨(R u102 Z1905 102),Z6174,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6752 u92 92),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u76 76),Z7442,(R u15 Z320 15)⟩,⟨Z1168,(R (R Z5460 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2148,Z6335,Z2148,Z2148⟩,⟨(R u63 Z3126 63),Z6857,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4676,(R Z7552 u88 88),(R u79 Z557 79)⟩,⟨Z1382,(R (R Z5748 u48 48) u112 112),Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u48 48),Z6519,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3260 127),(R Z6980 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4895,(R Z7717 u104 104),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6020 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2645 u116 116),Z6660,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3553,Z7135,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,Z7281,(R u65 Z128 65)⟩,⟨Z999,(R (R Z5183 u48 48) u112 112),Z999,Z999⟩,⟨(R (R u102 Z1973 102) u104 104),Z6203,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2977,Z6780,Z2977,Z2977⟩⟩,⟨⟨Z376,Z4224,Z7482,Z376⟩,⟨(R u22 Z1193 22),(R Z5591 u106 106),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2223,(R Z6366 u88 88),Z2223,Z2223⟩,⟨Z3195,(R Z6894 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4740 u76 76),(R Z7630 u116 116),(R u79 Z646 79)⟩,⟨(R Z1415 u26 26),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2511 49),(R Z6558 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u112 112),Z7000,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4936 u76 76),Z7758,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z6684,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7181 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7209 u88 88),(R u65 Z23 65)⟩,⟨(R u90 Z905 90),(R Z5007 u76 76),Z7836,(R u90 Z905 90)⟩,⟨(R u36 Z1821 36),Z6103,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),Z6714,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3907,(R Z7378 u104 104),Z194⟩,⟨(R u22 Z1079 22),Z5247,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u36 Z2049 36),(R Z6246 u92 92),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3050 127),(R Z6804 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4466,(R Z7513 u88 88),(R u65 Z440 65)⟩,⟨Z1273,(R (R Z5649 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u36 Z2262 36),Z6431,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3222,(R Z6934 u92 92),Z3222,Z3222⟩⟩,⟨⟨Z703,(R (R Z4809 u48 48) u112 112),(R (R Z7668 u92 92) u104 104),Z703⟩,⟨Z1500,(R Z5943 u116 116),Z1500,Z1500⟩,⟨Z2541,Z6594,Z2541,Z2541⟩,⟨Z3434,(R Z7039 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,Z7239,(R u1 Z40 1)⟩,⟨Z964,(R (R Z5069 u48 48) u112 112),Z964,Z964⟩,⟨(R u36 Z1837 36),(R Z6144 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2873,(R Z6734 u88 88),Z2873,Z2873⟩⟩,⟨⟨(R Z269 u38 38),Z4048,(R Z7423 u92 92),(R Z269 u38 38)⟩,⟨(R u22 Z1095 22),(R (R Z5307 u48 48) u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2134 u106 106),Z6310,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3093,(R Z6841 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u90 Z502 90),Z4628,(R (R Z7532 u88 88) u104 104),(R u90 Z502 90)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5706,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2328,(R (R Z6484 u92 92) u116 116),Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R Z6955 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R Z4876 u106 106),(R Z7694 u116 116),Z723⟩,⟨Z1536,Z6000,Z1536,Z1536⟩,⟨(R u113 Z2577 113),(R Z6636 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3500,(R Z7113 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3814,(R Z7258 u104 104),Z88⟩,⟨Z981,Z5136,Z981,Z981⟩,⟨(R u102 Z1955 102),(R Z6180 u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),Z6756,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R Z7450 u116 116),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R (R Z5484 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2152,Z6342,Z2152,Z2152⟩,⟨(R u127 Z3151 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z581,(R (R Z4694 u48 48) u112 112),(R Z7557 u88 88),Z581⟩,⟨(R Z1392 u92 92),Z5752,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2383 102),Z6530,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R Z6985 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4901,Z7725,(R u79 Z747 79)⟩,⟨Z1617,Z6030,Z1617,Z1617⟩,⟨(R u36 Z2666 36),Z6667,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3560,(R (R Z7155 u104 104) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3862,Z7288,Z146⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z5190,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z1977,Z6214,Z1977,Z1977⟩,⟨(R Z2989 u26 26),Z6785,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z380,Z4248,(R Z7491 u88 88),Z380⟩,⟨(R u22 Z1197 22),Z5597,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2235,(R (R Z6375 u88 88) u104 104),Z2235,Z2235⟩,⟨Z3199,Z6902,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R Z4750 u76 76),(R Z7638 u92 92),(R u79 Z657 79)⟩,⟨Z1447,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7008,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z786 79),(R Z4963 u76 76),(R Z7766 u116 116),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6075 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z6691 u116 116),Z2750,Z2750⟩,⟨Z3617,(R Z7188 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z7213 u88 88),(R u65 Z27 65)⟩,⟨Z937,(R Z5011 u76 76),Z7848,Z937⟩,⟨(R u36 Z1825 36),(R Z6114 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2837 127),Z6720,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3984,(R (R Z7399 u88 88) u92 92),(R u65 Z221 65)⟩,⟨(R u22 Z1083 22),(R Z5261 u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2096,(R Z6266 u104 104),Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R (R Z6822 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4500 u48 48) u112 112),(R Z7518 u88 88),(R u65 Z449 65)⟩,⟨(R u90 Z1319 90),Z5661,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6446,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3226,(R Z6939 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z709,Z4827,(R Z7677 u92 92),Z709⟩,⟨(R u22 Z1508 22),Z5960,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2545 49),Z6607,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7084 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7244,(R u1 Z44 1)⟩,⟨Z969,Z5091,Z969,Z969⟩,⟨(R Z1892 u38 38),Z6151,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2881,(R Z6741 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z284,(R Z4064 u76 76),(R Z7429 u92 92),Z284⟩,⟨(R u22 Z1102 22),Z5311,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2140,Z6318,Z2140,Z2140⟩,⟨Z3109,Z6846,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z517 15),Z4640,(R Z7541 u88 88),(R u15 Z517 15)⟩,⟨Z1341,Z5730,Z1341,Z1341⟩,⟨Z2344,Z6494,Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z6961,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4883 u106 106),(R Z7702 u116 116),(R u15 Z731 15)⟩,⟨(R u90 Z1545 90),Z6008,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),(R Z6646 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z7118,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,Z7270,(R u1 Z103 1)⟩,⟨Z985,Z5146,Z985,Z985⟩,⟨(R u102 Z1959 102),Z6191,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2943 113),(R Z6761 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4176 u48 48) u112 112),(R Z7458 u116 116),(R u79 Z344 79)⟩,⟨(R u22 Z1184 22),(R Z5493 u106 106),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2156,(R Z6350 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R Z6875 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,(R (R Z4714 u48 48) u112 112),(R (R Z7561 u88 88) u116 116),Z590⟩,⟨Z1401,(R (R Z5824 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z6990,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4917 u48 48) u76 76) u112 112),Z7732,(R u79 Z751 79)⟩,⟨Z1631,Z6042,Z1631,Z1631⟩,⟨(R u49 Z2707 49),Z6674,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,Z7162,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3868,(R Z7293 u88 88),(R u36 Z159 36)⟩,⟨Z1037,Z5214,Z1037,Z1037⟩,⟨Z2001,Z6219,Z2001,Z2001⟩,⟨(R u90 Z2995 90),(R Z6790 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4344 u106 106),(R Z7499 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1201,(R (R Z5604 u48 48) u112 112),Z1201,Z1201⟩,⟨Z2240,(R Z6386 u88 88),Z2240,Z2240⟩,⟨Z3203,Z6907,Z3203,Z3203⟩⟩,⟨⟨Z669,(R Z4761 u106 106),(R (R Z7645 u92 92) u104 104),Z669⟩,⟨Z1470,(R (R Z5858 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R (R Z7019 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z4983 u76 76),(R (R Z7779 u104 104) u116 116),Z811⟩,⟨(R (R Z1762 u100 100) u106 106),Z6082,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2774 u38 38),Z6696,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3632,Z7193,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31457 ok31457)
