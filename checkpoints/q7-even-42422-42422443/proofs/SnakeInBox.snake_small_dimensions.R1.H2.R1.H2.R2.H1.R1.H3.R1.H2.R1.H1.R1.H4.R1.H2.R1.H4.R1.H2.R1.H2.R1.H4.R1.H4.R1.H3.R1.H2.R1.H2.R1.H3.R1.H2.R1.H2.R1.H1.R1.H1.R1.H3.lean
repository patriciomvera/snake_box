import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s12828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16375513168) (lf 57349) (lf 57349)) (lf 8120705081) (lf 3326221) (lf 7600842279266732589100)) (node (lf 9887652990688889487364) (lf 13289160840) (lf 3309929) (lf 113257214541902)) (node (lf 10478020867438799962132) (lf 1925349) (lf 10939433024) (lf 1098955282677694476)) (node (lf 24741897609229) (lf 7584210991) (lf 963862685005709340) (lf 11140726822))) (node (node (node (lf 4630618117) (lf 8560136028093227171896) (lf 4630618117) (lf 4630618117)) (lf 4362575917) (lf 3162411) (lf 94566053740588)) (node (lf 1187857) (lf 129755929673868) (lf 3539321) (lf 117656066408534)) (node (lf 1368227) (lf 7315693637) (lf 10939760730) (lf 9932832788)) (node (lf 1433647) (lf 68727597867093) (lf 95665833492508) (lf 7453331375972059414570))) (node (node (node (lf 13355786375) (lf 1099008059235991640) (lf 13355786375) (lf 13355786375)) (lf 516151) (lf 3260741) (lf 963865983809404974)) (node (lf 12013756563) (lf 133055269986498) (lf 89619861569552) (lf 9127526408)) (node (lf 8486322021408760414342) (lf 6912794663) (lf 756683910557270032) (lf 12348489764)) (node (lf 7852204083) (lf 66528305946681) (lf 8322482204) (lf 111063023042616))) (node (node (lf 1187977) (lf 1459212463387459588) (lf 3277139) (lf 113255738097728)) (node (lf 12282159239) (lf 103367511432038939215151126) (lf 10939662364) (lf 93467883945996)) (node (lf 128104447402121) (lf 8255283307) (lf 963849490866372624) (lf 891816085010481188)) (node (lf 11363464596172407341076) (lf 14093861976347205419070) (lf 92366493450280) (lf 115461874925636)))) (node (node (node (node (lf 1138821) (lf 15570108504) (lf 1138821) (lf 1138821)) (lf 12416630952) (lf 3227927) (lf 783720901484331052)) (node (lf 3154255887) (lf 12175328513094792527882) (lf 3285391) (lf 113258019897422)) (node (lf 86441664369572614215221262) (lf 1925351) (lf 10939760704) (lf 1044916484390027284)) (node (lf 59926403964941) (lf 1657386792662171752) (lf 94562295316508) (lf 134151559610406))) (node (node (node (lf 9463472261) (lf 9002893914660080746552) (lf 9463472261) (lf 9463472261)) (lf 68723839311917) (lf 3424565) (lf 94566322405420)) (node (lf 10035389081661512728584) (lf 100949364644900102929465358) (lf 3391869) (lf 666607514057605128)) (node (lf 6778331173) (lf 6778560549) (lf 783705503086903312) (lf 8560090972305744085012)) (node (lf 96218677297294) (lf 8389566549) (lf 113254932676636) (lf 107764085456946))) (node (node (lf 13355901063) (lf 1441187619047702560) (lf 3211591) (lf 95665834033198)) (node (lf 5704491029) (lf 48933972369477) (lf 89619861864464) (lf 828737104132898824)) (node (lf 22542605918217) (lf 127558852591782) (lf 774698306785083408) (lf 13556596772)) (node (lf 7852154917) (lf 13872496543863466033208) (lf 774711502937882664) (lf 127555697705016))) (node (node (lf 5033517067) (lf 1613957) (lf 3211609) (lf 7516880960)) (node (lf 12416376981) (lf 66526426882133) (lf 94568939470892) (lf 107761535320076)) (node (lf 127555698237576) (lf 15906726091) (lf 79173159223312) (lf 1098981670956531748)) (node (lf 828762948696850582) (lf 3227907) (lf 927833890537193512) (lf 134153572876356)))) (node (node (node (node (lf 1335443) (lf 134155988795496) (lf 1335443) (lf 1335443)) (lf 103366643826858) (lf 3490079) (lf 94565516705836)) (node (lf 9731956871) (lf 15906463941) (lf 3482023) (lf 117656066375764)) (node (lf 10335993998) (lf 1990891) (lf 113260637323342) (lf 97866467393556)) (node (lf 59927477723149) (lf 8255348851) (lf 94565516541980) (lf 101166478721066))) (node (node (node (lf 13221666949) (lf 1044938474622943292) (lf 13221666949) (lf 13221666949)) (lf 8389107741) (lf 3440961) (lf 95665565204526)) (node (lf 1543675923) (lf 13893189774) (lf 3539325) (lf 91268592222216)) (node (lf 56628003282983) (lf 16443613413) (lf 6346436645261274316816) (lf 9003056024455457079316)) (node (lf 102816619585683) (lf 16443654372) (lf 8053587996) (lf 115460666966066))) (node (node (lf 1188959098322862084) (lf 614467) (lf 3244363) (lf 927841586850152502)) (node (lf 5838921751) (lf 64327135158293) (lf 89619862077456) (lf 945830694444744712)) (node (lf 57727112241161) (lf 13282196222757368004648) (lf 783705505637187600) (lf 15570108452)) (node (lf 7852236857) (lf 8389615675) (lf 783718700179374120) (lf 108864268189756))) (node (node (lf 11476787339) (lf 14430101703) (lf 3440987) (lf 117656066375744)) (node (lf 12349259924) (lf 12765696389844702937114) (lf 95668451098670) (lf 129751768203276)) (node (lf 96218878664843) (lf 68727060930667) (lf 79172354080784) (lf 1098993765584617508)) (node (lf 1515577) (lf 3178761) (lf 963862685274521640) (lf 13556645962)))) (node (node (node (node (lf 2483101701) (lf 9003056040948131495986) (lf 2483101701) (lf 2483101701)) (lf 4362575931) (lf 3309861) (lf 927836087278747692)) (node (lf 11745222791) (lf 1941701) (lf 3375481) (lf 8053981268)) (node (lf 1335331) (lf 7852597349) (lf 10939662420) (lf 108861583835156)) (node (lf 103365704237196) (lf 7718199347) (lf 95663149137948) (lf 127554758180906))) (node (node (node (lf 2617434119) (lf 1062957271447437380) (lf 2617434119) (lf 2617434119)) (lf 1548474) (lf 3547567) (lf 963865983540953134)) (node (lf 10403094675) (lf 184723389923344) (lf 3539327) (lf 101164197019656)) (node (lf 100617059377319) (lf 7047274567) (lf 756683907872915472) (lf 1098969576328445988)) (node (lf 1089971177395601554) (lf 8121147447) (lf 6040485916) (lf 134152364916786))) (node (node (lf 1188972292932182020) (lf 1663171) (lf 3490127) (lf 102262903406650)) (node (lf 1499287) (lf 64327135043605) (lf 94568939094044) (lf 81373255860236)) (node (lf 57728185999369) (lf 15638241449) (lf 819734301314039824) (lf 1044932977064558628)) (node (lf 4093943829) (lf 1711436586065756220) (lf 927833887450071080) (lf 127555966140476))) (node (node (lf 1155085) (lf 13356277897) (lf 3162467) (lf 8322416704)) (node (lf 6107144219) (lf 843877) (lf 100066497790006) (lf 882782498684698636)) (node (lf 8633913990596238000266) (lf 13429788191944845590572) (lf 783718697226534940) (lf 97867675353126)) (node (lf 35737953558569) (lf 3326217) (lf 92367030534184) (lf 14093533264))))) (node (node (node (node (node (lf 90119) (lf 127557442535506) (lf 90119) (lf 90119)) (lf 8120639529) (lf 3490065) (lf 7895990184446622285868)) (node (lf 11610988683) (lf 15570878600) (lf 3178861) (lf 113257751412814)) (node (lf 10478020867438799962124) (lf 1990885) (lf 10939482176) (lf 9932406804)) (node (lf 59926403964965) (lf 7449731119) (lf 92366493253660) (lf 11140792358))) (node (node (node (lf 2483200005) (lf 8707709980683172020280) (lf 2483200005) (lf 2483200005)) (lf 4362575901) (lf 3309867) (lf 94566322176044)) (node (lf 44531361898509) (lf 1695823) (lf 3187075) (lf 16375513183)) (node (lf 1400995) (lf 7315693605) (lf 10939760752) (lf 127553281785876)) (node (lf 11142328850567594852366) (lf 8389599349) (lf 100061195714588) (lf 9002857878166480322602))) (node (node (node (lf 11208351879) (lf 9003074085033454960744) (lf 11208351879) (lf 11208351879)) (lf 516143) (lf 3293509) (lf 95665028546606)) (node (lf 14161436819) (lf 117661905731730) (lf 756694357259911184) (lf 127552476479496)) (node (lf 8486322024707295297670) (lf 15638257863) (lf 6420241635954756255760) (lf 12616957988)) (node (lf 4094058533) (lf 66527500640313) (lf 6715389554328785485864) (lf 12348686392))) (node (node (lf 1384585) (lf 1459221259480481796) (lf 3359063) (lf 113257751363648)) (node (lf 14429642887) (lf 14430126278) (lf 10939760668) (lf 97865930522636)) (node (lf 128105521160329) (lf 7315742795) (lf 79170877521936) (lf 909830483788398628)) (node (lf 1499191) (lf 3162371) (lf 92367030321192) (lf 13154058308)))) (node (node (node (node (lf 1204357) (lf 15838576728) (lf 1204357) (lf 1204357)) (lf 1531963) (lf 3490077) (lf 927836086473326636)) (node (lf 5301739535) (lf 13893197963) (lf 3375473) (lf 113257751642190)) (node (lf 1269911) (lf 1990887) (lf 113255335444515) (lf 1098959680723779604)) (node (lf 33538124849165) (lf 1657386792662171728) (lf 927836086473162780) (lf 9002812839971183280166))) (node (node (node (lf 10000343173) (lf 9002956965054864048184) (lf 10000343173) (lf 10000343173)) (lf 68723839311901) (lf 3350935) (lf 94566322470956)) (node (lf 9731948680) (lf 100949364644900102929432590) (lf 3416479) (lf 81372987424776)) (node (lf 88255274378863047984037892) (lf 15906709733) (lf 79169132396560) (lf 6936804515414115024916)) (node (lf 11745444006) (lf 16443654372) (lf 5637668892) (lf 108863597101106))) (node (node (lf 13356032135) (lf 1441187619047669792) (lf 3260743) (lf 95665834098734)) (node (lf 10182981046450943836164) (lf 64327403610195) (lf 927831143100301328) (lf 7748515291257270468616)) (node (lf 57727112241189) (lf 1908841) (lf 774698308261478416) (lf 655396)) (node (lf 7852154901) (lf 13872496543862660726840) (lf 774711503206318120) (lf 129754720993336))) (node (node (lf 9597722763) (lf 1630279) (lf 3277145) (lf 8053751872)) (node (lf 12416376969) (lf 189124053770324) (lf 94568939749420) (lf 9395896332)) (node (lf 32438747504683) (lf 15906726059) (lf 927820693713305616) (lf 1062957271447273508)) (node (lf 101167352135830) (lf 3285391) (lf 92366493614120) (lf 127556637229126)))) (node (node (node (node (lf 7158066364012550996100) (lf 134156257230956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103366643761306) (lf 3178789) (lf 94566053576748)) (node (lf 13892722831) (lf 13624713357) (lf 3506545) (lf 7516930132)) (node (lf 2214830097) (lf 1990819) (lf 113260637388878) (lf 101165002326036)) (node (lf 103915460059277) (lf 7852679251) (lf 94566053412892) (lf 103365502009386))) (node (node (node (lf 882786900221427845) (lf 1062952873400860732) (lf 882786900221427845) (lf 882786900221427845)) (lf 68723570745373) (lf 3473729) (lf 95665833639982)) (node (lf 5570207763) (lf 13893157006) (lf 3359103) (lf 7231871349203642138632)) (node (lf 30239724199943) (lf 15906676933) (lf 6420223621556246741008) (lf 11140382756)) (node (lf 133602945163411) (lf 2007268) (lf 8322023452) (lf 11946098738))) (node (node (lf 9740061023700435124228) (lf 680003) (lf 3293515) (lf 100063880314934)) (node (lf 10256777044238822162438) (lf 64327403610181) (lf 89619862257680) (lf 9002956938666584981512)) (node (lf 31338833158153) (lf 13282196226605860044840) (lf 783705506039840784) (lf 15838576676)) (node (lf 3825508373) (lf 8255135803) (lf 783718702461075496) (lf 12617121852))) (node (node (lf 11476885643) (lf 15503843527) (lf 3490139) (lf 7516930112)) (node (lf 12349259912) (lf 778331) (lf 95668451344430) (lf 134149814779916)) (node (lf 129204361732267) (lf 68727060930661) (lf 79172890951696) (lf 1099005860212703268)) (node (lf 4362543159) (lf 3211529) (lf 963862686750916648) (lf 127556905664586)))) (node (node (node (node (lf 4630585349) (lf 7305757431078695960632) (lf 4630585349) (lf 4630585349)) (lf 4094124061) (lf 3326245) (lf 927836089292013612)) (node (lf 13892706439) (lf 1613965) (lf 3424633) (lf 8322416724)) (node (lf 303139) (lf 7047258181) (lf 8053751843) (lf 111060607123476)) (node (lf 129754989961386) (lf 16443662547) (lf 95663551791132) (lf 129753781469226))) (node (node (node (lf 4765048839) (lf 9003074065242245660740) (lf 4765048839) (lf 4765048839)) (lf 12685099180) (lf 3178821) (lf 95663552102446)) (node (lf 12013707411) (lf 1728595) (lf 89619861889040) (lf 103363220307976)) (node (lf 6715398561535624495238) (lf 7047274535) (lf 756683908275568656) (lf 11408850980)) (node (lf 1089973376418857106) (lf 66528440393817) (lf 7516880924) (lf 103366441533496))) (node (node (lf 9731907719) (lf 1728707) (lf 3211601) (lf 102262903570490)) (node (lf 1761431) (lf 48934106587207) (lf 95668450738204) (lf 9395535884)) (node (lf 10920940896786378440740) (lf 128108541542568) (lf 819734305072136208) (lf 846777889042399268)) (node (lf 7852236837) (lf 1711436586065690684) (lf 92364614402088) (lf 129754989428796))) (node (node (lf 15944059559947) (lf 15637995657) (lf 3309923) (lf 8322482240)) (node (lf 6107389979) (lf 876647) (lf 100066497855542) (lf 1062926485121794060)) (node (lf 8633913991695749628042) (lf 15906726061) (lf 92363272028188) (lf 101166210285606)) (node (lf 66524816023607) (lf 3178765) (lf 92367030714408) (lf 720976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 129756465823826) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 66524816023593) (lf 3522833) (lf 783720899202629676)) (node (lf 11611021453) (lf 15570862216) (lf 3195245) (lf 113258019848270)) (node (lf 221207) (lf 1876163) (lf 10939662400) (lf 828743699055018004)) (node (lf 33538124898317) (lf 62129856946257) (lf 92367030124572) (lf 127554489745446))) (node (node (node (lf 4630683653) (lf 9002857885863061717048) (lf 4630683653) (lf 4630683653)) (lf 8389140541) (lf 3326251) (lf 94565516918828)) (node (lf 44531361882121) (lf 44535523139655) (lf 3219847) (lf 5460866824533992112136)) (node (lf 1466531) (lf 7852564549) (lf 756683904920027152) (lf 129752305074196)) (node (lf 11142328850567594819598) (lf 8121131109) (lf 102258876825628) (lf 101167015591986))) (node (node (lf 13355835527) (lf 11806208975238779568160) (lf 3342661) (lf 95665565417518)) (node (lf 1220629) (lf 1089988771729391762) (lf 774708755769425936) (lf 129751499767816)) (node (lf 1384489) (lf 15638257831) (lf 774698305040252944) (lf 13153894436)) (node (lf 7852236851) (lf 13872496543863466164312) (lf 774711499179786280) (lf 115461069619256))) (node (node (lf 2885787659) (lf 11953940565910645915652) (lf 3424599) (lf 113258019799104)) (node (lf 14429905047) (lf 14430126230) (lf 92369916461096) (lf 101164465455116)) (node (lf 101166412513416) (lf 7315742763) (lf 79172353916944) (lf 103359462211620)) (node (lf 101717107957927) (lf 3187075) (lf 92367298756648) (lf 127556503011396)))) (node (node (node (node (lf 1204359) (lf 16375513176) (lf 1204359) (lf 1204359)) (lf 103916399648939) (lf 3522845) (lf 94563637657644)) (node (lf 5301985295) (lf 1053955576127045770) (lf 3408241) (lf 117653784674388)) (node (lf 1269903) (lf 1892547) (lf 113260637093966) (lf 91269397528596)) (node (lf 59927477723173) (lf 1657386792662138960) (lf 94563637493788) (lf 828753596807315494))) (node (node (node (lf 13221568645) (lf 8707746011679214305340) (lf 13221568645) (lf 13221568645)) (lf 4094009373) (lf 3375425) (lf 95663149285422)) (node (lf 9731932296) (lf 13893189830) (lf 3441021) (lf 9127100424)) (node (lf 1368103) (lf 16443580645) (lf 79170474573840) (lf 9002839851673342902292)) (node (lf 11745443982) (lf 2007282) (lf 117653516058652) (lf 111062620389426))) (node (node (lf 1122313) (lf 565315) (lf 3162443) (lf 927841584031465526)) (node (lf 10000416900) (lf 64327135158341) (lf 89619862028304) (lf 882780299661443080)) (node (lf 31338833174537) (lf 66528037642281) (lf 774698309066784784) (lf 14093533220)) (node (lf 4094107685) (lf 13872496542763149099064) (lf 7600842277067709333544) (lf 134152767569976))) (node (node (lf 10403029131) (lf 12027736546106338197510) (lf 3359067) (lf 8322187328)) (node (lf 12416360585) (lf 12765570287405265141786) (lf 819750800632234030) (lf 9395961868)) (node (lf 90068884532266470469812234) (lf 15772246187) (lf 963849490866536464) (lf 1098986069003108388)) (node (lf 101167352037526) (lf 3293443) (lf 92367030485032) (lf 129755660517446)))) (node (node (node (node (lf 872488965) (lf 6936804531906789441586) (lf 872488965) (lf 872488965)) (lf 102816283967642) (lf 3195173) (lf 94566322012204)) (node (lf 11745222795) (lf 1941707) (lf 3539313) (lf 8053801044)) (node (lf 4362346525) (lf 8929278100447367282850) (lf 113260637421646) (lf 103364025614356)) (node (lf 130304812884139) (lf 7852679219) (lf 94566321848348) (lf 107763548586026))) (node (node (node (lf 2617319431) (lf 1098981670956695612) (lf 2617319431) (lf 2617319431)) (lf 12685099180) (lf 3506497) (lf 927837186387722286)) (node (lf 5570224147) (lf 62127843434513) (lf 3383707) (lf 747672310840082440)) (node (lf 56628540203047) (lf 16443547845) (lf 6715371526736136437776) (lf 801731996492808228)) (node (lf 837769598262853778) (lf 8121147495) (lf 113255335444508) (lf 127555295051826))) (node (node (lf 1188972292462395396) (lf 1614019) (lf 3359055) (lf 927843783054721082)) (node (lf 1237139) (lf 48933972254741) (lf 89619862323216) (lf 1098953083654438920)) (node (lf 57728185999397) (lf 13282196226605860028456) (lf 783705507516235792) (lf 16375513124)) (node (lf 7852204069) (lf 68727732084845) (lf 819747495453573160) (lf 115461338054716))) (node (node (lf 13624500363) (lf 8486466157489704943750) (lf 3318163) (lf 8053801024)) (node (lf 12349243528) (lf 778327) (lf 95668451377198) (lf 846753701128798220)) (node (lf 102815948431499) (lf 68727060930605) (lf 79173159387152) (lf 1099008059235991588)) (node (lf 3825655849) (lf 3227913) (lf 963862687556223016) (lf 129755928952906)))) (node (node (node (node (lf 1409392645) (lf 7453331383668640809016) (lf 1409392645) (lf 1409392645)) (lf 8389107771) (lf 3162407) (lf 927836089560449068)) (node (lf 13892968591) (lf 15906414733) (lf 3449251) (lf 8322482260)) (node (lf 319523) (lf 7047258149) (lf 10939760724) (lf 9932767252)) (node (lf 129753983303820) (lf 16443662515) (lf 95665028186140) (lf 134151828045866))) (node (node (node (lf 9597689991) (lf 1062964968028831826) (lf 9597689991) (lf 9597689991)) (lf 1548460) (lf 3195205) (lf 95665565368366)) (node (lf 14161191059) (lf 50033618231379) (lf 113260637044803) (lf 107761266884616)) (node (lf 8486322024707362447522) (lf 7986798663) (lf 756683909751963664) (lf 846770192460890148)) (node (lf 3825623077) (lf 66528306077785) (lf 8053751836) (lf 107764488110136))) (node (node (lf 1122439) (lf 1613893) (lf 3244369) (lf 113255335444544)) (node (lf 12282159251) (lf 48934106587159) (lf 10939269148) (lf 76971182948364)) (node (lf 101716168335497) (lf 1925227) (lf 927820693310537744) (lf 101160975794212)) (node (lf 7852236821) (lf 1711436585663037500) (lf 963862685005905960) (lf 134153036005436))) (node (node (lf 15944059559941) (lf 15637979273) (lf 3342691) (lf 963883575726997582)) (node (lf 12550627475) (lf 106994141370981130044981282) (lf 102265521143866) (lf 945832893468000268)) (node (lf 1417261) (lf 130307833233580) (lf 927833887449874460) (lf 103365233573926)) (node (lf 66524279136297) (lf 3244301) (lf 92367299149864) (lf 15570108496))))) (node (node (node (node (node (lf 1106053) (lf 134154512400466) (lf 1106053) (lf 1106053)) (lf 12416639145) (lf 3326229) (lf 783720901215895596)) (node (lf 774698310208405636) (lf 1663051) (lf 3244397) (lf 113257751461966)) (node (lf 221199) (lf 1876131) (lf 10939727936) (lf 846758097832935444)) (node (lf 59927477723179) (lf 62129722695761) (lf 819749693805658140) (lf 129753513033766))) (node (node (node (lf 4630814725) (lf 7748515317645549535288) (lf 4630814725) (lf 4630814725)) (lf 35738221912093) (lf 3359023) (lf 94566053969964)) (node (lf 10035389081661512728588) (lf 61028331806795) (lf 3375485) (lf 630578717038575624)) (node (lf 2751766533) (lf 7852564517) (lf 774698303697944592) (lf 134150351650836)) (node (lf 96218744414351) (lf 8121131093) (lf 102262903357468) (lf 103366038880306))) (node (node (lf 11208417415) (lf 1441187619047702584) (lf 3162439) (lf 95665833852974)) (node (lf 1946329107) (lf 133055068520594) (lf 819744752043212816) (lf 134149546344456)) (node (lf 31338833174565) (lf 15503777959) (lf 774698306382430224) (lf 13288128548)) (node (lf 3422855189) (lf 13872496543863466164280) (lf 774711500521963560) (lf 12348751928))) (node (node (lf 5033271307) (lf 1876165) (lf 3490135) (lf 6040485952)) (node (lf 10134659209) (lf 14430027926) (lf 94568939421740) (lf 103363488743436)) (node (lf 127554691580040) (lf 7181262891) (lf 79172890787856) (lf 1062952873400696868)) (node (lf 101717107859607) (lf 3219847) (lf 927833888255492136) (lf 129755526299716)))) (node (node (node (node (lf 1204363) (lf 129757942218856) (lf 1204363) (lf 1204363)) (lf 103916399583387) (lf 3359007) (lf 963864884029161516)) (node (lf 9731956875) (lf 1663173) (lf 3457393) (lf 117655797940308)) (node (lf 1237135) (lf 1892515) (lf 113260637143118) (lf 93468420816916)) (node (lf 59926403915789) (lf 7986913395) (lf 963864884028997660) (lf 9002956955159259398182))) (node (node (node (lf 10000375941) (lf 891816085681651772) (lf 10000375941) (lf 10000375941)) (lf 8389107757) (lf 3408193) (lf 95663551938606)) (node (lf 1204243) (lf 113813011087502) (lf 3506557) (lf 74772696563720)) (node (lf 30239724216359) (lf 15638241477) (lf 79173158928400) (lf 9002857866071852417044)) (node (lf 11745411214) (lf 16443654372) (lf 7516717084) (lf 11946033202))) (node (node (lf 9740061023700435124228) (lf 581699) (lf 3195211) (lf 100063611715638)) (node (lf 5838659591) (lf 46734814781461) (lf 79170474893328) (lf 9002893888271801679880)) (node (lf 57728185999399) (lf 13282160193960349040680) (lf 783705504295010320) (lf 720932)) (node (lf 4094107669) (lf 8389615707) (lf 7895990182247599030312) (lf 107764756545596))) (node (node (lf 11476770955) (lf 12027736550504384708614) (lf 3391835) (lf 117653784674368)) (node (lf 10067542152) (lf 12765696389844703002650) (lf 95668450885678) (lf 127552744914956)) (node (lf 102816082665643) (lf 1941613) (lf 79170877685776) (lf 129749620490276)) (node (lf 100617260679318) (lf 3318163) (lf 92367298920488) (lf 134153707094086)))) (node (node (node (node (lf 1409359877) (lf 8707709977384637136946) (lf 1409359877) (lf 1409359877)) (lf 1548349) (lf 3227941) (lf 927836086876094508)) (node (lf 13892706443) (lf 1663117) (lf 3252619) (lf 8322236500)) (node (lf 4362346513) (lf 7315726437) (lf 7516880931) (lf 107762072190996)) (node (lf 130304812884109) (lf 7986896979) (lf 95661806960668) (lf 11409162282))) (node (node (node (lf 4764803079) (lf 8707809066472044118084) (lf 4764803079) (lf 4764803079)) (lf 12685099180) (lf 3522881) (lf 927837186790375470)) (node (lf 10134659219) (lf 184725470322766) (lf 3441023) (lf 97865662087176)) (node (lf 88859811120685952352403462) (lf 1892455) (lf 756683906530738192) (lf 91265370996772)) (node (lf 1089973376620322978) (lf 8121147479) (lf 117653516222492) (lf 129754318340146))) (node (node (lf 1188972292932182022) (lf 1630403) (lf 3408207) (lf 102260219052090)) (node (lf 1237127) (lf 64327403610133) (lf 89619862355984) (lf 666609713080860684)) (node (lf 57727112224777) (lf 15638257833) (lf 783705508053106704) (lf 846774590507466788)) (node (lf 7852204053) (lf 1711436586065756268) (lf 819747499211669544) (lf 12617187388))) (node (node (lf 7453250302387237781643) (lf 15637995717) (lf 3514795) (lf 8322236480)) (node (lf 1946378259) (lf 778319) (lf 100066497396790) (lf 8707709956493916209164)) (node (lf 8633859947400709554314) (lf 13429734148749317144620) (lf 774711497837576220) (lf 93469628776486)) (node (lf 8120639543) (lf 3293449) (lf 92366493663272) (lf 134153975529546)))) (node (node (node (node (lf 2483134469) (lf 846777890384609336) (lf 2483134469) (lf 2483134469)) (lf 68723570860061) (lf 3424553) (lf 94565516869676)) (node (lf 7600842263877932630150) (lf 1941645) (lf 3506553) (lf 117655797973078)) (node (lf 352291) (lf 7852630117) (lf 10939662426) (lf 115458653700116)) (node (lf 129754989961356) (lf 16309182643) (lf 95665565057052) (lf 6936777505910978658346))) (node (node (node (lf 11208302727) (lf 9003074072938827055186) (lf 11208302727) (lf 11208302727)) (lf 532543) (lf 3227973) (lf 95665833803822)) (node (lf 12013723795) (lf 102158438002440724053245970) (lf 10939662403) (lf 9127460872)) (node (lf 8486285992611741450374) (lf 7986798631) (lf 756683910288834576) (lf 11945787428)) (node (lf 3825623061) (lf 66528306077753) (lf 8322187292) (lf 108863999754296))) (node (node (lf 1122437) (lf 1459221260487139394) (lf 3342673) (lf 963883575726948416)) (node (lf 14429642899) (lf 103367511432038939215151174) (lf 113260637044764) (lf 91268860657676)) (node (lf 128105521160359) (lf 7449976939) (lf 79170474868752) (lf 1098979471933243428)) (node (lf 7852040213) (lf 1007727) (lf 92365017055272) (lf 13153992772))) (node (node (lf 24740957921293) (lf 15570878660) (lf 3211625) (lf 113255738146894)) (node (lf 12550627467) (lf 1892581) (lf 113260637044800) (lf 9002956940865608237068)) (node (lf 33538124898341) (lf 7584211023) (lf 92364614205468) (lf 107763280150566)) (node (lf 4362543145) (lf 3293453) (lf 92367299215400) (lf 15838576720))))))
set_option maxRecDepth 524288 in
private def p12828 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2041fec3fd082d239e20c844304c523961cd83b091c7018c07948e1873621aa09dc03f0275029e08b80a691bf10dc1f0489d804e097c44e812a91bb048c09081aa812300d400d805507e60982047c08f0122004a46dc1530ea12366194826491af1d4c0aa880e91ab1ae43e481570e811b96372818f0e81234e1a6885c91a31d3c0aa8808919f0edc1e448cd879e0f62465c09d056523263a186e703021e4a0bbc36b02ed03ee1e980fa918f0e741d7486581f22192462c029010d230e1e783da9183072436348bf81ca0b9a45ec0db05cd22ee04e81ae880b044c1ba807f080922e61788102916f00bc22648b581f20bba0d6c09d035903de04084010889031e06380f691670f9c21e410d821a02aa09ec13d075a0a0a458c301115f0c441d748ad8492040c455c40b086922a63ff818d0e9511be07e811088af11bc22b48a78706068a452c351082b0f9c20a48a384560922109c16f0426043420648a184920f6c44fc47b085d227620d84449137023415540f781ee04020f5c0d903d521f604480a7849221f405344b1812202aa206c16f0359096612c82a085e3103425840fb81f60bc244cc10f01dd225e01f813e912b0d1409f42a986fe0aa2449c0f9110b0f3c1784883822a092243ec4030869125621b849490ef03e41e782bd05dd21761bf838c90a70e0c0d2484d8d821af416986c68edb0f3c177448d891a0f6a25cc10f01e510960a88750881f109420744b7800a102225ac32b06b51016053838b080a1252259c32b111112ae13882e689531d141928754894b0b3438b44a381860e7c0dd4007800e0034066449d87b20c7c1ed4497805e021a248c0191099123e1798884891306243b6441d80d2107223bc18d10f911d6121887688e7093442e443985e6214a125c23f0495068e12181a282db047c0b640a9822e02a209bc11d026d069612181a4851309441444247847e091a122c23f0489098e126826284bf093412f42bf84a60afa136c24f04d90bb617982ec85e30bcc17842a985ee0aa221bc439086d101621c8404821311dc084440b88ee102a22cc47708b110ae23b8472880711dc201441b8856106a200c42b08010fe621583f8800b11d400243ff88ea0ffa23ec491091d10a624e842888cb1274232447b895612a2237c4ab08dd104625a841087db12d41f6446d896a11b2231c4b508c5115625a845488d71224235445d892e1172228c49708a10ff624b83fc88d31294234445b894a116a17ec4a305f90f8e25183e287c312e41f04479896e0f82208c4b307c10bf623c82fc881f11f417e440988f60bf2084c41102110fb6207810881a71024069400587da00121f4c3e900090f8e1f1800485df0bcc17742df85ea0b7a170c2f505c10aae17b82aa90ff048443f48818246220a435c25b1101216e1a3885a851b0d9c435426f849e09ba0bbc12302ed096612c828c8407049410142c184b60b020a0c1210281050e090814282f3048c0bc41b5824a06d20dcc12503710b0e12d82c28277048409d41b7824a06da0ddc125037505ee091817a84eb095c13a42c784b60b1a04cc2570131213e092884e91230cb41d5488f817a02dc4368044911b0cb41ad888b86160eaa20fc49d083d119e23b84668133012c1a38274812b026404a801284cb093413242c584b60b12206c439081907a606c81e88937127424d4889868a0d6a162c39f0589221e1d682e6859f1fa439382cf100d0b1606182c4910b03e415e82ec910709641b68314884b10ac2124881817a0b1a43fc03f028121f60c886da90f712041fbc47507ed21e63f787f7054a200209ec121068a04f243bc089034921d61d183d890e70c6c1a84261849a0982438c11f00ca05b23b6c365023e01943b6816d08420fea437c6b9014a1b92436c0db05c910761288367083a21ae08f806902d9110e23a844290d3042c079486786620eaa203c4450856101a1d6c34707592196064810090c70e0412180890345123625484ab091921861c0837507151db603285d68ed71dac193832310751dae3b5831f0ed9217e3a281490efd0fce1f9843c90bb006c131404584ae011404e827490b707941d64427896a109a42cc70302921c3242bc0db01e521563a5878102921afa09fc121027d0eb609083ac90a703e41784851813a0ac2427c39f018606e2137c341007609ba426c149109704ac029841507e712941f9484988c2105a327c1570255175e00a80a50101120e17e8483094611e22eac387090f0d8c1bb447f887e118624b848681cf039c088445381ca0b92226c06f010d0de61b1837881730bec1a740b7817202dc0884447894611321f2c3e5088d108625184208893112422743eb87d611821f3c3e708fd11261f38448883b0a2421183ef87de114a1d9c4a30839038e19d835081c302f406640df81be038c00940dd81c2037400940d781ae035400940a9811202a21d6c04b0281092611f8248840702ec0dc41f787660c0c1d641f583ea08040f981ff0bad07d60fb864f03ea178a0fbc1f704061752423c6e1031e1e6a422c6db0ea6062439d47a7831e1bca095c11b02551aa635481d1039a1d5236bc74303921e9a354c74103b61f32353c7db070e1f62021c043008e0442352c02f0199005e00b86a5002a006436b46a5802e1aa400f86a4802f005c00e80230d4d061e0c3818d0e75) (ReplayFast.packedGroup 6 0x3b438444398de61b8c0e486da85530aa422b84388ee703241d4877288df069c237890a8133214404c465984621962380c827059620a237ec30d0dfa0b3438048cb832a05da1a7c31b06760d3a29ac53703f614d244fc19f00de066a429c1a1027d212640087fb05a61f7a023c0d9008d11de23b875303161bc234fc7b9038e1c9a0b9c17303550d4619d835081331a7c04c4847866a0ec23bdc0d9040e238a1eec23107460f722d2c5a7043616921c5c2b507151bfe07c88ac8d63072c3aa46a3928e12d2350c14702921ae212dc6b10ef5023e12d82e5022202f4047430d85920b4c37f4305861a0c141ad430f861e0c1c1ad469f88a60eb2344c06301e912de191884911b50f8e08f806507c511ce08e84b681ef03dc2394687818a07c406d80f080b307dc02c445d8056033217ac3d9113e0912173c89f0491016617982f500b21a8417a82f300b21a8c34f83a10d19016635182f705e60164138845d0cfd0166173805905ee0bcc33f82f705e6117634383a10d110fd61fa845d0571014e00a8052908b045c467824a8957044c119807f02050f5e1e783d685670234429410f84e212ac02cc10f0565015e13888ca800301640008056829f21144238155029e1cca457c927115d252605286f2915f17b41d485fe9073045c1c546c3822e0922198c331115e0df216cc83905b21b0a4a3c2ff06120df2422c7c9108a1d021e5c3cb049522e6089823300fe22e2353c6a70fa523b606c81ee86430c84476494186de250244dc3831135236e19188da827f0d1c09f48478f0a051c3a8484582961dea1e0c93f07820f0c4084841908a210442381810de125160a5878690731b0c16982d50e4d1e0e14d819e883f107c21846ef8e9e20240a58782894b1d3c40681df0e410b3e41c84a5059d1b7e377814b0dbd210e42187d892871d2c3fe814b0f01210e3a1814b0ef921064228183108d20fe40786c502ae1d4a1c5c249092a0e2a1f5c06907d512de01d84b6907b048c0cd46b182a61ac23f1c32710251e3618e8842895312a419383290fd10b6640682d90e411b0e3f487e305ae1c5a212c4250d861e343564425907a1094399483d82ae05243c2483b8d8605543564839859e0b4416c87e08f1b055c0a586b08d831b043c181490e9d1d763ff81830f2d0f361a683cc8d931b243ae81490f1920de06b80f28da70b2416986d2873f0e7c41c883b059620da1cfc39f05920b4c41f439f90820b3441e40c3873e030a4a0c3210ed51e6e3a5818f0dd51e4e3c98187830e1e6c0bf87528f271e4c3ed81830e850f361e6824a8e3f1f8c207874e894b129438f493f8f8e20241df880c87fb06041fe42df876e0b7a49ec25704aa0a0249dc3cf1169042e085810f00ee035a240c19d041a067a0b2c06302c90f3624083cc843b08c42b4421b843608742d942f184620bc2467c481119d20560318166858f1cac40a81c70eb5030e06182c6881f0ca4207452f844a088c297409381260aba425c0191095169e10c8223044a169a49cc1230339021604280ac926f088c11285a080db01b4035811085e30f3c07c82f090cb088c432493588f621d2178c10105e221d2499c10f015524c62c8822b0c5124be118858884b7096c12b82e2925b049412d839f0629050e103814287a30f441d083d89257018c0b4492986660a12493c3a7074617ba492c4a710e9248e1e780f90ee70f6417881008eb30e8c1d4863c81cb03940f7462180c21882394c2fd07e11c2639487090ee6072c0ef87588e131ca4384440f804e103a1fec01f06da0ff409548b981f222e44614141813201140d44047808e050211dc0eb022103fe07f823a827f012c09f43cb89020f2a488c3a31221248610689168e6b072c39a4621812602aa0f6c62307461882043c00f010d04e609c81ec923f11e41e5491d87520e9c315491b817e06e21a7c34f04c5244e0f2891311e90a36128828c91d7007c47548ed8042098a44ec329113921f608b887c91b7007c476437986420de22eac3170ba9193e00c864e83db03640f648a3822a228a40cc32504c91cc605b80cc82b3056446d46ed8ff61b0405286ec8e531cc440c81df0e511cc60e481c70e61246604582b506fe0aaa48bc06f02f123ae0c788ea922b02ec0664913801a06e2479c8f304fd24461d3869a921f003c0664491806a1242452c8a50255243615283408c9f0c74327490b86d605e2484c39d10cd241e1b5837c88f3126c23c434180760d0413643e987d2114447b490581da0a12453c0bb073a06ea11ac20d046911a60a48090880f023445340cb880e032a21ec4690879240e05e82c292030f3c45041ed840e07b21a7c8b3069d0d461e1814f06a123fe1a288f491fb08340f281b491f70c2c0a048eb862e23ac20a812a91f30a8c47bc06706c60a220c4c365031221c247ac1e5028123ce13a80410509236601388d88793091424083c891e3228c1f6842c915b045445648738652009c13144a18792092c240c4370941097e43984810886097a477c36506ed23b60c7812a909321241bb48eb86720e1c1a7444988920a221f9c3f304c9239e00d826507e6014a207c8e702550a361b3840f051905b6210816c8897112c131436d80ca020203ac36d00ea05ea225c44507f201521f5c36705110afe15f83eb089523a61a3804b028522ae4558100882f)) (q (ReplayFast.packedGroup 6 0x8bc2d9416b919205ac0c581850e750e3e23b87430dce063c3ed438d804a1c0a1c4c3230fc50e0e10681b70622245a02dc05b09610dce01780f4864b0c9419489410ee90a2e14582b086e3003c04f436d909e0b8a0bcc31102f10dae0af888886c31c140ee875e86ab20940ef872a86a71d8c1528760868303ac036433f840e23a20bbc177023301c408c41d783ae1da219ec0bb00250be617c838c862b0cd4472430f83a6075c3aa43078eaa1e9c40942fb8f361ffa107c19d041e067a17cc1df0d3d0bde37287ca85c30db41f183fa857f0d8c128831f0726120c24342b385b602cc1c982bf02c90aa60ec81db0e4d0a861f382f885130364088426f91020dac150425b841a128a07bc01b01ed038e18c80e280e701cc088424f8eaa20440ab86c682b3056441d424985f60a220b0c03f02c22252122c28106860d6a11dc30306b507ce164889c83d300fc0f44055803200d40a4805483d3057c47f41cb868609d20b2c2db04dd03de05280f6826b01740094133895e10ac256846505c10466039823a818f04fc45f407b865a231a002c3b1000a134c26a807b018e130c18781ca818f048440a800509a601ec0f88123042e13241238431093610b41d880c7028a07cc1c0834b02c6093c1c48059040e07c426a84bb03e6090c08c84c7077204d420883c700020d841c883a50e5101ee00281650242233c2614005824a0484002813309f607a4103807b09c904ce092812111da04ca0e5c12502420d3422b842482670ec406380050246085c0f9812109ee13e41248117040209140a2843300c611f41278167006a072c1a5825a825f1ebc40081c90e9500161d881e3049207cc0638133025e001415181250242018c127816703960aa43a541cb814a0ec406380050546049400882a90eaa1cfc36d81cb0d4a1c0a154c01900aa0fc41fc83e5088a0d0443982a903921eac13b87a885531fbc13b87e8849308240fa8248818f049409080c6849f04940534249824a047e3e6874103921e92053c6ad11821ada002c0a7000a1412063c77907821cca053c0a7000a045c2708123042e146406485230a3e0ea449140a789a6001600280a709ae133426a83a1098213240918217114610bc23d88cd09a1029e15a84ff0a2a048c10b86c3085e11ec26f85130a1a143c1d0828c800b07cc0638089056600141c08123042e13742718839014e0dbc1ba807912721362063c005098102a6393871103921c0a03dc30f060d00160028239024500160918217000a135c29085090d8610d420581990a39001615981f30702048c10b800500f60224089840509d203e41e7877309cd01ee091821703e6134426283cf06ea123443040058566082c0f983810246085c121817d1052001426584d109920bdc04680f9079e240412482a906e610d4216842b08b2109c208876d1136101c19e807a800b082c0918217000a140c27980f90ee6140203dc397023d00160f980890702048c10b81191072029c361837100f601f421a842d0816100c22c8427018e02a443181a5006a21c42118005049e246425e42b38a22148c26984e1022607cc1c182f7097e048c10b82430a0a13ac28f887d086a10b421783cf00f601f4205842b08b2109c23d841107b20f6c063849d1126226c159833f071e11ca04dc09b00250be61aa82f906a5095612a88368217095408540dd84aa037206bc25501ad037e12a80de80270954009431384aa0c52183c121084a053c183831301da1c0a26dc7b5039220421e0c1c90f110c1e06283b1024a0c1c384814b071b1ac439f43138242053c21280ed071a0c4c092814b0757071c3da438d824a04843bc8733038e1c32189c70302961c8a183c12502420c1c39c81c70f150c1e092812103be1cd2146c22b1199096e1c0838c836303f40d8421b822e092a04ac255034207cc04a421983e20f0208fc11f051906b610c821a833304544324141835a05020a6c25b0e661d040a686ac82ff1d743a5416b8dc205fc36d412382460a7c27681988247048c26d81988247048c0cc822904661372091c1990a12048c11384e2824706640f98313024a0c1c09184ef09fa05ac3cf873d03920eac3d144f3879e140a275c6c3114613020ccc4f3033213ac27a822b09b113d6189830709ea0eac3ee44f5824a1b5a279c4f30a120c4c183850707560e8c3ee44f38a1208c426e44f1876e10420ccc123107a0a7c0cc44ef824a048c10844ed82461e4a24ac14d0e6d0596090816487130e2424a82468717045c1c541f391ba07ca26dc123119107ce27a84db09e213bc08a81f3085e11ec11583cf10ea13ca1d8c313060e0ec20f9c4ef044a0494090824503e207cc0f484ec919f0c3c0a741b18362085243fc34502c221fa456c32906361d42065c025019522ae38e884583be1d2a065c0cb04c920ae36b87dc9053045408984c88d43089411185be84b71a8412d4827847e03e447847e1874e080442242e1857a041617081050ed90f3610283cc8f231e443a081830f950e2e1bf838a8dff08ac37f47018e82103c3de443d8e020b4c164882a84c30bac21e82608dfb0b4c3f046f9885a092a182c8ab0d8506060a486b68203045407c810082db019c00f832903020d9c132816d087501fe03f88ac84af1bf437c4255927a018c12a8257060a09fa371c1c9101911ce1b1847288af) (q (ReplayFast.packedGroup 6 0x3f40f7800100be0cac0b88197032a00140d584b5052a09841b8827283df03f419581ee81fb0004269805f02e2065c0ca8005052a08e413980cd122a03f21aac7fd0e9605543e1400183ee0002176c1550e85000614c800105d90cf63418573056a1a62092c12506790916007846e83df0a64101416d82d605b20ebc15f02ba0a120e8c1ef0f1107160e2873e839f09141ab81cf03ae1c1a0e7c1d1039e1c2a122c35508460d8209ac05f026906ae44481aa84070914142416f82de080a1abc1d3039a075439742db8b4616f40fd85aa859f1d3c042c0850ea90a2e10281fd0ab109ce07880f500be042a130c2730559097e0ef86ac83df1c340ef873282e30a6400041638ea207243da402192922002000c00100c200840008163111a05c410b80010042058c076827b06de082425988bf09c20b3c16284a5052a0ab40f787ef100e21e416d867c82e30004010816301da09ec1b78209096622fc27082cf052a06b415681ef0fb905b642184ba812b00140098119012900ee01d87468043008413f40f78636097a048c1710129023e0098097051500860fb800100c605f407682d9094a02a442d808f053e008417c83e704c20ef42568754811f22bc0f3408585961bf2032c4bf0e41013e00c804e8067023c077400780ca03da000c08503ee0a7c142817d02da06541bd84d5000a0cac14a80010066138a000c28106ae057c0a28007047203a4105809109521c7c4268849000224b41cb827509be10e2000c2e503960a8c00080a5061b0c34374400187ea00020b6c28509aa057c0a2817d074a05b426584e509d60e2a1d2c14502fa1c7c0b684cb109a087405286f305a61ba20d4c7550f120524363416d8e861aec1d284e8812312a427684e502da06a4399874501221ab204dc09b09d10b3636a82cd0da103de07b87448353227427383fc81ef03dc3564095812a06a2276c795113a1cea271c29509c50dc6003873106e203320d7c045035d13ae05286bd113a1ab2274c7cf0fba12ec16987d689cf029435e4143868e012c0a0c4730282050a19fc33f02cd1016207827483cf1d5420787e88087010c0f3840489cb1b6c44e86e882db1d2c3ef86eb0f2e05b43f843db8e961ff40ab86be813716942d383da812f025c04d44e3821603ba270c8ed0411137e03380f689bb1b4c16482d30f1e05243b844d989aa0a121c5c55f0aea08ac29641ef89b20e8c33586990ae60e2c34140dd81ba07ba26cc66d0d361a141c5857489af0ad433244d5896a0d0c14044d188a60822101c0c3042106e610181b901aa03ba263c76307d61cf21d6c87f075a09fa144c28906ed112e00d8035089501ce1b283630f4101c60388072810f002c04344c580da125a23fc6d9014a1c7210ec52f043a14aa1e0c5370a4a08ac2a0428988fe098a117c4990789048e117812303eb0a6c056412383ea08bc0ac81230b921714298886909720a242e1829b03f6131a117c28503eb048c0fa84c5029a17142e4832f06b60d9c2e385cb074208043e641f582460a041a18869097203cc1448047029a17140fa83c0824708f42688123045e134e14c828489a3048c351822f8f2608bc1c744cd80620952117c06f045d132e3a5840f0fbd1326024828087c714d429f42ed8d520bb41f187dc828f051c35944c790de1f0a1d4c3a90d91131619788888987006c0284495827e0a02243c37511710ea61d4848685c7114c1d682e28383070439f4487892a1aba1aac3550eb50f8e0ea8742817f02fc0dd42ed8d521eea0d6c6a107c506461888486831b06b42d386568317062c0c6818f03221d9210ac0f905d903f607e82148133026409f44b78ff612dc40444c18e3a1f4c0ec874a83bb077438144af863a229224ec19d093a067a060c719095e1fba05fc0c1017e044225fc1df0e9d04de19d8136897b2104106838e89771d0c44e87ce890707dc406444985aa1c4a187c30f08910086241802500421b6225bc38710150c3e187870303aa1c9a258c1c70f5d12be0ef874683bb07743aa42f985f21d42256c14b0f11128e3a5880103aa1f0a24ec16f047112363a786e30f650e5e3a487ad03921fda184c14b0e1a071c3bc42f9872e1c8a054c2f901510c0609f827e84df0c24180826e861725143a9423b861608ea243c30306f911de23b87e48433086449f87c9077a1f32241c6e9003a1c5a23bc77f02961d12063c4530186031a239c13f068e05021d5c72307561d42179c2e90fc1089608a82f2830b0614112444d832611321c1c19307050c16089830485e70bcc413446584621dca03fc22700fd115e0c784b688931c4c3a081df0f99108e0ec81db0e59101e1d88612880b027c08844038e061c940c786d887f71d1c3a487330e9601a439d426f862209ba1f3c7e90e8a077c38b43e38cda08c42d543db835a196206fc0df05c90be606282f8844b0894497861487b31c0c0a5870c8783089411e87ba8763164c115862a844b089411185948753054c0a386b4818f031c07243a582921df2167c2c5059d0e5e0ef881082b3056446a43918dbe1b6a1b9c74b0e3a074c3e142758e8a1fa40e487a881b7217c35e40498092036c13a418b8df61dbc0c58832831b1b740c686f486cf0bfc445422f86e60952034c36700d20a94224890c81af035c00980b701e108b63a187dd03be1c520c2c221045a) (ReplayFast.packedGroup 6 0xc22009c425029e01d404a847700fe009407e884300220d04014803b000a017404380130616061c0578076812b0a742128011029e0d0401d819b118901d614d8425029e00441a0803b011a23140cb830b06ca01d2046c77702961cea03ac4250022053c1a088c5032e0c2c0be80fd08ee01fc0128175128500f63aa84ad102100ee0fb84250022053c08c80ed05f2041c0e880a902960cec08e825b041a1d543a6831904a60e4c04683910076232c03a817b06161d241ae8311081200f41f788f8811b00a422640778dde01fc16a81d904ca032c21f823108c20de414b8748807710940a780ed00ee08dc212805f007601fe212814f01da0f64391403b884a00440008173029e22ec08c803b04f2096201dc391003a05142128011000205840b9814f00ba01fc0d080ed011a025423b82d904ca10ec17c81d1076604dc0a5803a812b03b40088005015208240d9834904ce0c4a046c145029e078c104407f8022025203ec0b9082a236a02bc3bd0e4d00e603e803900fe16f42dd85ab056a045c2da80570b6e16e41db808d0496081416d81390afd02362df83cf0b5608fc02c842d08220e140d688a080ff01f401c808d0cda1a6c15a868510a2027434b828701f201fc31180a3086a10ac07d840d0cb5028e084866c811b023405188a30cd1028e046807d056a228c32e807d011a228c05184870c1a19ac1e7803910a20a1c449846d094e21d410b82130319028e04688a30ccd023603e8039086210bc24d847b011a1a4c15a867f0cce1a5402b8162811b10bc23d84350856102c216801100b203e41e78885127612ac1438851067a023428b86690d0208fc115828d054e230c20883b5057d023615d8113056a142c32e822b02021bfc48080a3003a02cc436822504a2033c33e407d802215cc2ba856f071601f400885750a5a0044130407d879e034a01cc01100fa14b42ba8571099e15441368381011a157c1c58115114615bc21a842d044a1bfc480840b084e0dd408081a3034a0074058803905c101f602c80b500fa16f42dd85ab0b3216fc2dc82b5022e0e041e785b50372043c2d185b70ef60edc2bf8411040a1be203ec0b500b201f4336869b0c7e1a7434b82b501a204260d6888281a31a140878691076e03e403f83810112044c21a842d08560424213841101a2218c1e98653083a1dec10a85ef05ba0d340dd407d80fa1a4c3338695056a228c33f8431085e043c24d847b02c71a341db816280fb02d41e7807d0d3219a411588a301a724d421740b5847e090c316407d856a0f3c089805900fa18f431a862d021e08ac45189010c7210b41c284f080fb06b404480f9022602d4341851b0cd6043c44186ff12020c14112868f086a01f405880cf0856094444240b5879e03e40898925070202241e7842708da0fb4208886308ea221417783b707720fac01c80b508a2034a136c0110ad615d42b783cf04da043c2b6426d802215c42a88381048615d42b9852d00b20edc208842d04c3228c2af425f86460c74407425184a2019c1f441038022040a04bc097055d038e37880a50ffd014e01a83bd00a621ec071425785c611ca12ac2410772247a071c15101c5092614d882c848b029400a83f90802014400185d684671b4c166422d802214c2114c479078d089e42a84ca81c300c40704211865624a2103c7bb05da1f620fdc18f113907d61c382a50baa12140f7c45b056d02e618e83870172115a0f5c1bd0f71079e052884a83bb111c1f28037054a092413640f78f761f543eb87cf0efa1f64164833b01ed026e04d82c48397007c0c7841711b506ee10283ca837308fc0fd83b911be086a0d7c0ed03d506ae1ff85d6832b004400040f7878603da074c0e90989041e11682a903b9037e1d7839b01bd040e000819e8147041c051810283030c3412b417990d603c20bbc30305fe244a091c169024505d61c3828882c70e8c1ee8201070e0f1a05fc73f03021de201ec0bf0376003c01e415382a61642082c3c5093e119c215810482a7058c2c680110a4e162408b815282c716542c98185047a0e8c0fb883482a7164c0088527056a162c08785950b12163c1d083b705d20f34250857703f61dec2c34147836a06dc0078178821b067444f8175047103d626680f4813f007c095403d807a027a055c7b50d6e055c39f405b82c619ec11985b0806724c4308401180c207d40a38281015a02ac499810d0c42016c44c81cb005e1a940088032828f01840fa8284810b0ea421e808509ba054c0a3417185961b2a0b6c03502d90486192876a80970484025801282db130c00d83f282d7235c3e54163876208a411385c082c30e243a983170ea105060b08494800f1f7c00387fa81fb22b43a2831d0fc9026e45f836c810f021c031808f000208f4043828506b2051400082070322241c14f81b9042205ac04d40e58d56097c36340c3877a058a043c087011f0004198408789b200044a38087011e082426880c301c9023e076805d11ea02a2043c4d900021a8c13f894701da017c02e800511e6023c07e81af02ee08f416c86a3035a021c0b640fd81d6225c122814080ef0834054400785aa1c72000c1f7000203f40b880070522065c0ca800500c603d443484b9006201dc12a4007800212a40b880fd028a065c0ca817d0996079c380806303aa1b6c003873a81fb)))) (q (q (ReplayFast.packedGroup 6 0x442a241738022154a0b8c0110a51058e008854282c300442a7415d802215720a8c0110a71053e008855e829700442b241498022152209cc0110aad04de0088540825f00442ac411f802214aa08dc0110aa904660088560822b00442b34111802215a2085c0110a7504260088562800b00440024081817a117200cc019014a02040f340fb835203940ef885881ef07fc100809481e30e1c1a740e9822603e423240b9817207f4102864c81430c9c05040df87422332029c15100a5034e174860e819b018c04a40bf893a08f205cc65103f2198a040c003010101c600885710b76044c33482230d3601c40308692816f001c072847f014a00840ef86da81630e141ea80b0815b160c05685f3012a0edc2f582e9002214f408983a70bc2088c10083c8815b0254008853d022617842fe85eb074217dc11583cf12461a1c17a40a386822312050c3230f1900ce30f86270c2200442a58153022618a401983a100c2189204fc01101d101fe119807e80b7016c3ee401b8036009c356409d81a61b5a04bc33f02d102562ff85e30b0a08ac4518435085e102c215847b0bda17e449d810105a20a32049c4490f8d021e18d809c80ff1b340b886ce805f02fc0e481a880130654004400b823e01040e08754801300bc0ce817d005600c40058009000e09bc12c82a3021e0b0c01c81f7109a060412280a508be0ae203dc093000a025a039c11700c30b9c466405b923a07b200fc0af03a1003e14c800f0dce007c3c1809f0fae01ec043827900c209f414988b70d4e0c5c3c9807300b602541bb8155078601e6150848480b71d941a9805b070e03ea00fc00f04ba092437b400f813e1f5c03d808704f209f401680a3014201e43b2882f001e01fc0c5801f067212ba051c767104606f448a88168143027c043827904fa1d0c3e8820711d5027e13e87d8812b207c4118821103607d440e407b810e073c19a88c700f6021e07681f7020d01fe418876502aa207a03dc715058e074c0df8756801f207c1e18830800f1d2c03d8801000e0cd4007871d118e12c2003c07f001e1c743a584b1001e0dcc3a587df000e021c03d8801073a0254009889d098205f4433817f05f622c4490409582ba07941d64087850a01fe007809f0e3901ee455800f81e2003a01ac0311229003e3a5803500f6003c03f87c303aa06f440089090f5d01fe01a890480f70f6c0768354801f1f7c007874b113a22a40bf82fb0fa6011601780110899003e3fd800f0fbe212416488e10ff1003e02287fb001e1f0c3a582cb01722002007c00f01da1afa007c7fb001e2004165804581c21fe2007c00f062a1fe2007c035009a0a0c01883350ffa1d2c18e811b04a60a6414d80d1051e1ffc37580ad0f5e1fc404a800507320d8c209844705fa033447b8337001e02dc151837101be011201ac7fb00fe1fe401a82cb03ee200201ac74b006a1f0c0ea81bd00f6200201ac0f101da0a0407b87df0e962364222841b06521afc3c08855006a028c47380a1010d03de0eb885b03ee04ba078c03103ee2454097407f91c203c4008807f094503c647080bd01e203dc3a587df10921ffc07686a505021bac17d81fb025e089c0a2885a81ef238413b809b025d03c647084a2817303440784087810e02e2078c1bd0f5d027e04f874b038e01ee03d87ae813f2114400409d86a222cc04e409981b2246a048c75303921eda047c0910915017e16b82b280b70d4c2634047831e027a020c1d503d500060008029822201fa000c109011e0444000819100b60ccc108827f053e0a54014800500c6017c08580f1043221ac04c804680530444000805b04220424199827f0082251c047800500c6017c10c8029008f004c2c285fb0bf214fc2e484870bfd00a6023813f034e00a202dc10909a60444000837d06d2241c0c880050212016c14c829f04fe018c02f810b01e221ac12b405b8532042404781110002086402d801303220454160823d01ed04560888001021209fc4a3827100920444000819102f20b92047c111011d016e02d84068223042403084d28213004414c808700021a8c084806309710426195800106fa0da41588299010e1a8c084806310d1042600089470222018c26440fd87c60a2c29f856703f2156a07dc1ef089d035e0ab807c81a7076c0e2409f814a0c8c04f884b0832000c0d540bb817623f2068c39d108d033e11c84810479032e40981830f3902e60be80e905f501be03788c4816b103c3a9405980b20952059c059045102c602c83e08047008c1c687448047009c0118716815f02a40f2830e814700640a4812a813b0c6c1324095831e193a048c45508da0aac1ef82ee80cf019c0ee408d822e06ea03fc299010d01de31680110aa201dc10d842f08f6166431f862d0eb20a3431d40778c5a080431e4075844608840a9407192221a62034c1df102501760a981150226151201ec009121d00ee0158914803b002400e402980e2035a00ec00f0121004e00984770dde01fc16a80391285004e009842504f21fac01d87990f0a250c034828f0fe5004e01e8011029e1bbc03f803b00260e44014847701fa021c00e8265087e1184220846b011a210418588ef069a0baa01ec299002600ec0ce830b108200a44a183870c3d00a603f803b084a053c37780ed05ae0b5401e8477066a09e414783fb118e) (q (ReplayFast.packedGroup 6 0x9a40d3830e8057001c14d802b006200ac019800104ee021c24e8190805709f401981f7065e0dac02f8001033a067c0fb803302fa000413b827d002a00ac07280c10152074418f806504b6124402e405f816e017c05280350871017e0188915014d01763a6805f0e0500ce02d803302f205d40bd815300ba0524030c8a3086a10ac205822b079e018408082d1116900ce03e800700b600cc15a827700ce021c30d406780b6054c01982b5010e18741158067074201cc30c4087851e0ab203ec00700b600cc15a827d0c16043c309860d0536034a038c0a10255019e033800680df03dc02a405984d60d2c141405580aa052c33c8673079e01c407485ae80ab015402c810f035a01bc33a866f07420ba4241406f835a0164087805500de01f42d685b1076e0ba415e834d0742041203ec055079e01bc02c810f035a03a408c8109022a047c1db82e900fa0d341d0822e80b3016402a806f010e197c32e85a90cc60d341db82e907420f1424f842b10ee1982043c00700b2015403782b5023e053c08a8119069a0edc17483a1078a127c21588770211016602a80590cea04542d883cf022603e4232866a80b301bc02c8109010e198202cc05500b216a4045808f12760aec436408f8c9a0ee403780b9069a0154238849b078e0e8432e408b80b201542d480f908a60aec3b6846d094e0574243860b0cba031c09e80df0caa085c0b7405986fe0154037808700b211b4253814f031a037a02cc11f00aa0f3c037834d12760aec229812f01fa09041dc805901660b2c0a74087869a0ad442e849308b2246413588bc80ab01bc08885b30cf619dc07c80870ce2043c43688bd0cca015415d826b0116023c4694087810e0154003408780de19b433d82e9076e0d3433b85b300fa12641d383c480fb0af4174846308da0b7c247826b050e0ab2037c57b000e02542f285db0742177c056817f056a176408785dd076e21dc174806e80f701ac35c406f826611c41eb849b00dd01e64518437045608fc48080b100e501be1c383c480d706b40268093034a1f1c16480810f8901a602d840e80cf00cc0bd82b50c2d016e0be823d03ee041c0be805b007a062a02dc05b02fa08f202dc001071d00360fb800c80ab19e426b811080a707dc11e818500b5014643681428007077c001400d85360034062830e809f01f436c400d809e09e40038219009a01bc000800d051e0ab40cb805100a623440aa81a910220b2c4014053809e08640664051802a1c8c201871b02aa01e2027c00d009e1f240ea8810809f05640b480ad000e00fe0008025870e0052006c0070ea2000400a8387033600b43a08755077e1d3c13c87470eaa001c006807105961d3414780bd0e9201ec152868a801b1d5438182d700e1000e39380030fd200940158811061e00a400a800d00261e240788006801b0c3c01b830f0eaa041c0548003001a1fa2015c0030fd202a4083830f0eaa00ac006c145001a103a015c30f00521d5408380a900061fa416c803f0d8e00ac23483070196007c1c1403f85b21fa40f4878911b210ec1f2827b101a1fbc0b2809b100d00ae00182d90eaa0c3c05487e9009a227407d834502ee0d6a001c02b04fa0c3c3aa802900d2001c001829b0de50036014817d046a032a001c755020e02a436380a50006051407d80af001a082c10681348007236c0e5841900060fdc027402b902202a418787550052005414d83070de6001c014838700fa00cc0a28013090200aa01bc0af041100ae0f2800c804f027441581c30f71006606b8006802b00543628019006e204a00cc80b002a1b1400c87e703561d4c06887b701da06f43e54019802a1b140d5801905920204402401980a61f2c00c8813004e0cb43a981bd118e1eda013c0530f9600644098753004e06ac00a86c50056203c0b580870f0e22740e681bd007e05f43ed87b7024a014403580ff01cd014e00a86c501da06aa01bc1ab017603b43e540198ea606ac00a86c501da07543e540159016013400a801902d21f2c41f880f0786025200cc0370de200543a9825f009a20fc4078019101607dc40981ab006e0e3c4208015101e1bc4071805301210066327841907fe00640034051897a229a01bc015009a20fc0d5829b014605f4091817d013d005600380150fce202c01b832d10260b4c01c4037802a01343f3875310e611141fc805506d61f2c0ea81f71025005613b87ed000e00dc14d828f0de2038c3fa801500ce0fc4028406980d21c920d6c039000d06ae392875300d307dc03440bb83aa1d4a048c09101761e1a025c347111e012a0d4c8bd1205024e04981a4834f245400541a58f7a01be037800681630eec058406f834a1ae4037828f0f8101be037827904fa1f240fa87be80df00040be81a700de1e420d3c00105ed01e61c380790ba9069600087ca833705a40ac80ac80ab1b143a980550f0d036e0fb80db0d820b4c0d4413d843e0f4209dc13b027904d6244879c81a7034c37640b580122452006c1b5036e003447d40578e46015c39040a3816a1f9a002c0050269004600880a280df0044037405d8022017206ec00501b903d600280f4832f004419e419180220dc2021c011008503f600880fc831f00441e0418d802208720c5c011092d061e008853283070044292417f802214da0bdc0110a8d05e6008854c82eb) (ReplayFast.packedGroup 5 0x5e00880d10022005c01a8106802f004401280d10536005a012c0350021005e0088033001e05a40b381e50052051402d801700e2104c2108025002200cc00781690052120411c4025846e0094105801500061c3c0c486d8804b08340a34011802224540048024802307dc0084023801e0a1200fc32d11110046007830f00b60f9c20781450022216c14040118022000c42c401181ca003e0fb801f001e008c02680410021008e0168914801f007c011800f01a200cc1d58007007e00c2011c01f0536008a018c0630159008e0008033001e005417c8003009e001a00fc01f01da008c026807b037a007c040805b001e1ea43d981f30f61008e01d801f80020054191805b001e008c0958419088607dc01183e705b20992007c00f028a011c02a400f81da003c01c401181da01ea007c14500aa00c40078013112e05140188013009a07fc03d80ed006d003e0088001017e0004008800f028a01540cf807480230124026807b00220514024804d00f60164009812d01d603b402f888703ee007a01bc367006d017e02480590026013403d80ed03ee0a6c0838193028609fa02cc049009a01ec029c0ed006600e60fb800705b200e2024c14503fe0152015c09500aa02b4024802b00a6001c15a85ef0bd20ba408785f480a7001c08b80ad056a014c03c857d021e00e4174858080a700e417485e7021e17c2024c025032a016c05684b700661c7a015c09500aa063c09b8183110610bc23d815101be042a012c05b00a5003600681610b2e044c01286330c620bc4317402580ee00340648596801b00ac006893702e216841d180730b35003649b802b0402091c21a840b001a017c323400d926e00ac1008247085e11ec1d1828d02e600941008247085e11ec1d1828d00c210cc23e843508b200340248637056a246442e806300b101860b9807705e6043c320402b8272167c32581170056191202fc19900ed00ae0308076801b05140068055004b001c2ce811b022e192401c80610c850036003805500b6012400681630c12045c15a8601021e18143018607069a0edc0a98079011900360038195004a0124015805f0062003202fc0070072015402e823b0282224416c886b008e0212015c00700720124015805d03ee050416c80ed01b501761808012805700ac00981f7027e04ec0f28283035e1c22024c57900aa001c2e988a3086a10ac0c380ad056a173408785cf0ba221dc03b404783fe01aa01ec03d06060cb40798099001500f601982810686000425c8203028a03cc42b804901aa07dc158829700720b0c1cf807f059e011c0c04033806200ac13e8689007a03d2018c02b111a))) (q (ReplayFast.packedGroup 4 0x143c18905007100160c98239053606c4002828480270654081800d0026033c01584e1004a214c043401384120654081800d021a08e4015820f0042004a012c1a100b9003624e800c803b007400640238342025a010c1a1008500060008744803f00040ad401980021d0a00bc0010d5900460008740801f00040f0400b80021d52001c7330003000400880190006003c00b8159029a007c00540118046005402d80110042009401981f7000609d404f8439001e029c1908027088900960fb8003001e02ac0e4824e804307dc0108033004900860088023013e07dc00c809500b608b4001800f014e123406180208047005c0088029003207dc0168003001e029c0ab80230066050404180330012003c0258280805b000c007802e805307dc00b81270006003c0538157004600cc13a812904c6111402d8439004f09140034017804e0a6c0fb80330006003c0118017014d0066007801902d20514019806900061ea40de87bc8033051400c802783ee009602d80030809006600c803303ee008e00184da8033006400181f7004d006600c834b00450066007834b02ce00440708019008a0144141401983ee00a400b8003001e029a00bc003002a006421c401183ee02a4001c01101a2004401a8017002200cc00780e505f2000c0ab80570129) (q (ReplayFast.packedGroup 3 0x6000800300d6018c0374003800a000401e800680030014029800d000200240fb800b122a0272000c0050002057c0a28033032a07dc0084001801a085c0028033032a07dc09080c503e20154009801d0056005406d8001002e002c1238003049a006c40c816d086210b408e8131087602242148427001e0e5417e835f06ca068a00ec013001a0824004801d016a0372009c055042e07c4002834b025a00ac123841f003d00360ca8005006607dc006814502be00460908001002e112c001400d841203640774005800a07c4495806e800b0044002806302ce075c1418023053606540064005841203640ca801300da) (ReplayFast.packedGroup 0 0x3003200040c24003847a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12828 : (runProg 6 (evenMask 217) (s12828,get4 s12828 0) p12828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h76 h82 h88 h90 h100 h102 h104 h106 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R u112 (R (R (R (R Z2502 u80 80) u104 104) u108 108) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2505 u80 80) u104 104) u108 108) u111 111) 112)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have good : Claims4 f s12828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u26 Z1407 26),Z3380,Z5319⟩,⟨(R Z270 u38 38),(R (R (R u100 Z1866 100) u104 104) u108 108),Z3799,(R (R Z5820 u106 106) u120 120)⟩,⟨(R Z694 u46 46),(R u113 Z2526 113),(R (R Z4526 u96 96) u106 106),(R Z7030 u108 108)⟩,⟨Z1082,(R u63 Z2815 63),(R Z5067 u78 78),(R (R (R Z7313 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7640,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z1511 26),Z3517,(R (R Z5401 u106 106) u124 124)⟩,⟨Z353,(R (R u102 Z1973 102) u104 104),Z3864,(R (R Z5856 u109 109) u126 126)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u49 Z2547 49),(R (R Z4706 u109 109) u126 126),(R (R (R Z7090 u24 24) u88 88) u108 108)⟩,⟨Z1129,Z2977,(R (R Z5101 u78 78) u126 126),Z7436⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7848 u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u63 (R u15 Z1572 15) 63),Z3637,(R Z5494 u109 109)⟩,⟨(R u65 Z449 65),(R (R Z2130 u106 106) u109 109),(R Z3978 u78 78),(R (R (R Z6801 u24 24) u88 88) u108 108)⟩,⟨Z967,(R u49 Z2610 49),(R Z4783 u126 126),(R (R (R Z7203 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1292 26),Z3087,(R (R (R Z5192 u78 78) u124 124) u126 126),(R (R Z7504 u24 24) u88 88)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z1734 u36 36) u38 38),Z3703,(R (R Z5727 u96 96) u109 109)⟩,⟨(R u79 Z555 79),Z2212,(R (R Z4178 u78 78) u120 120),(R (R Z6932 u24 24) u88 88)⟩,⟨Z1006,(R u49 Z2705 49),(R Z4853 u96 96),(R Z7239 u82 82)⟩,⟨(R u26 Z1309 26),(R (R u63 Z3247 63) u64 64),(R (R Z5265 u96 96) u120 120),(R (R Z7525 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),Z3425,(R Z5326 u126 126)⟩,⟨(R u15 Z308 15),(R Z1894 u38 38),Z3823,(R (R Z5831 u109 109) u126 126)⟩,⟨(R u15 Z741 15),(R u113 Z2530 113),(R (R Z4550 u96 96) u126 126),(R Z7050 u82 82)⟩,⟨Z1086,(R (R Z2881 u24 24) u64 64),(R (R Z5077 u78 78) u96 96),(R (R Z7319 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7651,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1515,Z3566,(R (R Z5416 u120 120) u126 126)⟩,⟨(R Z378 u24 24),Z2001,Z3874,(R Z6731 u82 82)⟩,⟨(R u26 Z879 26),(R u49 Z2551 49),(R Z4753 u78 78),Z7104⟩,⟨(R (R Z1176 u88 88) u95 95),(R u26 Z2984 26),(R (R Z5140 u78 78) u96 96),(R (R Z7491 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1630 u24 24) u64 64),Z3644,(R (R Z5507 u120 120) u126 126)⟩,⟨(R u26 Z478 26),Z2138,(R Z4006 u96 96),(R Z6824 u108 108)⟩,⟨Z973,(R (R Z2645 u119 119) u123 123),(R Z4794 u109 109),(R (R (R Z7207 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1297 26),(R Z3094 u64 64),(R Z5206 u124 124),(R (R Z7509 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z213 1),(R u102 (R u100 Z1751 100) 102),Z3726,(R (R (R Z5735 u96 96) u106 106) u120 120)⟩,⟨(R u76 Z594 76),Z2245,(R Z4294 u109 109),(R (R Z6949 u24 24) u88 88)⟩,⟨(R (R Z1022 u82 82) u88 88),(R u113 Z2732 113),(R (R Z4858 u96 96) u126 126),(R Z7247 u82 82)⟩,⟨(R Z1388 u95 95),Z3321,(R Z5291 u126 126),(R (R Z7530 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7565 u24 24) u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1495 u95 95) u125 125),Z3465,(R (R Z5370 u96 96) u120 120)⟩,⟨(R u79 Z331 79),(R u102 Z1956 102),Z3830,(R (R Z5842 u106 106) u126 126)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R u113 Z2534 113),(R Z4638 u120 120),(R (R Z7082 u24 24) u88 88)⟩,⟨Z1096,(R u49 Z2917 49),(R (R Z5085 u78 78) u120 120),(R (R Z7399 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7715 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z1519 26),Z3616,(R (R Z5462 u96 96) u124 124)⟩,⟨(R u1 Z408 1),(R (R (R Z2027 u104 104) u111 111) u119 119),Z3879,(R (R Z6765 u24 24) u88 88)⟩,⟨Z924,(R u113 Z2572 113),Z4768,Z7171⟩,⟨Z1273,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z5146 u78 78) u96 96) u124 124),(R (R Z7495 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u49 (R u1 Z1678 1) 49),Z3665,(R Z5630 u124 124)⟩,⟨(R u15 Z531 15),Z2146,(R Z4030 u109 109),(R Z6869 u108 108)⟩,⟨Z980,(R Z2671 u36 36),(R Z4806 u106 106),(R (R (R Z7212 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1301 26),(R u63 Z3128 63),(R Z5217 u109 109),(R (R Z7513 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z232 65),(R u100 Z1796 100),Z3737,(R (R Z5742 u96 96) u126 126)⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z2319 u46 46),(R Z4350 u109 109),(R (R Z6957 u24 24) u88 88)⟩,⟨Z1052,Z2755,(R (R Z4886 u106 106) u120 120),(R Z7282 u82 82)⟩,⟨Z1394,Z3351,(R Z5298 u109 109),(R (R (R Z7539 u24 24) u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7631,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z1501 26),Z3495,(R Z5392 u109 109)⟩,⟨(R u79 Z343 79),(R u110 (R u102 Z1967 102) 110),Z3858,(R (R (R Z5850 u106 106) u120 120) u124 124)⟩,⟨Z811,(R u49 Z2543 49),(R (R Z4662 u106 106) u120 120),(R (R Z7086 u24 24) u88 88)⟩,⟨(R (R Z1123 u82 82) u88 88),(R u49 Z2932 49),(R (R Z5095 u78 78) u106 106),(R (R Z7408 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7761 u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z3620,(R Z5488 u106 106)⟩,⟨(R u65 Z437 65),(R (R (R Z2052 u36 36) u38 38) u48 48),Z3886,(R (R Z6794 u24 24) u88 88)⟩,⟨Z948,(R u49 Z2597 49),(R Z4777 u106 106),(R Z7187 u82 82)⟩,⟨(R Z1285 u90 90),(R u63 Z3025 63),(R (R (R Z5173 u78 78) u106 106) u109 109),(R (R Z7500 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R u113 (R u65 Z1704 65) 113),Z3686,(R (R Z5662 u96 96) u126 126)⟩,⟨(R u79 (R u76 Z544 76) 79),Z2156,(R Z4126 u78 78),(R (R Z6887 u24 24) u88 88)⟩,⟨Z990,(R u100 Z2689 100),(R Z4827 u96 96),(R Z7224 u82 82)⟩,⟨(R u26 Z1305 26),(R (R Z3200 u46 46) u64 64),(R Z5260 u96 96),(R (R Z7519 u24 24) u88 88)⟩⟩,⟨⟨Z247,(R u100 Z1848 100),Z3765,(R (R (R Z5751 u96 96) u120 120) u126 126)⟩,⟨(R u15 Z622 15),(R u49 Z2509 49),(R Z4458 u120 120),(R Z6996 u108 108)⟩,⟨Z1074,(R Z2778 u38 38),(R Z5058 u78 78),(R (R Z7307 u24 24) u88 88)⟩,⟨Z1399,Z3359,(R (R Z5305 u109 109) u124 124),(R (R (R Z7546 u24 24) u88 88) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7554 u24 24) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u26 Z1409 26),Z3397,Z5321⟩,⟨(R u102 Z283 102),(R (R (R u100 Z1869 100) u104 104) u108 108),Z3810,(R (R Z5821 u106 106) u124 124)⟩,⟨(R Z695 u46 46),(R u113 Z2527 113),(R (R Z4534 u96 96) u109 109),(R (R (R Z7039 u24 24) u82 82) u88 88)⟩,⟨Z1083,(R u63 Z2826 63),(R (R Z5070 u78 78) u120 120),(R (R (R Z7315 u24 24) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7641,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z1512 26),Z3524,(R (R Z5402 u106 106) u126 126)⟩,⟨Z357,Z1977,Z3866,(R (R Z6399 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u49 Z2548 49),(R (R Z4726 u120 120) u126 126),(R (R Z7092 u24 24) u88 88)⟩,⟨(R Z1153 u24 24),(R u26 Z2978 26),(R (R Z5120 u78 78) u106 106),Z7443⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7852,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u63 (R u15 Z1573 15) 63),Z3639,(R (R Z5500 u109 109) u120 120)⟩,⟨(R u65 Z452 65),(R (R Z2131 u106 106) u109 109),Z3982,(R (R Z6803 u24 24) u88 88)⟩,⟨Z969,(R u113 Z2623 113),Z4784,(R (R (R Z7204 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1293 26),Z3091,Z5195,(R (R (R Z7505 u24 24) u88 88) u104 104)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z1735 u36 36) u38 38),Z3716,(R (R Z5730 u96 96) u124 124)⟩,⟨(R u79 Z556 79),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z4186 u78 78) u126 126),(R (R Z6946 u24 24) u88 88)⟩,⟨Z1016,(R u49 Z2706 49),(R (R Z4854 u96 96) u109 109),(R Z7240 u82 82)⟩,⟨Z1341,Z3317,(R (R Z5266 u96 96) u124 124),(R (R (R Z7526 u24 24) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1447,Z3456,(R Z5365 u96 96)⟩,⟨(R u15 Z309 15),(R u102 Z1901 102),Z3826,(R (R Z5835 u120 120) u124 124)⟩,⟨(R u79 Z747 79),(R u113 Z2531 113),(R Z4621 u106 106),(R Z7052 u82 82)⟩,⟨Z1093,(R (R Z2883 u24 24) u64 64),(R Z5080 u78 78),Z7331⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7677,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1516,Z3613,(R (R Z5417 u124 124) u126 126)⟩,⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z2002,Z3875,(R (R Z6734 u24 24) u88 88)⟩,⟨Z887,(R u113 Z2568 113),(R (R Z4757 u78 78) u96 96),Z7107⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z5141 u78 78) u96 96) u106 106),(R (R Z7492 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1631 u24 24) u64 64),Z3647,(R (R Z5508 u124 124) u126 126)⟩,⟨(R Z481 u12 12),Z2139,Z4018,Z6842⟩,⟨Z974,Z2647,(R Z4796 u120 120),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R Z3096 u64 64),(R Z5207 u126 126),(R (R Z7510 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z221 65),Z1765,Z3729,(R (R (R Z5736 u96 96) u106 106) u124 124)⟩,⟨(R u76 Z599 76),(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z4310 u126 126),(R (R (R Z6952 u24 24) u88 88) u104 104)⟩,⟨Z1025,(R u113 Z2733 113),(R Z4876 u106 106),(R Z7255 u82 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3324,(R (R Z5295 u106 106) u120 120),(R (R Z7536 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7566 u24 24) u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1497 u95 95) u125 125),Z3488,(R (R Z5371 u96 96) u124 124)⟩,⟨(R u79 Z335 79),(R u102 Z1957 102),Z3831,(R (R (R Z5844 u106 106) u109 109) u120 120)⟩,⟨(R u15 Z760 15),(R u113 Z2538 113),(R Z4642 u124 124),(R (R Z7083 u24 24) u88 88)⟩,⟨Z1110,(R u49 Z2920 49),(R (R Z5086 u78 78) u124 124),(R (R Z7400 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z7716 u104 104),(R Z87 u82 82),(R Z87 u82 82)⟩,Z1520,Z3617,(R (R Z5463 u96 96) u126 126)⟩,⟨(R u1 Z415 1),(R (R (R Z2028 u104 104) u111 111) u119 119),Z3880,Z6769⟩,⟨Z934,(R u113 Z2573 113),Z4769,(R (R (R Z7174 u24 24) u82 82) u88 88)⟩,⟨Z1277,(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R (R Z5147 u78 78) u96 96) u126 126),(R (R (R Z7496 u24 24) u88 88) u108 108)⟩⟩,⟨⟨(R Z164 u36 36),(R u49 (R u1 Z1679 1) 49),Z3668,(R (R Z5637 u106 106) u126 126)⟩,⟨(R Z536 u12 12),Z2150,(R Z4038 u120 120),Z6873⟩,⟨Z984,(R Z2672 u36 36),(R Z4808 u109 109),(R (R (R Z7213 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1302 26),(R u63 Z3140 63),(R Z5221 u126 126),(R (R (R Z7515 u24 24) u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),(R u100 Z1797 100),Z3739,(R (R (R Z5744 u96 96) u109 109) u120 120)⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R u63 (R u15 Z2417 15) 63),(R Z4362 u124 124),(R (R Z6958 u24 24) u88 88)⟩,⟨Z1053,Z2764,(R (R Z4887 u106 106) u124 124),(R Z7291 u82 82)⟩,⟨(R u26 Z1395 26),Z3352,(R Z5300 u120 120),(R (R Z7543 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7634,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z1506 26),Z3496,(R Z5395 u124 124)⟩,⟨(R u79 Z344 79),(R u110 (R u102 Z1968 102) 110),Z3860,(R (R (R Z5851 u106 106) u120 120) u126 126)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2544 49),(R (R Z4665 u106 106) u124 124),(R (R Z7087 u24 24) u88 88)⟩,⟨(R (R Z1124 u82 82) u88 88),(R u113 Z2946 113),(R (R Z5097 u78 78) u109 109),(R (R Z7409 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7768,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1551 u78 78) u90 90) u126 126),Z3632,(R (R Z5489 u106 106) u109 109)⟩,⟨(R u65 Z440 65),Z2083,Z3895,(R (R Z6795 u24 24) u88 88)⟩,⟨Z964,(R u49 Z2598 49),(R Z4779 u109 109),(R (R (R Z7188 u24 24) u82 82) u88 88)⟩,⟨(R Z1286 u90 90),Z3074,(R (R (R Z5175 u78 78) u106 106) u120 120),(R (R Z7501 u24 24) u88 88)⟩⟩,⟨⟨(R u100 Z174 100),(R u113 (R u65 Z1705 65) 113),Z3690,(R (R Z5692 u106 106) u126 126)⟩,⟨(R u79 (R u76 Z545 76) 79),Z2191,(R Z4130 u78 78),(R (R (R Z6903 u24 24) u82 82) u88 88)⟩,⟨(R Z992 u24 24),(R (R Z2695 u120 120) u124 124),(R Z4836 u124 124),(R Z7227 u82 82)⟩,⟨(R u26 Z1306 26),(R (R Z3201 u46 46) u64 64),(R (R Z5261 u96 96) u106 106),(R (R Z7520 u24 24) u88 88)⟩⟩,⟨⟨Z249,(R u100 Z1854 100),Z3773,(R (R (R Z5752 u96 96) u124 124) u126 126)⟩,⟨(R u15 Z634 15),(R u49 Z2514 49),(R Z4462 u124 124),(R Z7020 u104 104)⟩,⟨Z1075,(R u102 Z2789 102),(R (R Z5062 u78 78) u96 96),(R (R Z7308 u24 24) u88 88)⟩,⟨Z1401,Z3372,(R (R Z5310 u120 120) u124 124),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7555 u24 24) u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1412,Z3399,(R Z5322 u109 109)⟩,⟨(R u102 Z289 102),(R (R (R u100 Z1870 100) u104 104) u108 108),Z3811,(R (R Z5822 u106 106) u126 126)⟩,⟨(R u15 Z731 15),(R u113 Z2528 113),(R (R Z4542 u96 96) u120 120),(R Z7041 u82 82)⟩,⟨Z1084,Z2862,(R (R Z5071 u78 78) u124 124),(R (R Z7317 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7642,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z1513 26),Z3525,(R (R Z5409 u109 109) u120 120)⟩,⟨Z366,Z1978,Z3868,Z6713⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2549 49),(R Z4751 u78 78),(R (R Z7093 u24 24) u88 88)⟩,⟨(R Z1154 u24 24),(R u26 Z2980 26),(R (R Z5127 u78 78) u96 96),(R (R Z7489 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1627 u24 24),Z3641,(R (R Z5501 u109 109) u124 124)⟩,⟨Z459,(R Z2133 u106 106),Z3986,(R (R Z6804 u24 24) u88 88)⟩,⟨Z970,(R u113 Z2624 113),(R Z4788 u96 96),(R (R (R Z7205 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1295 26),(R Z3092 u64 64),(R Z5197 u96 96),(R (R Z7506 u24 24) u88 88)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1736 u36 36),Z3719,(R (R Z5731 u96 96) u126 126)⟩,⟨(R u79 Z557 79),(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z4246 u124 124),(R (R Z6947 u24 24) u88 88)⟩,⟨(R (R Z1017 u82 82) u88 88),(R u49 Z2707 49),(R (R Z4856 u96 96) u120 120),(R (R Z7241 u82 82) u104 104)⟩,⟨Z1369,Z3318,(R (R Z5267 u96 96) u126 126),(R (R Z7528 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1478,Z3458,(R (R Z5366 u96 96) u106 106)⟩,⟨(R u15 Z320 15),(R Z1923 u109 109),Z3827,(R (R Z5838 u106 106) u109 109)⟩,⟨(R u79 Z748 79),(R u113 Z2532 113),(R Z4622 u106 106),(R (R Z7054 u24 24) u88 88)⟩,⟨Z1094,(R (R Z2884 u24 24) u64 64),(R (R Z5081 u78 78) u106 106),(R Z7338 u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7695,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z1517 26),Z3614,(R (R Z5457 u96 96) u106 106)⟩,⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z2024 u104 104) u111 111) u119 119),Z3876,(R (R (R Z6750 u24 24) u82 82) u88 88)⟩,⟨Z917,(R u113 Z2569 113),(R (R Z4761 u78 78) u106 106),Z7117⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R Z5142 u78 78) u96 96),(R (R Z7493 u24 24) u88 88)⟩⟩,⟨⟨Z141,(R u49 (R u1 Z1669 1) 49),Z3661,(R Z5600 u96 96)⟩,⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z2144,(R Z4022 u106 106),(R Z6843 u108 108)⟩,⟨Z978,Z2665,(R Z4798 u126 126),(R (R (R Z7209 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1299 26),(R Z3097 u64 64),Z5214,(R (R Z7511 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1788 u36 36),Z3733,(R (R (R Z5737 u96 96) u106 106) u126 126)⟩,⟨(R u76 Z605 76),(R Z2317 u46 46),Z4318,(R (R (R Z6954 u24 24) u88 88) u108 108)⟩,⟨Z1048,(R u113 Z2745 113),(R Z4883 u106 106),(R Z7256 u82 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3325,(R (R Z5296 u106 106) u124 124),(R (R Z7537 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7567,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1499 u95 95) u125 125),Z3489,(R (R Z5372 u96 96) u126 126)⟩,⟨(R u79 Z340 79),(R u110 (R u102 Z1958 102) 110),Z3832,(R (R (R Z5845 u106 106) u109 109) u124 124)⟩,⟨(R u15 Z761 15),(R u113 Z2540 113),(R Z4646 u126 126),(R (R Z7084 u24 24) u88 88)⟩,⟨Z1111,(R u49 Z2921 49),(R (R Z5087 u78 78) u126 126),(R (R Z7401 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7717 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),Z3618,(R Z5481 u106 106)⟩,⟨(R u1 Z421 1),Z2040,Z3881,(R Z6774 u108 108)⟩,⟨Z935,(R u113 Z2575 113),Z4771,(R Z7175 u82 82)⟩,⟨(R Z1282 u90 90),(R u63 Z3023 63),(R (R Z5165 u78 78) u106 106),(R (R Z7498 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u113 (R u65 Z1695 65) 113),Z3680,(R Z5655 u96 96)⟩,⟨(R u79 (R u76 Z539 76) 79),Z2151,(R Z4042 u124 124),(R Z6877 u108 108)⟩,⟨Z985,(R Z2673 u36 36),(R Z4810 u120 120),(R (R (R Z7214 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1303 26),Z3182,(R Z5236 u96 96),(R (R Z7516 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z1817,Z3756,(R (R (R Z5745 u96 96) u109 109) u124 124)⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u63 (R u15 Z2420 15) 63),(R Z4366 u126 126),(R Z6985 u104 104)⟩,⟨Z1057,Z2768,(R (R Z4888 u106 106) u126 126),(R Z7292 u82 82)⟩,⟨(R u26 Z1396 26),Z3353,(R Z5302 u126 126),(R (R Z7544 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7635,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z1507 26),Z3498,(R Z5396 u126 126)⟩,⟨(R u79 Z346 79),(R u102 Z1969 102),Z3861,(R (R (R Z5852 u106 106) u124 124) u126 126)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2545 49),(R (R Z4670 u106 106) u126 126),(R (R (R Z7088 u24 24) u88 88) u104 104)⟩,⟨(R (R Z1125 u82 82) u88 88),(R u113 Z2947 113),(R (R Z5099 u78 78) u120 120),(R (R Z7410 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7835 u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z3633,(R (R Z5492 u106 106) u124 124)⟩,⟨(R u65 Z441 65),Z2084,Z3943,(R (R Z6796 u24 24) u88 88)⟩,⟨Z965,(R u49 Z2608 49),(R Z4781 u120 120),(R Z7191 u82 82)⟩,⟨(R u26 Z1290 26),Z3085,(R (R (R Z5176 u78 78) u106 106) u124 124),(R (R Z7502 u24 24) u88 88)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1712,Z3691,(R (R Z5725 u96 96) u106 106)⟩,⟨(R u79 Z550 79),Z2193,(R (R Z4146 u78 78) u96 96),(R (R Z6910 u82 82) u104 104)⟩,⟨Z1004,Z2700,(R Z4851 u96 96),(R (R Z7233 u82 82) u108 108)⟩,⟨(R u26 Z1307 26),(R (R Z3203 u46 46) u64 64),(R Z5262 u96 96),(R (R Z7521 u24 24) u88 88)⟩⟩,⟨⟨Z258,(R u100 Z1860 100),Z3774,(R Z5817 u106 106)⟩,⟨(R u79 Z656 79),(R u49 Z2524 49),(R Z4510 u126 126),(R Z7022 u108 108)⟩,⟨Z1076,(R (R Z2801 u120 120) u126 126),(R Z5065 u78 78),(R (R Z7309 u24 24) u88 88)⟩,⟨Z1403,Z3375,(R (R Z5311 u120 120) u126 126),(R (R (R Z7549 u24 24) u88 88) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7556 u24 24) u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u76 Z1428 76),Z3420,(R Z5325 u124 124)⟩,⟨(R Z294 u78 78),Z1871,Z3813,(R (R Z5830 u109 109) u124 124)⟩,⟨(R u15 Z732 15),(R u113 Z2529 113),(R (R Z4546 u96 96) u124 124),(R Z7042 u82 82)⟩,⟨Z1085,Z2871,(R Z5075 u78 78),(R (R Z7318 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7646,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1514,Z3536,(R (R Z5415 u120 120) u124 124)⟩,⟨(R Z377 u24 24),Z1980,Z3873,(R Z6714 u82 82)⟩,⟨(R u26 Z878 26),(R u49 Z2550 49),(R Z4752 u78 78),(R (R Z7094 u24 24) u88 88)⟩,⟨Z1167,(R u26 Z2981 26),(R (R Z5137 u78 78) u126 126),(R (R Z7490 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1628 u24 24) u64 64),Z3642,(R (R Z5502 u109 109) u126 126)⟩,⟨(R u26 Z465 26),(R (R Z2134 u106 106) u109 109),Z3998,(R (R Z6805 u24 24) u88 88)⟩,⟨Z972,(R u113 Z2636 113),(R Z4792 u106 106),(R (R (R Z7206 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1296 26),(R Z3093 u64 64),(R Z5201 u106 106),(R (R (R Z7507 u24 24) u88 88) u108 108)⟩⟩,⟨⟨(R u1 Z201 1),(R u102 (R u100 Z1750 100) 102),Z3722,(R (R (R Z5733 u96 96) u106 106) u109 109)⟩,⟨(R u76 Z593 76),(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z4286 u106 106),(R (R Z6948 u24 24) u88 88)⟩,⟨(R (R Z1019 u82 82) u88 88),(R u49 Z2719 49),(R (R Z4857 u96 96) u124 124),(R Z7246 u82 82)⟩,⟨Z1375,Z3320,(R Z5287 u109 109),(R (R Z7529 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7564 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1481,Z3460,(R Z5367 u96 96)⟩,⟨(R u79 Z328 79),(R u110 (R u102 Z1955 102) 110),Z3829,(R (R Z5841 u106 106) u124 124)⟩,⟨(R u79 Z751 79),(R u113 Z2533 113),(R Z4630 u109 109),(R (R Z7068 u24 24) u88 88)⟩,⟨Z1095,(R u49 Z2914 49),(R Z5082 u78 78),Z7387⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7698 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z1518 26),Z3615,(R (R Z5459 u96 96) u109 109)⟩,⟨Z406,(R (R Z2025 u104 104) u111 111),Z3878,(R (R Z6759 u82 82) u108 108)⟩,⟨Z922,(R u113 Z2570 113),(R (R Z4767 u78 78) u126 126),Z7127⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z5145 u78 78) u96 96) u120 120),(R (R (R Z7494 u24 24) u88 88) u104 104)⟩⟩,⟨⟨(R Z162 u12 12),(R u49 (R u1 Z1675 1) 49),Z3663,(R (R Z5606 u96 96) u124 124)⟩,⟨(R u15 Z530 15),Z2145,(R Z4023 u106 106),Z6847⟩,⟨Z979,(R Z2670 u36 36),(R Z4802 u96 96),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108)⟩,⟨(R u26 Z1300 26),(R u63 Z3127 63),Z5216,(R (R Z7512 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1789 u36 36),Z3735,(R (R Z5738 u96 96) u109 109)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z2318 u46 46),(R Z4326 u96 96),(R (R Z6956 u24 24) u88 88)⟩,⟨Z1051,Z2753,(R (R Z4884 u106 106) u109 109),(R (R Z7276 u82 82) u104 104)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3326,(R (R Z5297 u106 106) u126 126),(R (R Z7538 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7586,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1500,Z3491,(R Z5390 u106 106)⟩,⟨(R u79 Z341 79),(R u110 (R u102 Z1959 102) 110),Z3854,(R (R (R Z5846 u106 106) u109 109) u126 126)⟩,⟨(R u15 Z766 15),(R u49 Z2542 49),(R (R Z4661 u106 106) u120 120),(R (R Z7085 u24 24) u88 88)⟩,⟨Z1122,(R u49 Z2926 49),(R (R Z5091 u78 78) u96 96),(R (R (R Z7404 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7757,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),Z3619,(R Z5483 u109 109)⟩,⟨(R u65 Z434 65),(R (R (R Z2051 u36 36) u38 38) u48 48),Z3883,(R (R Z6793 u24 24) u88 88)⟩,⟨Z943,Z2594,(R Z4773 u96 96),(R (R Z7183 u82 82) u108 108)⟩,⟨(R Z1283 u90 90),(R u63 Z3024 63),(R (R Z5172 u78 78) u106 106),(R (R Z7499 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R u113 (R u65 Z1701 65) 113),Z3682,(R (R Z5656 u96 96) u106 106)⟩,⟨(R u79 (R u76 Z543 76) 79),Z2152,(R Z4046 u126 126),(R Z6884 u82 82)⟩,⟨Z986,(R u100 Z2683 100),(R Z4811 u124 124),(R Z7216 u82 82)⟩,⟨(R u26 Z1304 26),(R (R Z3198 u46 46) u64 64),(R Z5245 u124 124),(R (R (R Z7517 u24 24) u88 88) u108 108)⟩⟩,⟨⟨Z244,(R u100 Z1847 100),Z3763,(R (R (R Z5746 u96 96) u109 109) u126 126)⟩,⟨(R u15 Z619 15),(R u63 (R u15 Z2421 15) 63),(R Z4426 u96 96),Z6990⟩,⟨Z1072,(R Z2776 u38 38),(R Z5057 u78 78),(R (R Z7293 u24 24) u88 88)⟩,⟨(R u26 Z1398 26),Z3357,(R (R Z5304 u109 109) u120 120),(R (R Z7545 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7636 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1510,Z3510,(R (R Z5400 u106 106) u120 120)⟩,⟨Z349,(R u110 (R u102 Z1970 102) 110),Z3863,(R (R Z5855 u109 109) u124 124)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2546 49),(R (R Z4698 u109 109) u120 120),(R (R Z7089 u24 24) u88 88)⟩,⟨(R (R Z1128 u82 82) u88 88),(R u113 Z2958 113),(R (R Z5100 u78 78) u124 124),Z7412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7842,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3635,(R (R Z5493 u106 106) u126 126)⟩,⟨(R u65 Z446 65),Z2107,(R Z3963 u120 120),(R (R (R Z6799 u24 24) u88 88) u104 104)⟩,⟨Z966,(R u49 Z2609 49),(R Z4782 u124 124),(R (R (R Z7202 u24 24) u82 82) u88 88)⟩,⟨(R u26 Z1291 26),Z3086,(R (R (R Z5177 u78 78) u106 106) u126 126),(R (R Z7503 u24 24) u88 88)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z1733 u36 36) u38 38),Z3696,(R Z5726 u96 96)⟩,⟨(R u79 Z551 79),Z2210,(R Z4158 u78 78),(R (R Z6918 u24 24) u88 88)⟩,⟨Z1005,(R u49 Z2701 49),(R (R Z4852 u96 96) u106 106),(R Z7237 u82 82)⟩,⟨(R u26 Z1308 26),(R u63 Z3238 63),(R (R Z5263 u96 96) u109 109),(R (R (R Z7524 u24 24) u88 88) u104 104)⟩⟩,⟨⟨Z261,(R (R (R u100 Z1865 100) u104 104) u108 108),Z3794,(R (R Z5818 u106 106) u109 109)⟩,⟨(R u79 Z658 79),(R u113 Z2525 113),(R Z4522 u96 96),Z7026⟩,⟨Z1081,(R u63 Z2814 63),(R (R Z5066 u78 78) u106 106),(R (R Z7310 u24 24) u88 88)⟩,⟨(R u26 Z1405 26),Z3378,(R (R Z5312 u124 124) u126 126),(R (R (R Z7550 u24 24) u88 88) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12828 ok12828)
